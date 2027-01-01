const pages = new Map()
const linesOf = file => {
  if (!pages.has(file)) {
    pages.set(file, fetch(file).then(found => found.text()).then(text =>
      new DOMParser().parseFromString(text, 'text/html').querySelector('pre.Agda').innerHTML.split('\n')))
  }
  return pages.get(file)
}
const plain = line => line.replace(/<[^>]*>/g, '')
const indent = line => plain(line).trim() ? plain(line).search(/\S/) : null
const longest = 12

const declared = (lines, mark) => {
  const at = lines.findIndex(line => line.includes(`id="${mark}"`))
  if (at < 0) return null
  const own = indent(lines[at])
  let end = at + 1
  while (end < lines.length && end < at + longest && indent(lines[end]) !== null && (own === 0 || indent(lines[end]) > own)) end++
  return lines.slice(at, end).map(line => line.slice(own)).join('\n').replace(/ id="[^"]*"/g, '')
}

const box = document.createElement('div')
box.className = 'preview'
box.hidden = true
document.body.append(box)
let wanted = null

const near = link => {
  const { left, bottom, top } = link.getBoundingClientRect()
  box.style.left = `${Math.max(8, Math.min(left, innerWidth - box.offsetWidth - 8))}px`
  box.style.top = `${bottom + box.offsetHeight + 8 < innerHeight ? bottom + 6 : Math.max(8, top - box.offsetHeight - 6)}px`
}
const preview = async link => {
  const { pathname, hash } = new URL(link.href)
  const shown = declared(await linesOf(pathname), decodeURIComponent(hash.slice(1)))
  if (wanted !== link || !shown) return
  box.innerHTML = `<pre class="Agda">${shown}</pre>`
  box.hidden = false
  near(link)
}
if (location.protocol !== 'file:') {
  document.addEventListener('mouseover', event => {
    const link = event.target.closest('.Agda a[href*="#"]')
    if (link === wanted) return
    wanted = link
    box.hidden = true
    if (link) setTimeout(() => wanted === link && preview(link), 250)
  })
}
