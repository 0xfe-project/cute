const pages = new Map()
const pageOf = file => {
  if (!pages.has(file)) {
    pages.set(file, fetch(file).then(found => found.text()).then(text => new DOMParser().parseFromString(text, 'text/html')))
  }
  return pages.get(file)
}
const indent = line => Number(line.style.getPropertyValue('--indent'))
const longest = 12

const declared = (page, mark) => {
  const first = page.getElementById(mark)?.closest('.line')
  if (!first) return null
  const lines = [first]
  let next = first.nextElementSibling
  while (next?.textContent && lines.length < longest && (indent(first) === 0 || indent(next) > indent(first))) {
    lines.push(next)
    next = next.nextElementSibling
  }
  return lines.map(line => {
    const copy = line.cloneNode(true)
    copy.style.setProperty('--indent', indent(line) - indent(first))
    for (const named of copy.querySelectorAll('[id]')) named.removeAttribute('id')
    return copy
  })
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
  const shown = declared(await pageOf(pathname), decodeURIComponent(hash.slice(1)))
  if (wanted !== link || !shown) return
  const code = document.createElement('pre')
  code.className = 'Agda'
  code.append(...shown)
  box.replaceChildren(code)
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
