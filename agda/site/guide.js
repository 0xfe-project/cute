const byId = name => document.getElementById(name)
const made = (tag, text, settings = {}) => Object.assign(document.createElement(tag), { textContent: text }, settings)

const tabs = [...document.querySelectorAll('[role=tab]')]
const open = (tab, focus) => {
  for (const other of tabs) {
    const chosen = other === tab
    other.setAttribute('aria-selected', chosen)
    other.tabIndex = chosen ? 0 : -1
    byId(other.getAttribute('aria-controls')).hidden = !chosen
  }
  if (focus) tab.focus()
}
tabs.forEach((tab, at) => {
  tab.onclick = () => open(tab)
  tab.onkeydown = event => {
    const step = { ArrowRight: 1, ArrowLeft: -1 }[event.key]
    if (step) open(tabs[(at + step + tabs.length) % tabs.length], true)
  }
})
open(tabs[1])

let rule = 0, stage = 0
const show = () => {
  const stages = data.rules[rule].stages
  byId('types').replaceChildren(...data.rules.map(({ name }, at) => {
    const button = made('button', name, { onclick: () => { rule = at; stage = Math.min(stage, data.rules[at].stages.length - 1); show() } })
    button.setAttribute('aria-pressed', at === rule)
    return button
  }))
  byId('steps').replaceChildren(...stages.map(({ title }, at) => {
    const item = made('li', '')
    const button = made('button', title, { onclick: () => { stage = at; show() } })
    if (at === stage) button.setAttribute('aria-current', 'step')
    item.append(button)
    return item
  }))
  byId('stage').innerHTML = `<p>${stages[stage].says}</p>${stages[stage].shown}`
  byId('before').disabled = stage === 0
  byId('after').disabled = stage === stages.length - 1
}
byId('before').onclick = () => { stage--; show() }
byId('after').onclick = () => { stage++; show() }
show()

const names = Object.keys(data.modules)
const links = new Map()
for (const { key, title, about } of data.groups) {
  const own = names.filter(name => data.modules[name].group === key)
  const group = made('section', '')
  const lines = own.reduce((sum, name) => sum + data.modules[name].lines, 0)
  const list = made('div', '', { className: 'names' })
  for (const name of own) {
    const link = made('a', name, { href: `${name}.html` })
    links.set(name, link)
    list.append(link)
  }
  const words = made('div', '')
  words.append(made('h3', title), made('p', about), made('p', `${own.length} modules, ${lines.toLocaleString('en')} lines`))
  group.append(words, list)
  byId('map').append(group)
}
const point = name => {
  const { uses, used, about } = data.modules[name]
  for (const [other, link] of links) link.className = other === name ? 'here' : uses.includes(other) ? 'uses' : used.includes(other) ? 'used' : ''
  byId('map').className = 'pointing'
  byId('about').textContent = `${name} uses ${uses.length} modules and is used by ${used.length}.${about && ` Its first remark: ${about}`}`
}
const leave = () => {
  for (const link of links.values()) link.className = ''
  byId('map').className = ''
  byId('about').textContent = '\u00a0'
}
for (const [name, link] of links) {
  link.onmouseenter = link.onfocus = () => point(name)
  link.onmouseleave = link.onblur = leave
}
byId('kind').append(made('option', 'Every type', { value: '' }), ...data.kinds.map(kind => made('option', kind, { value: kind })))
const filter = () => {
  const word = byId('find').value.trim().toLowerCase()
  for (const [name, link] of links) link.hidden = !name.toLowerCase().includes(word) || (byId('kind').value && data.modules[name].kind !== byId('kind').value)
}
byId('find').oninput = byId('kind').onchange = filter
