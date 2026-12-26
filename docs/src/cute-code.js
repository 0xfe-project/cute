(() => {
  let pop = null;
  let shown = null;
  const hide = () => {
    if (!shown) return;
    document.querySelectorAll('.ct-same').forEach((el) => el.classList.remove('ct-same'));
    if (pop) pop.hidden = true;
    shown = null;
  };
  const show = (el) => {
    shown = el;
    const key = el.dataset.key;
    document.querySelectorAll('.cute-code .ct-ref').forEach((other) => {
      if (other.dataset.key === key) other.classList.add('ct-same');
    });
    if (!el.dataset.sig) return;
    if (!pop) {
      pop = document.createElement('div');
      pop.className = 'ct-pop';
      pop.setAttribute('role', 'tooltip');
      document.body.append(pop);
    }
    pop.textContent = el.dataset.sig;
    pop.hidden = false;
    const at = el.getBoundingClientRect();
    const width = pop.offsetWidth;
    const left = Math.max(8, Math.min(at.left, document.documentElement.clientWidth - width - 8));
    const below = at.bottom + 6 + pop.offsetHeight < window.innerHeight;
    pop.style.left = `${left + window.scrollX}px`;
    pop.style.top = `${(below ? at.bottom + 6 : at.top - 6 - pop.offsetHeight) + window.scrollY}px`;
  };
  const follow = (event) => {
    const el = event.target instanceof Element ? event.target.closest('.cute-code .ct-ref') : null;
    if (el === shown) return;
    hide();
    if (el) show(el);
  };
  document.addEventListener('mouseover', follow);
  document.addEventListener('focusin', follow);
  document.addEventListener('scroll', hide, { passive: true });
})();
