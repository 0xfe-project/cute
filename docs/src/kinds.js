document.addEventListener('DOMContentLoaded', () => {
  document.querySelectorAll('starlight-toc a[href^="#"], mobile-starlight-toc a[href^="#"]').forEach((link) => {
    const heading = document.getElementById(decodeURIComponent(link.hash.slice(1)));
    const kind = heading && heading.dataset.kind;
    if (!kind) return;
    link.classList.add('ct-name');
    if (heading.querySelector('.ct-hole')) link.classList.add('ct-operator');
    if (kind === 'definition') return;
    const label = document.createElement('span');
    label.className = 'ct-kind';
    label.textContent = kind;
    link.append(label);
  });
});
