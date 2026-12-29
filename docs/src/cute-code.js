(() => {
  let pop = null;
  let shown = null;
  const hide = () => {
    if (!shown) return;
    document
      .querySelectorAll(".ct-same")
      .forEach((el) => el.classList.remove("ct-same"));
    if (pop) pop.hidden = true;
    shown = null;
  };
  const contextOf = (el) => {
    if (el.dataset.context === undefined) return [];
    const all = el
      .closest("[data-contexts]")
      .dataset.contexts.split("\n\n")[Number(el.dataset.context)];
    return all
      .split(/\n(?! )/)
      .filter((line) => line !== el.dataset.sig);
  };
  const show = (el) => {
    shown = el;
    const key = el.dataset.key;
    document.querySelectorAll(".cute-code .ct-ref").forEach((other) => {
      if (other.dataset.key === key) other.classList.add("ct-same");
    });
    const lines = contextOf(el);
    const goal = lines.find((line) => line.startsWith(": "));
    const around = lines.filter((line) => line !== goal);
    if (!el.dataset.sig && !lines.length) return;
    if (!pop) {
      pop = document.createElement("div");
      pop.className = "ct-pop";
      pop.setAttribute("role", "tooltip");
      document.body.append(pop);
    }
    pop.replaceChildren(el.dataset.sig ?? "");
    if (around.length) {
      const list = document.createElement("div");
      list.className = "ct-context";
      list.textContent = around.join("\n");
      pop.append(list);
    }
    if (goal !== undefined) {
      const wanted = document.createElement("div");
      wanted.className = "ct-goal";
      wanted.textContent = goal;
      pop.append(wanted);
    }
    pop.hidden = false;
    const at = el.getBoundingClientRect();
    const width = pop.offsetWidth;
    const left = Math.max(
      8,
      Math.min(
        at.left,
        document.documentElement.clientWidth - width - 8,
      ),
    );
    const below = at.bottom + 6 + pop.offsetHeight < window.innerHeight;
    pop.style.left = `${left + window.scrollX}px`;
    pop.style.top = `${(below ? at.bottom + 6 : at.top - 6 - pop.offsetHeight) + window.scrollY}px`;
  };
  const follow = (event) => {
    const el =
      event.target instanceof Element
        ? event.target.closest(".cute-code .ct-ref")
        : null;
    if (el === shown) return;
    hide();
    if (el) show(el);
  };
  document.addEventListener("mouseover", follow);
  document.addEventListener("focusin", follow);
  document.addEventListener("scroll", hide, { passive: true });
})();
