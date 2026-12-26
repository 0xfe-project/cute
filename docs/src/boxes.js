(() => {
  let lit = null;
  const codeOf = (box) =>
    document.querySelectorAll(`[data-for="${box}"]`);
  const isSeen = (figure) => {
    const { top, bottom } = figure.getBoundingClientRect();
    return top >= 0 && bottom <= innerHeight;
  };
  const clear = () => {
    if (!lit) return;
    const { figure, axes } = lit;
    lit.afloat?.remove();
    figure.className = lit.name;
    figure.querySelector("figcaption").textContent = axes;
    figure
      .querySelectorAll(".cute-on")
      .forEach((el) => el.classList.remove("cute-on"));
    codeOf(figure.dataset.box).forEach((el) =>
      el.classList.remove("cute-on"),
    );
    lit = null;
  };
  const noteOf = (box, wall, figure) => {
    const sheet = figure.querySelector(`[data-wall="${wall}"]`);
    if (sheet?.dataset.note) return sheet.dataset.note;
    const line = document.querySelector(
      `[data-for="${box}"][data-wall="${wall}"]`,
    );
    return line?.textContent.replace(/\s+/g, " ") ?? "";
  };
  const light = (box, walls, line, key) => {
    const figure = document.querySelector(`[data-box="${box}"]`);
    if (!figure) return;
    const caption = figure.querySelector("figcaption");
    lit = {
      key,
      figure,
      name: figure.className,
      axes: caption.textContent,
    };
    const first = walls[0];
    const hue = /^\d+$/.test(first) ? first % 6 : first;
    figure.classList.add("cute-lit", `ct-wall-${hue}`);
    if (line) line.classList.add("cute-on");
    else {
      figure
        .querySelector(`.cute-sheet[data-wall="${first}"]`)
        ?.classList.add("cute-on");
      figure.querySelectorAll(".cute-line").forEach((el) => {
        if (el.dataset.walls.split(" ").includes(first))
          el.classList.add("cute-on");
      });
    }
    codeOf(box).forEach((el) => {
      if (walls.includes(el.dataset.wall)) el.classList.add("cute-on");
    });
    caption.textContent = line
      ? line.dataset.note
      : noteOf(box, first, figure);
    if (!isSeen(figure)) {
      lit.afloat = figure.cloneNode(true);
      lit.afloat.classList.add("cute-afloat");
      document.body.append(lit.afloat);
    }
  };
  document.addEventListener("pointerover", (event) => {
    if (!(event.target instanceof Element)) return;
    const line = event.target.closest(".cute-line");
    const at = line ?? event.target.closest(".cute-sheet, .ct-wall");
    if (at === lit?.key) return;
    clear();
    if (!at) return;
    const box = at.dataset.for ?? at.closest(".cute-box").dataset.box;
    light(
      box,
      (at.dataset.walls ?? at.dataset.wall).split(" ").reverse(),
      line,
      at,
    );
  });
})();
