(() => {
  let lit = null;
  const codeOf = (box) =>
    document.querySelectorAll(`[data-for="${box}"]`);
  const clear = () => {
    if (!lit) return;
    const { figure, axes } = lit;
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
    if (!figure?.classList.contains("cute-open")) return;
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
  const place = (box, figure) => {
    const body = figure.closest(".cute-body");
    const from = body.getBoundingClientRect();
    const start = body
      .querySelector(`[data-draws="${box}"]`)
      .getBoundingClientRect();
    const lines = [...codeOf(box)].map((el) =>
      el.getBoundingClientRect(),
    );
    const right = Math.max(start.right, ...lines.map((at) => at.right));
    const last = Math.max(
      start.bottom,
      ...lines.map((at) => at.bottom),
    );
    const room = from.width - figure.offsetWidth - 12;
    const beside = right - from.left + 16;
    figure.style.left = `${Math.max(0, Math.min(beside, room))}px`;
    const top = (beside <= room ? start.top : last + 8) - from.top;
    const above = [...body.querySelectorAll(".cute-open")]
      .filter(
        (other) =>
          other.compareDocumentPosition(figure) &
          Node.DOCUMENT_POSITION_FOLLOWING,
      )
      .map((other) => other.offsetTop + other.offsetHeight + 8);
    figure.style.top = `${Math.max(top, ...above)}px`;
  };
  const draw = (input) => {
    const box = input.dataset.draws;
    const figure = document.querySelector(`[data-box="${box}"]`);
    figure.classList.toggle("cute-open", input.checked);
    if (input.checked) place(box, figure);
  };
  const drawAll = (root) =>
    root.querySelectorAll(".cute-switch").forEach(draw);
  const key = `cute-open:${location.pathname}`;
  const nameOf = (details) =>
    details.querySelector("summary").textContent.trim();
  const save = () => {
    const definitions = [
      ...document.querySelectorAll(".cute-definition[open]"),
    ].map(nameOf);
    const boxes = [
      ...document.querySelectorAll(".cute-switch:checked"),
    ].map((el) => el.dataset.draws);
    sessionStorage.setItem(key, JSON.stringify({ definitions, boxes }));
  };
  const restore = () => {
    const { definitions, boxes } = JSON.parse(
      sessionStorage.getItem(key) ?? '{"definitions":[],"boxes":[]}',
    );
    document.querySelectorAll(".cute-switch").forEach((el) => {
      el.checked = boxes.includes(el.dataset.draws);
    });
    document.querySelectorAll("details.cute-definition").forEach((el) => {
      el.open = definitions.includes(nameOf(el));
    });
    drawAll(document);
  };
  document.addEventListener("change", (event) => {
    if (!event.target.matches(".cute-switch")) return;
    drawAll(event.target.closest(".cute-body"));
    save();
  });
  document.addEventListener(
    "toggle",
    (event) => {
      if (!event.target.matches(".cute-definition")) return;
      drawAll(event.target);
      save();
    },
    true,
  );
  document.addEventListener("input", (event) => {
    if (!event.target.matches(".cute-slide input")) return;
    const figure = event.target.closest(".cute-box");
    const share = event.target.valueAsNumber / 100;
    const axis = event.target.previousSibling.textContent;
    const at = share === 0 ? "0" : share === 1 ? "1" : "*";
    const slab = figure.querySelector(".cute-slab");
    slab.style.setProperty("--slab", `${share * slab.dataset.span}px`);
    figure.querySelectorAll("[data-at]").forEach((el) => {
      el.hidden = el.dataset.at !== at;
    });
    figure.querySelector("output").textContent =
      at === "*" ? `0 < ${axis} < 1` : `${axis} = ${at}`;
  });
  addEventListener("resize", () => drawAll(document));
  document.addEventListener("DOMContentLoaded", () => {
    restore();
    document.fonts.ready.then(() => drawAll(document));
  });
})();
