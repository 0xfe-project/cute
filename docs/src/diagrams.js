import tikz from "node-tikzjax";

const render = tikz.default ?? tikz;

const environments = { tikzcd: "tikzcd", tikz: "tikzpicture" };

let last = Promise.resolve();

function drawn(kind, source) {
  last = last.then(() => draw(kind, source));
  return last;
}

async function draw(kind, source) {
  const name = environments[kind];
  const text = source.trimStart();
  const [, options = ""] = /^(\[[^\]]*\])?/.exec(text);
  const body = text.slice(options.length);
  const svg = await render(
    `\\begin{document}\\begin{${name}}${options}${body}\\end{${name}}\\end{document}`,
    {
      texPackages: { "tikz-cd": "", amssymb: "" },
      tikzLibraries:
        "arrows.meta,calc,decorations.markings,positioning",
    },
  );
  return svg.replaceAll("#000", "currentColor").replaceAll("\n", " ");
}

export function diagrams() {
  return async (tree) => {
    const found = [];
    const walk = (node) => {
      if (node.type === "code" && environments[node.lang])
        found.push(node);
      node.children?.forEach(walk);
    };
    walk(tree);
    for (const node of found) {
      const svg = await drawn(node.lang, node.value);
      node.type = "html";
      node.value = `<figure class="cute-diagram">${svg}</figure>`;
      delete node.lang;
    }
  };
}
