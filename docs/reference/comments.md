---
title: Comments and drawings
---

A comment starts with `--` and ends at the end of the line. The comments
directly above a definition become its description on the API pages. They
are written in Markdown, with these additions:

- `$…$` is an inline TeX formula. `$$…$$` on separate lines is a displayed
  formula.
- A name in backquotes links to its definition.
- A `tikzcd` code block is a commutative diagram. A `tikz` code block is
  any other drawing, such as a string diagram. Both can start with options
  in square brackets.

````cute
-- The square of $p$ and $q$ commutes, see `ap`:
--
-- ```tikzcd
-- a \arrow[r, "p"] \arrow[d, "q"'] & b \arrow[d, "r"] \\
-- c \arrow[r, "s"']                & d
-- ```
````

```tikzcd
a \arrow[r, "p"] \arrow[d, "q"'] & b \arrow[d, "r"] \\
c \arrow[r, "s"']                & d
```

You do not have to draw boxes yourself. On its page, every box with walls
in one or two directions has a checkbox that opens a drawing, with the
corners and edges already computed. Point at a line of the box to highlight
its wall and to name the edges, or point at the drawing to highlight the
line. For a cube, a slider moves a cut through it, and the slice is drawn
below. A double line is a constant edge, and a dashed line belongs to the
lid.
