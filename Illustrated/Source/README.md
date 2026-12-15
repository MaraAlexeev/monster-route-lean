# Maintaining the illustrated paper

Edit [article.md](article.md) for the text and mathematics. This is the common source of the [GitHub reading copy](../Paper.md) and the interactive edition. The [short paper](../../PaperProof.md) and [mathematical companion](../../Companion.md) serve different purposes and are edited separately.

The [repository README](../../README.md) supplies the TLDR for both editions of the paper. Edit the text between the heading and the end marker there. Links to sections of the GitHub paper become internal links in both editions.

From the repository root, with Python 3 and Pandoc installed, run

```sh
python3 Illustrated/Source/build.py
```

This generates the Markdown reading copy, the standalone page in `docs/index.html` and the identical offline copy at the original HTML download path. The build checks section links, the figure order and the correspondence between source equations and rendered MathML. Keep the stable section identifiers when revising headings. Update the edition date in the builder for a new revision.

Run `python3 Illustrated/Source/check_niemeier.py` separately to reproduce the exact arithmetic for the Niemeier proposition and the example at prime seven. This check uses only the Python standard library.

Keep the [works cited](../Paper.md#works-cited) in the article source and short paper synchronized. The builder checks both lists against each other and checks coverage of the main bibliographic links. It also embeds the two full [license texts](../../LICENSING.md) in the offline HTML.

For the six static figures and the browser checks, use Node with Playwright and Chromium. Set `CHROME` to the path to your browser if using an existing Chrome installation. Run

```sh
node Illustrated/Source/figures.cjs
node Illustrated/Source/check-reader.cjs
```

The figures are snapshots of the examples in the paper. Check their captions and alternative text if the default examples change. The browser test checks navigation, phone and desktop layouts, the diagram calculations and the static fallback. It writes preview images to a temporary directory.

GitHub Pages serves `/docs` from `main`. It needs only the standalone HTML and the empty `.nojekyll` marker. To update the separately hosted reading copy, use the same HTML file unchanged. Compare SHA-256 hashes before deployment. Website visibility and repository visibility are separate settings.

The proof release is a fixed snapshot. Editing the paper does not change its Lean sources or its checksum.

## Classical research guide

Edit [FirstSymmetry.md](../../Classical/FirstSymmetry.md) for both the repository and [GitHub Pages](https://maraalexeev.github.io/monster-route-lean/symmetry.html). Run `python3 Illustrated/Source/symmetry.py` from the repository root to regenerate `docs/symmetry.html`. The builder uses Pandoc, embeds the graph and the stylesheet, renders formulas as MathML and checks relative links and section references. The guide is separate from the illustrated route theorem.

The [research guide](../../Classical/Discoveries.md) has its own [Pages link](https://maraalexeev.github.io/monster-route-lean/research.html). Use `python3 -B Illustrated/Source/symmetry.py --research` to regenerate `docs/research.html` after editing that file or its figures. The default invocation continues to build the separate first-symmetry guide.

## Weight-two chapter

The [interactive chapter](https://maraalexeev.github.io/monster-route-lean/weight-two.html) uses the [weight-two notes](../../Classical/WeightTwo/README.md), the shared research stylesheet and a local energy selector. Run `python3 -B Classical/WeightTwo/double-top/render.py` from the repository root with Quarto installed. This regenerates both the standalone HTML and the small arithmetic download. The replay itself requires only Python 3.9 or newer.

## One direction and reconstruction

Run `python3 -B Classical/Reconstruction/build_reader.py --one-direction` for
[the one-direction chapter](../../Classical/OneDirection/README.md), or omit the
flag for [the reconstruction](../../Classical/Reconstruction/README.md).
Both editions use the same navigation and math layout. The command updates
only the requested HTML file in `docs`. Each chapter lists its arithmetic checks.
