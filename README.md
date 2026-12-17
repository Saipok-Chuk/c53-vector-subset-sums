# AI Vector Benchmark


[Testing and scoring guide](https://saipok-chuk.github.io/c53-vector-subset-sums/guide.html) · [中文测试与评分指南](https://saipok-chuk.github.io/c53-vector-subset-sums/guide-zh.html)
[Browse the atlas](https://saipok-chuk.github.io/c53-vector-subset-sums/) · [Read the C(5,3) paper](paper/C53.pdf) · [Discuss the general problem](https://github.com/Saipok-Chuk/c53-vector-subset-sums/issues/1) · [Submit a benchmark run](https://saipok-chuk.github.io/c53-vector-subset-sums/#submit)

For \(m\) vectors in \(\mathbb R^n\) whose lengths sum to one, how small can their largest subset sum be? This repository presents **C(5,3)** and opens discussion of the general family. The [literature map](https://saipok-chuk.github.io/c53-vector-subset-sums/#literature) separates exact results, bounds and asymptotics. An unlisted case is not a claim that the case is open.

- **Explore:** rotate the C(5,3) extremizer and pick a subset of its vectors to see its sum.
- **Discuss:** [Which parts of the proof extend?](https://github.com/Saipok-Chuk/c53-vector-subset-sums/issues/1) Short proofs, counterexamples and precise literature pointers are welcome.
- **Reproduce:** see the [Lean verification notes](Lean/VERIFICATION.md). The revised paper reports a fresh-directory serial rebuild and three standard axioms for the main theorems. This does not imply that every auxiliary statement matches the paper line by line or that the standard Lake batch build passed.
- **Submit:** C(5,3) is a public reproduction task, not a blind test. A score is provisional until the supporting evidence is reviewed.

The `docs/` directory contains the static project site for GitHub Pages. Inspired by [AI Disk Benchmark](https://pikaaa345.github.io/disk-covering-benchmark/index.html?lang=en).
