# Abelian squares shared by Sturmian factors

[Zenodo archive](https://doi.org/10.5281/zenodo.25834875)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Fici, Dagstuhl Seminar 14111, §3.5, Question 4, p. 35](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume04/Issue03/DagRep.4.3/DagRep.4.3.pdf#page=37). Another proof of the known negative answer and uniform criterion [Fici–Mignosi–Shallit, Corollary 26](https://arxiv.org/pdf/1701.00948#page=17). Additional results: for every Sturmian word, at least floor(n/5) distinct length-n factors share a quadratic-size set of distinct abelian squares for all sufficiently large n. Thus the equal-weight mean is asymptotically quadratic, including the unbounded case asked about in §6 of that later paper. This does not assert a positive bound at n = 1. The frequency-weighted mean, like the minimum, is quadratic exactly for bounded partial quotients. Counts are of strings, not Parikh classes. No priority claim. For 1 ≤ q ≤ n the frequency of length-n windows with more than nq distinct nonempty substrings is at most (n−q+1) times the distance from qα to the nearest integer.

[Fici，Dagstuhl Seminar 14111，§3.5，问题 4，第 35 页](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume04/Issue03/DagRep.4.3/DagRep.4.3.pdf#page=37)。已知否定答案及一致判据的另一证明，参见 [Fici–Mignosi–Shallit 推论 26](https://arxiv.org/pdf/1701.00948#page=17)。附加结论：每个 Sturmian 词对所有充分大的 n，至少 ⌊n/5⌋ 个不同长 n 因子共有二次量级的不同阿贝尔平方。按不同因子等权平均渐近为二次量级（不要求 n = 1 时有正下界），包括后续论文 §6 询问的部分商无界情形；按出现频率加权则与最小值一样，当且仅当部分商有界时为二次量级。按字串而非 Parikh 类计数，不主张首创。 对 1≤q≤n，含多于 nq 个不同非空子串的长 n 窗口，其频率至多为 (n−q+1) 乘以 qα 到最近整数的距离。

## Verification

With trusted preinstalled native Lean 4.36.0 (bundled Std) and Python 3 first on PATH, from the source root: unset LEAN_PATH LEAN_SRC_PATH; lean --version; lean -j1 Key.lean; python3 -IB check.py. Confirm the version first. No Lake or Mathlib is required by these commands. Do not assume a repackaged wrapper works offline; a lake env fallback may resolve external dependencies. The 27 axiom reports use only propext, Classical.choice and Quot.sound. Lean covers block equality, periods, the explicit counterexample, Question 4, shared families, both directions of the bounded-exponent criterion and the deterministic substring bound and defect implication. Paper only: the cumulative-count interpretation, asymptotics, classical Sturmian characterizations, means, probabilities, rotation and continued fractions. Separate PDF build: tectonic --only-cached --untrusted paper/main.tex (0.17.0).

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [G. Fici · Dagstuhl Reports 4(3), 28–46 (2014), §3.5, Question 4, p. 35](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume04/Issue03/DagRep.4.3/DagRep.4.3.pdf#page=37)
- [Dagstuhl Seminar 14111 · report record](https://doi.org/10.4230/DagRep.4.3.28)
- [G. Fici and F. Mignosi · WORDS 2015, pp. 122–134 · author version, Corollary 3 and conclusion](https://arxiv.org/pdf/1506.03562#page=11)
- [WORDS 2015 · conference chapter](https://doi.org/10.1007/978-3-319-23660-5_11)
- [G. Fici, F. Mignosi and J. Shallit · Theoretical Computer Science 684 (2017), 29–42](https://doi.org/10.1016/j.tcs.2017.02.012)
- [Author version · Corollary 26 and §6, p. 17](https://arxiv.org/pdf/1701.00948#page=17)
- [G. Fici and S. Puzynina · survey, Definitions 4–5](https://arxiv.org/pdf/2207.09937#page=11)
- [Š. Starosta · Isabelle/HOL background](https://arxiv.org/abs/2303.11445)
- [Fici, Mignosi and Shallit · Propositions 6–7, p. 5 (periodic compression and shared patterns)](https://arxiv.org/pdf/1701.00948#page=5)
- [Fici et al. · Abelian powers and repetitions in Sturmian words, Proposition 3.3](https://arxiv.org/pdf/1506.02797#page=8)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
