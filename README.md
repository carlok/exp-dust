# Two dusts

Lean 4 proofs and a small explorer. Not refereed: no referee outside the project has read any of it, and where no
source is named we did not find one, which does not mean that there is none.

The map exp has a fixed point ϱ = 0.31813… + 1.33723… i. It belongs to two countable sets that are both dense in
the plane and consist of transcendental numbers:

- its images under Möbius maps with rational coefficients, where **any two** points satisfy a polynomial equation;
- the periodic points of exp, where, if Schanuel's conjecture holds, **no finite number** of points satisfies one.

![Two clouds of points that contain ϱ](docs/figures/two_dusts.png)

This repository proves statements around that contrast in Lean 4, on top of
[diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean). The text with proofs is in
[docs/periodic-points.md](docs/periodic-points.md), and the open question of which maps give which dust is in [research/DUST.md](research/DUST.md). Three of the results answer open questions in Michael
Bickford's paper [arXiv:2606.01668](https://arxiv.org/abs/2606.01668). Two of the theorems are not ours: the strip
theorem is Devaney and Krych (1984) after a change of strips, and the closed-form theorem is F.-C. Lin (1983).

| Lean | Statement | Assumes Schanuel |
|---|---|---|
| [`Moebius.fixedPoint_moebiusOrbit`](ExpDust/MoebiusDust.lean) | the Möbius dust of a fixed point of exp is dense, all its points are transcendental, any two are algebraically dependent | no |
| [`Spectrum.existsUnique_strip`](ExpDust/Spectrum.lean) | exp(z) − log(z) = 2πin, n ≥ 1, has exactly one solution in each strip (2m − 1)π < Im z ≤ (2m + 1)π (Devaney–Krych 1984) | no |
| [`Spectrum.solutions_pi_algebraicIndependent`](ExpDust/Spectrum.lean) | all those solutions, with π, are algebraically independent | yes |
| [`Family.periodicPoints_pi_algebraicIndependent`](ExpDust/Family.lean) | all periodic points of all maps κ·exp, κ ≠ 0 algebraic, with π, are algebraically independent | yes |
| [`Linear.cycles_algebraicIndependent_iff`](ExpDust/Linear.lean) | for the maps `w ↦ λw + Q(eʷ)` with algebraic data, periodic points are algebraically independent with π exactly when they are ℚ-linearly independent with 2πi | yes |
| [`ClosedForm.lin`](ExpDust/NoClosedForm.lean) | F.-C. Lin's theorem (1983): if f(a, eᵃ) = 0 with a ≠ 0 and f irreducible in both variables, a has no closed form | yes |
| [`ClosedForm.fixedPoint_gap_not_mem`](ExpDust/NoClosedForm.lean) | 1 − Re(ϱ)·π has no closed form | yes |

Every theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`
(`lake env lean Audit.lean`). "Assumes Schanuel" means that the conjecture is an explicit hypothesis
`hS : SchanuelConjecture`.

**Who did what.** Anthropic's Claude agents, through Claude Code, wrote the proofs, the Lean code and the text.
Lean checks the proofs; it does not check that a statement says what the text says.

**Not proved here.** That the periodic points of exp are dense: this is a theorem of Misiurewicz (1981), which we cite.

## Explorer

**[carlok.github.io/exp-dust](https://carlok.github.io/exp-dust/)**: pick two points of a dust, and the page shows
the equation between them, or says that there is none if Schanuel's conjecture holds. The source is
[site/index.html](site/index.html), one file with no dependencies.

## Build

Lean and Mathlib v4.36.0.

```
lake exe cache get
lake build
```

## Related repositories and pages

- [diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean): the library used here; cycles of exp, sin and cos,
  towers of exponentials, Lindemann–Weierstrass, consequences of Schanuel's conjecture.
- [openai-math-v436-four-exp](https://github.com/carlok/openai-math-v436-four-exp) and
  [openai-schanuel-build-check](https://github.com/carlok/openai-schanuel-build-check): a port and a build check of the
  proof of Schanuel's conjecture that OpenAI published in December 2026.
- [moebius-transcendental-lean](https://github.com/carlok/moebius-transcendental-lean): Möbius maps with algebraic
  coefficients and complex conjugation acting on transcendental numbers.
- [moebius-symmetry-curves-lean](https://github.com/carlok/moebius-symmetry-curves-lean) and
  [curve-symmetry-lean](https://github.com/carlok/curve-symmetry-lean): symmetries of real curves.
- [Geometric rigidity and algebraic symmetries of complex transcendental numbers](https://carlok.github.io/book/pdfs/articles/math/geometric_rigidity_complex_transcendentals.pdf):
  Theorem 3.2 and Lemma 3.4 there are the transcendence and density of Möbius orbits with algebraic coefficients.
- [carlok.github.io](https://carlok.github.io/), and the [GigaLean index](https://gigalean.org/@carlok) of these repositories.
