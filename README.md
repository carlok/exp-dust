# Two dusts

The map exp has a fixed point ϱ = 0.31813… + 1.33723… i. It lies in two countable sets of transcendental numbers,
both dense in the plane:

- its images under Möbius maps with rational coefficients, where **any two** points satisfy a polynomial equation;
- the periodic points of exp, where **no finite number** of points satisfies one, if Schanuel's conjecture holds.

![Two panels in the same window: on the left the Möbius images of ϱ, a cloud filling the frame; on the right the
periodic points of exp, on hairs around the unit circle. ϱ is ringed in both.](docs/figures/two_dusts.png)

<sub>Both panels use the same window and the same scale. Drawn by
[docs/figures/two_dusts.py](docs/figures/two_dusts.py), standard library only.</sub>

This repository proves that contrast in Lean 4, on top of
[diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean). Three of the results answer open questions in
Michael Bickford's [arXiv:2606.01668](https://arxiv.org/abs/2606.01668); a fourth answers a question he asked by
mail, and is here with his permission.

- **[carlok.github.io/exp-dust](https://carlok.github.io/exp-dust/)** — pick two points of a dust and read the
  equation between them, or see that there is none. Source: [site/index.html](site/index.html), one file, no
  dependencies.
- **[docs/periodic-points.md](docs/periodic-points.md)** — the same theorems in prose, with the proofs.
- **[paper/exp-dust.pdf](paper/exp-dust.pdf)** — five pages, statements only, with the sources and the Lean
  names. LaTeX source and a Makefile next to it.
- **[research/DUST.md](research/DUST.md)** — which maps give which dust. Open, with one guess already dead.

## Results

| Statement | Lean | Needs Schanuel | Source |
|---|---|---|---|
| The Möbius dust of ϱ is dense, every point of it is transcendental, and any two points are algebraically dependent | [`Moebius.fixedPoint_moebiusOrbit`](ExpDust/MoebiusDust.lean) | no | ours |
| exp(z) − log(z) = 2πin, n ≥ 1, has exactly one solution in each strip (2m − 1)π < Im z ≤ (2m + 1)π | [`Spectrum.existsUnique_strip`](ExpDust/Spectrum.lean) | no | Devaney–Krych 1984, after a change of strips |
| Those solutions, with π, are algebraically independent | [`Spectrum.solutions_pi_algebraicIndependent`](ExpDust/Spectrum.lean) | yes | ours |
| All periodic points of all maps κ·exp, κ ≠ 0 algebraic, with π, are algebraically independent | [`Family.periodicPoints_pi_algebraicIndependent`](ExpDust/Family.lean) | yes | the fixed-point case is in Waldschmidt's slides; the rest ours |
| For the maps w ↦ λw + Q(eʷ) with algebraic data, periodic points are algebraically independent with π exactly when they are ℚ-linearly independent with 2πi | [`Linear.cycles_algebraicIndependent_iff`](ExpDust/Linear.lean) | yes | ours |
| For w ↦ λw + Q(eʷ) with algebraic data and λ ≠ 1, distinct non-zero fixed points are ℚ-linearly independent with 2πi, hence algebraically independent with π; for λ = 1 the relations are those of the roots of Q | [`FixedPoints.fixedPoints_algebraicIndependent`](ExpDust/FixedPoints.lean) | yes | without π, Marker 2006 (J. Symbolic Logic 71), Theorem 3.3 of the preprint; π, 2πi and λ = 1 ours |
| For w ↦ λw + Q(eʷ) with algebraic data and λ not a root of unity, all non-zero periodic points are ℚ-linearly independent with 2πi, hence algebraically independent with π; for period ≤ 2 it suffices that λ ≠ ±1, and at λ = ±1 there are relations | [`Periodic.periodicPoints_pi_algebraicIndependent`](ExpDust/Periodic.lean) | yes | ours; two blind referees: correct, routine 2/5; fixed points of eᶻ without π in Pellarin 2017 |
| All periodic points of all maps w ↦ κ·eʷ + c with κ ≠ 0 and c algebraic, whose orbit avoids 0, with π, are algebraically independent | [`Affine.periodicPoints_pi_algebraicIndependent`](ExpDust/Affine.lean) | yes | ours; generalises the line above |
| The set of zᵐ·(conj z)ⁿ for a fixed point z of exp is free exactly when Im(z)/π is irrational | [`Bickford.lattice_free_iff`](ExpDust/Bickford.lean) | no | Theorem 8 of arXiv:2606.01668 |
| That same condition is, under Schanuel, the algebraic independence of z, conj z and π | [`Bickford.algebraicIndependent_iff`](ExpDust/Bickford.lean) | yes | converts Open Question 2 of arXiv:2606.01668 |
| If exp(z) = λz with λ real, Re(z)·π = 1 and Im z ≠ 0, then λ, π and Im z are algebraically independent; so λ = 1.00025582512977…, on the branch near ϱ, is transcendental | [`Multiplier.multiplier_algebraicIndependent`](ExpDust/Multiplier.lean) | yes | question and guess of M. Bickford, by mail, added with his permission |
| If f(a, eᵃ) = 0 with a ≠ 0 and f irreducible in both variables, then a has no closed form | [`ClosedForm.lin`](ExpDust/NoClosedForm.lean) | yes | F.-C. Lin 1983, quoted through Chow |
| 1 − Re(ϱ)·π has no closed form | [`ClosedForm.fixedPoint_gap_not_mem`](ExpDust/NoClosedForm.lean) | yes | ours |

"Needs Schanuel" means the conjecture is an explicit hypothesis `hS : SchanuelConjecture`. Every theorem in the
repository depends on the axioms `propext`, `Classical.choice` and `Quot.sound`, and on nothing else:

```
lake env lean Audit.lean
```

## What this is not

- Not refereed. No one outside the project has read it.
- Where no source is named, we did not find one. That is not a claim that there is none.
- Lean checks the proofs. It does not check that a statement says what the prose says.
- Anthropic's Claude agents, through Claude Code, wrote the proofs, the Lean code and the text.

The density of the periodic points of exp is Misiurewicz's theorem (1981). We cite it; we do not prove it.

## Build

Lean and Mathlib v4.36.0.

```
lake exe cache get
lake build
```

## Related

- [diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean) — the library this is built on: cycles of exp,
  sin and cos, towers of exponentials, Lindemann–Weierstrass, consequences of Schanuel's conjecture.
- [openai-math-v436-four-exp](https://github.com/carlok/openai-math-v436-four-exp) and
  [openai-schanuel-build-check](https://github.com/carlok/openai-schanuel-build-check) — a port and a build check of
  the proof of Schanuel's conjecture that OpenAI published in December 2026.
- [moebius-transcendental-lean](https://github.com/carlok/moebius-transcendental-lean) — Möbius maps with algebraic
  coefficients, and conjugation, acting on transcendental numbers.
- [Geometric rigidity and algebraic symmetries of complex transcendental numbers](https://carlok.github.io/book/pdfs/articles/math/geometric_rigidity_complex_transcendentals.pdf)
  — Theorem 3.2 and Lemma 3.4 are the transcendence and the density of Möbius orbits.
- [carlok.github.io](https://carlok.github.io/) and the [GigaLean index](https://gigalean.org/@carlok).
