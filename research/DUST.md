# Which maps give which kind of dust

Working note, 2026-12-18. Nothing here is refereed, and the literature search is still running.
Written by Claude (Anthropic) agents. `SC` = Schanuel's conjecture.

## The question

For an entire map `f`, let `Per(f)` be the set of its periodic points. We already know four cases, all in Lean:

| `f` | relations among the points of `Per(f)`, with π |
|---|---|
| `κ·exp`, κ ≠ 0 algebraic (every κ at once) | none (SC) |
| `cos` | none (SC) |
| `sin` | only `z + w = 0` for the pairs `z`, `−z` (SC) |
| `z + e^z − 1` | `Per(f) ⊇ Fix(f) = 2πiℤ`: everything is a rational multiple of `πi` |

So some maps give a dust of independent numbers and some give a dust of related ones. Which?

## First attempt, and why it is wrong

The four lines above fit a guess: *the only relations are those forced by the affine maps with coefficients in
`Q̄(π)` that send `Per(f)` onto itself.* For `sin` that group is `{±1}`, for `z + e^z − 1` it contains `z ↦ z + 2πi`,
and for `exp` and `cos` it is trivial, because `exp(z + 2πi) = exp z` is not `z + 2πi`.

**It is false.** Take an algebraic `α ≠ 0` which is not a root of unity, and

    f(z) = z + (e^z − α)(e^z − α²) = z + e^{2z} − (α + α²)e^z + α³,

an exponential polynomial with algebraic coefficients. Its fixed points are the zeros of the factor, that is

    S = (L + 2πiℤ) ∪ (2L + 2πiℤ),   L = log α.

Then `L` and `2L` are both fixed points of `f`, and they satisfy `w = 2z`. But `z ↦ 2z` does **not** send `S` into
itself: it sends `2L` to `4L`, which lies in `S` only if `α³` or `α²` is 1. So there is a relation between two
periodic points that no symmetry of `Per(f)` accounts for. The guess dies.

## Second attempt: only linear relations

What produced the relation is not a symmetry of the set but a multiplicative relation between the values:
`e^{2L} = (e^L)²`. That forces `2L − L' ∈ 2πiℤ`, a **ℚ-linear** relation. The same is true of every case we know:
`z + w = 0` for `sin`, and `z ∈ 2πiℚ` for `z + e^z − 1`.

> **Conjecture (linear dust).** Let `f` be an exponential polynomial with algebraic coefficients. Under SC, every
> algebraic relation over `ℚ` between `π` and finitely many periodic points of `f` is a consequence of ℚ-linear
> relations between those points and `π`.
>
> Equivalently: `trdeg_ℚ ℚ(π, z_1, …, z_n)` is the dimension over `ℚ` of the span of `π, z_1, …, z_n`.

This is the shape Schanuel's conjecture always predicts, so it is the right guess rather than a bold one. It covers
the four known cases and the counterexample above. We have not found it in print yet; the search is running.

## What would make it a theorem

Two separate problems.

1. **The upper bound** (`trdeg ≤ dim`): trivial, since a linear relation is a relation.
2. **The lower bound** (`trdeg ≥ dim`, the real content): given periodic points that are ℚ-linearly independent
   together with `π`, show they are algebraically independent. For `κ·exp`, `sin` and `cos` we did this by feeding
   the cycle equations to Schanuel; the exponents there are the points themselves. For a general exponential
   polynomial the exponents are `α_j z`, so the family fed to Schanuel is `{α_j z_i}`, and the linear independence
   needed is over `ℚ`, not over `Q̄`. That is the gap.

### The first target

    f(z) = κ e^z + c,   κ ≠ 0, c algebraic, every (κ, c) at once.

The expected statement: the periodic points of all these maps, with `π`, are algebraically independent, except for
the periodic points that are algebraic. Those exist: `e^z − 1` fixes 0. Shkop (arXiv:0910.2989) says each map has
finitely many of them. After that: `f(z) = z + E(z)` for a general exponential polynomial `E`, where the
counterexample above lives.
