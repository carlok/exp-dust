module

public import ExpDust.Linear
public import ExpDust.MoebiusDust

/-! # The multiplicative lattice of a fixed point of `exp`

Let `z` be a fixed point of `exp` and write `zc` for `conj z`. The set `{z ^ m * conj z ^ n | m n : ℤ}` is free
-- no relation `z ^ m * conj z ^ n = 1` other than `m = n = 0` -- exactly when `z.im / π` is irrational. That is
the hypothesis of Theorem 8 of arXiv:2606.01668 (Michael Bickford, who uses they/them), where it makes
`Λ_ϱ = {ϱ ^ m ϱ̄ ^ n}` aperiodic. It is also exactly the `ℚ`-linear independence hypothesis that the dust
dichotomy of `ExpDust.Linear` consumes: `2πi`, `z` and `zc` are `ℚ`-linearly independent under the same
condition. So under Schanuel's conjecture that paper's Open Question 2 -- is `z.im / π` irrational? -- is
equivalent to the algebraic independence of `z`, `conj z` and `π`.

This **converts** the open question into another one; it does not settle it. Both sides stay open.

* `fixedPoint_re_ne_zero`, `exp_conj_fixedPoint`: two facts with no conjecture.
* `lattice_eq_one_iff`: `z ^ m * zc ^ n = 1` is the congruence `m z + n zc ≡ 0` modulo `2πiℤ`.
* `lattice_free_iff`: the lattice is free iff `z.im / π` is irrational.
* `linearIndependent_iff`: the same condition is `ℚ`-linear independence of `2πi`, `z` and `zc`.
* `algebraicIndependent_iff`: under Schanuel's conjecture, the same condition is the algebraic independence of
  `z`, `zc` and `π`.

Written by Claude (Anthropic). -/

public section

open Complex Set Diaz Diaz.Consequences Diaz.Consequences.ModTwoPiI

namespace ExpDust.Bickford

variable {z : ℂ}

/-- A fixed point of `exp` has nonzero real part. -/
theorem fixedPoint_re_ne_zero (hz : exp z = z) : z.re ≠ 0 := by
  intro h
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  rw [exp_re, h, Real.exp_zero, one_mul] at hre
  rw [exp_im, h, Real.exp_zero, one_mul] at him
  have hsq : (z.im - 1) * (z.im + 1) = 0 := by
    have h1 := Real.sin_sq_add_cos_sq z.im
    rw [hre, him] at h1
    linear_combination h1
  rcases mul_eq_zero.mp hsq with h1 | h1
  · rw [show z.im = 1 by linarith] at hre
    linarith [Real.cos_one_pos]
  · rw [show z.im = -1 by linarith, Real.cos_neg] at hre
    linarith [Real.cos_one_pos]

/-- The conjugate of a fixed point of `exp` is again a fixed point of `exp`. -/
theorem exp_conj_fixedPoint (hz : exp z = z) : exp ((starRingEnd ℂ) z) = (starRingEnd ℂ) z := by
  rw [Complex.exp_conj, hz]

/-- A multiplicative relation between `z` and `conj z` is an additive congruence modulo `2πiℤ`. -/
theorem lattice_eq_one_iff (hz : exp z = z) (m n : ℤ) :
    z ^ m * (starRingEnd ℂ) z ^ n = 1 ↔
      ∃ k : ℤ, (m : ℂ) * z + (n : ℂ) * (starRingEnd ℂ) z = (k : ℂ) * (2 * Real.pi * I) := by
  have hprod : z ^ m * (starRingEnd ℂ) z ^ n
      = exp ((m : ℂ) * z + (n : ℂ) * (starRingEnd ℂ) z) := by
    rw [Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_intCast_mul, hz, exp_conj_fixedPoint hz]
  rw [hprod]
  exact Complex.exp_eq_one_iff

/-- Real and imaginary parts of a real-coefficient relation between `2πi`, `z` and `conj z`. -/
private theorem re_im_split {a b c : ℝ}
    (h : (a : ℂ) * (2 * Real.pi * I) + (b : ℂ) * z + (c : ℂ) * (starRingEnd ℂ) z = 0) :
    (b + c) * z.re = 0 ∧ 2 * a * Real.pi + (b - c) * z.im = 0 := by
  rw [Complex.ext_iff] at h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat] at h
  exact ⟨by linear_combination h.1, by linear_combination h.2⟩

/-- The `ℝ`-relation between `2πi`, `z` and `conj z` carried by `z.im = q π`. -/
private theorem rel_of_im_eq {q : ℚ} (hq : z.im = q * Real.pi) :
    (-(q.num : ℂ)) * (2 * Real.pi * I) + (q.den : ℂ) * z
      + (-(q.den : ℂ)) * (starRingEnd ℂ) z = 0 := by
  have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnum : (q.den : ℝ) * z.im = (q.num : ℝ) * Real.pi := by
    rw [hq, ← mul_assoc, Rat.cast_def]
    field_simp
  have hnumC : (q.den : ℂ) * (z.im : ℂ) = (q.num : ℂ) * (Real.pi : ℂ) := by exact_mod_cast hnum
  have hsub : z - (starRingEnd ℂ) z = 2 * (z.im : ℂ) * I := by
    rw [Complex.sub_conj]; push_cast; ring
  linear_combination (q.den : ℂ) * hsub + 2 * I * hnumC

/-- **The lattice is free exactly when `z.im / π` is irrational.** -/
theorem lattice_free_iff (hz : exp z = z) :
    (∀ m n : ℤ, z ^ m * (starRingEnd ℂ) z ^ n = 1 → m = 0 ∧ n = 0) ↔
      ¬ ∃ q : ℚ, z.im = q * Real.pi := by
  constructor
  · rintro hfree ⟨q, hq⟩
    have hrel : ((q.den : ℤ) : ℂ) * z + ((-(q.den : ℤ) : ℤ) : ℂ) * (starRingEnd ℂ) z
        = ((q.num : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast
      linear_combination rel_of_im_eq hq
    have hzero := (hfree (q.den : ℤ) (-(q.den : ℤ))
      ((lattice_eq_one_iff hz _ _).mpr ⟨q.num, hrel⟩)).1
    exact q.den_nz (by exact_mod_cast hzero)
  · intro hirr m n hmn
    obtain ⟨k, hk⟩ := (lattice_eq_one_iff hz m n).mp hmn
    obtain ⟨h1, h2⟩ := re_im_split (z := z) (a := -(k : ℝ)) (b := (m : ℝ)) (c := (n : ℝ)) (by
      push_cast
      linear_combination hk)
    have hmn0 : (m : ℝ) + (n : ℝ) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h (fixedPoint_re_ne_zero hz)
    have h3 : 2 * (m : ℝ) * z.im = 2 * (k : ℝ) * Real.pi := by
      linear_combination h2 + z.im * hmn0
    have hm0 : m = 0 := by
      by_contra hm
      refine hirr ⟨(k : ℚ) / (m : ℚ), ?_⟩
      have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      push_cast
      rw [div_mul_eq_mul_div, eq_div_iff hm']
      linear_combination h3 / 2
    refine ⟨hm0, ?_⟩
    have hn : (n : ℝ) = 0 := by rw [hm0] at hmn0; push_cast at hmn0; linarith
    exact_mod_cast hn

/-- **The same condition as `ℚ`-linear independence of `2πi`, `z` and `conj z`.** -/
theorem linearIndependent_iff (hz : exp z = z) :
    LinearIndependent ℚ (fun o : Option (Fin 2) => o.elim (2 * Real.pi * I) ![z, (starRingEnd ℂ) z]) ↔
      ¬ ∃ q : ℚ, z.im = q * Real.pi := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · rintro hli ⟨q, hq⟩
    have hsum : ∑ o : Option (Fin 2),
        (fun o : Option (Fin 2) => o.elim (-(q.num : ℚ)) ![(q.den : ℚ), -(q.den : ℚ)]) o •
          (fun o : Option (Fin 2) => o.elim (2 * Real.pi * I) ![z, (starRingEnd ℂ) z]) o = 0 := by
      rw [Fintype.sum_option, Fin.sum_univ_two]
      simp only [Option.elim_none, Option.elim_some, Matrix.cons_val_zero, Matrix.cons_val_one,
        Rat.smul_def]
      push_cast
      linear_combination rel_of_im_eq hq
    have hzero := hli _ hsum (some 0)
    simp only [Option.elim_some, Matrix.cons_val_zero] at hzero
    exact q.den_nz (by exact_mod_cast hzero)
  · intro hirr g hg
    rw [Fintype.sum_option, Fin.sum_univ_two] at hg
    simp only [Option.elim_none, Option.elim_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      Rat.smul_def] at hg
    obtain ⟨h1, h2⟩ := re_im_split (z := z) (a := (g none : ℝ)) (b := (g (some 0) : ℝ))
      (c := (g (some 1) : ℝ)) (by push_cast; linear_combination hg)
    have hbc : (g (some 0) : ℝ) + (g (some 1) : ℝ) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h (fixedPoint_re_ne_zero hz)
    have hb0 : g (some 0) = 0 := by
      by_contra hb
      refine hirr ⟨-(g none) / g (some 0), ?_⟩
      have hb' : ((g (some 0) : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
      push_cast
      rw [div_mul_eq_mul_div, eq_div_iff hb']
      linear_combination (h2 + z.im * hbc) / 2
    have hc0 : g (some 1) = 0 := by
      have : ((g (some 1) : ℚ) : ℝ) = 0 := by rw [hb0] at hbc; push_cast at hbc; linarith
      exact_mod_cast this
    have ha0 : g none = 0 := by
      have hpi : ((g none : ℚ) : ℝ) * Real.pi = 0 := by
        rw [hb0, hc0] at h2; push_cast at h2; linarith
      rcases mul_eq_zero.mp hpi with h | h
      · exact_mod_cast h
      · exact absurd h Real.pi_ne_zero
    rintro (_ | i)
    · exact ha0
    · fin_cases i
      · exact hb0
      · exact hc0

/-- **Under Schanuel's conjecture, the same condition is the algebraic independence of `z`, `zc` and `π`.**
This converts Open Question 2 of arXiv:2606.01668 into a transcendence statement; it settles neither side. -/
theorem algebraicIndependent_iff (hS : SchanuelConjecture) (hz : exp z = z) :
    AlgebraicIndependent ℚ (withPi ![z, (starRingEnd ℂ) z]) ↔ ¬ ∃ q : ℚ, z.im = q * Real.pi := by
  refine Iff.trans ?_ (linearIndependent_iff hz)
  refine Linear.cycles_algebraicIndependent_iff hS ![z, (starRingEnd ℂ) z] 0
    (fun _ => Polynomial.X) (Equiv.refl (Fin 2)) (fun _ => ?_) (fun _ n => ?_) (fun _ => ?_)
    (fun i => ?_)
  · simpa using isAlgebraic_zero (R := ℚ) (A := ℂ)
  · rw [Polynomial.coeff_X]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  · simp
  · fin_cases i <;> simp [hz, exp_conj_fixedPoint hz]

end ExpDust.Bickford
