module

public import ExpDust.Family

/-! # The multiplier in `exp z = l·z`

Michael Bickford asked, by mail in December 2026, which real `l` gives a solution of `exp z = l·z` with
`Re z · π = 1` on the branch near the fixed point ϱ of exp (numerically `l = 1.00025582512977…`), and guessed
that it is transcendental. Under Schanuel's conjecture it is: `l`, `π` and `Im z` are algebraically
independent (`multiplier_algebraicIndependent`). The question and the guess are his; this file is added with
his permission.

`multiplier_eq` gives the closed form up to `y = Im z`: `l = π·e^{1/π}·cos y` with `tan y = π·y`.
`solution_conj_pi_algebraicIndependent` covers every real algebraic `l ≠ 0` and every non-real solution.

Written by Claude (Anthropic). -/

public section

open Complex Set Diaz Diaz.Consequences Diaz.Consequences.ModTwoPiI

namespace ExpDust.Multiplier

open ExpDust.Family

/-- For a real algebraic `l ≠ 0` and a non-real solution of `exp z = l·z`, the numbers `z`, `z̄`, `π` are
algebraically independent. So no algebraic `l` gives an algebraic relation between them. -/
theorem solution_conj_pi_algebraicIndependent (hS : SchanuelConjecture) {l : ℝ} (hl : IsAlgebraic ℚ (l : ℂ))
    (hl0 : l ≠ 0) {z : ℂ} (h : exp z = l * z) (him : z.im ≠ 0) :
    AlgebraicIndependent ℚ (withPi ![z, (starRingEnd ℂ) z]) := by
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl0
  have h' : exp ((starRingEnd ℂ) z) = l * (starRingEnd ℂ) z := by
    rw [exp_conj, h, map_mul, conj_ofReal]
  have hne : z ≠ (starRingEnd ℂ) z := fun hz => him (conj_eq_iff_im.mp hz.symm)
  refine cycles_pi_algebraicIndependent hS (fun _ => (l : ℂ)⁻¹) _ (fun _ => hl.inv)
    (fun _ => inv_ne_zero hlC) ?_ (Equiv.refl _) ?_
  · intro i j _ hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl
  · intro i
    fin_cases i
    · show (l : ℂ)⁻¹ * exp z = z
      rw [h, inv_mul_cancel_left₀ hlC]
    · show (l : ℂ)⁻¹ * exp ((starRingEnd ℂ) z) = (starRingEnd ℂ) z
      rw [h', inv_mul_cancel_left₀ hlC]

private theorem pi_transcendental (hS : SchanuelConjecture) : Transcendental ℚ (Real.pi : ℂ) :=
  (cycles_pi_algebraicIndependent hS (ι := Fin 0) ![] ![] (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (Equiv.refl _) (fun i => i.elim0)).transcendental none

/-- The multiplier that makes `Re z · π = 1`, in closed form up to `y = Im z`, which solves `tan y = π y`. -/
theorem multiplier_eq {l : ℝ} {z : ℂ} (h : exp z = l * z) (hre : z.re * Real.pi = 1) :
    l = Real.pi * Real.exp (1 / Real.pi) * Real.cos z.im ∧
      Real.sin z.im = Real.pi * z.im * Real.cos z.im := by
  have hpi := Real.pi_ne_zero
  have hx : z.re = 1 / Real.pi := by field_simp; linarith
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [exp_re, hx] at h1
  rw [exp_im, hx] at h2
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, hx] at h1 h2
  have hl : l = Real.pi * Real.exp (1 / Real.pi) * Real.cos z.im := by
    field_simp at h1 ⊢
    linarith
  refine ⟨hl, ?_⟩
  have he := (Real.exp_pos (1 / Real.pi)).ne'
  apply mul_left_cancel₀ he
  rw [h2]
  conv_lhs => rw [hl]
  ring

/-- **The multiplier.** If `l` is real, `exp z = l·z`, `Re z · π = 1` and `Im z ≠ 0`, then `l`, `π` and `Im z` are
algebraically independent over `ℚ`, under Schanuel's conjecture. -/
theorem multiplier_algebraicIndependent (hS : SchanuelConjecture) {l : ℝ} {z : ℂ} (h : exp z = l * z)
    (hre : z.re * Real.pi = 1) (him : z.im ≠ 0) :
    AlgebraicIndependent ℚ ![(l : ℂ), (Real.pi : ℂ), (z.im : ℂ)] := by
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hl0 : (l : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h; exact exp_ne_zero _ h
  have h' : exp ((starRingEnd ℂ) z) = l * (starRingEnd ℂ) z := by
    rw [exp_conj, h, map_mul, conj_ofReal]
  have hx : z.re ≠ 0 := by intro h0; rw [h0, zero_mul] at hre; exact zero_ne_one hre
  have hreC : (z.re : ℂ) = (Real.pi : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]; congr 1; exact eq_inv_of_mul_eq_one_left hre
  have hz : z = (Real.pi : ℂ)⁻¹ + z.im * I := by rw [← hreC]; exact (re_add_im z).symm
  have hzb : (starRingEnd ℂ) z = (Real.pi : ℂ)⁻¹ - z.im * I := by
    conv_lhs => rw [hz]
    simp [sub_eq_add_neg]
  have hzb0 : (starRingEnd ℂ) z ≠ 0 := by
    intro h0; apply hx; have := congrArg Complex.re h0; simpa using this
  have hli : LinearIndependent ℤ ![z, (starRingEnd ℂ) z, (Real.pi : ℂ) * I] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      zsmul_eq_mul] at hg
    have h1 := congrArg Complex.re hg
    have h2 := congrArg Complex.im hg
    simp at h1 h2
    have h01 : (g 1 : ℝ) = -g 0 := by
      have : ((g 0 : ℝ) + g 1) * z.re = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hx
    have hy : 2 * (g 0 : ℝ) * z.im = -(g 2 * Real.pi) := by rw [h01] at h2; linarith
    have hg0 : g 0 = 0 := by
      by_contra hne
      -- `u = z / z̄` is a root of unity, which makes `π²` algebraic
      set u : ℂ := z / (starRingEnd ℂ) z with hu_def
      have hu : u = exp (2 * z.im * I) := by
        rw [show (2 * z.im * I : ℂ) = z - (starRingEnd ℂ) z by rw [sub_conj]; push_cast; ring,
          exp_sub, h, h', mul_div_mul_left _ _ hl0]
      have hu1 : u ^ (2 * g 0) = 1 := by
        rw [hu, ← exp_intCast_mul]
        have : ((2 * g 0 : ℤ) : ℂ) * (2 * z.im * I) = ((-g 2 : ℤ) : ℂ) * (2 * Real.pi * I) := by
          have hyC : (2 * (g 0 : ℂ) * z.im) = -(g 2 * Real.pi) := by exact_mod_cast congrArg (Complex.ofReal) hy
          push_cast
          linear_combination (2 * I) * hyC
        rw [this]; exact exp_int_mul_two_pi_mul_I _
      have hualg : IsAlgebraic ℚ u := by
        have hnat : u ^ (2 * g 0).natAbs = 1 := by
          rcases Int.natAbs_eq (2 * g 0) with h3 | h3
          · rw [h3, zpow_natCast] at hu1; exact hu1
          · rw [h3, zpow_neg, zpow_natCast, inv_eq_one] at hu1; exact hu1
        refine IsAlgebraic.of_pow (n := (2 * g 0).natAbs) (by omega) ?_
        rw [hnat]; exact isAlgebraic_one
      have hrel : (g 2 : ℂ) * I * (1 + u) * (Real.pi : ℂ) ^ 2 = 2 * g 0 * (1 - u) := by
        have hyC : (2 * (g 0 : ℂ) * z.im) = -(g 2 * Real.pi) := by exact_mod_cast congrArg (Complex.ofReal) hy
        have e1 : z = u * (starRingEnd ℂ) z := by rw [hu_def, div_mul_cancel₀ _ hzb0]
        rw [hzb] at e1
        rw [show z = (Real.pi : ℂ)⁻¹ + z.im * I from hz] at e1
        simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, mul_one, zero_add, add_zero,
          ← ofReal_inv] at e1
        have e2 := congrArg (fun x : ℂ => x * (Real.pi : ℂ)) e1
        simp only [add_mul, sub_mul, mul_sub, mul_assoc] at e2
        push_cast at e2
        field_simp at e2
        linear_combination (Real.pi * I * (1 + u)) * hyC - (2 * (g 0 : ℂ)) * e2
      have hu2 : 1 + u ≠ 0 := by
        intro h3
        rw [h3, mul_zero, zero_mul] at hrel
        have : u = -1 := by linear_combination h3
        rw [this] at hrel
        have : (g 0 : ℂ) = 0 := by linear_combination -hrel / 4
        exact hne (by exact_mod_cast this)
      have hg2 : (g 2 : ℂ) ≠ 0 := by
        intro h3
        have h4 : (g 2 : ℝ) = 0 := by exact_mod_cast h3
        rw [h4, zero_mul, neg_zero] at hy
        rcases mul_eq_zero.mp hy with h5 | h5
        · exact hne (by have : (g 0 : ℝ) = 0 := by linarith
                        exact_mod_cast this)
        · exact him h5
      have hpi2 : (Real.pi : ℂ) ^ 2 = 2 * g 0 * (1 - u) * ((g 2 : ℂ) * I * (1 + u))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero (mul_ne_zero hg2 I_ne_zero) hu2), ← hrel]; ring
      refine pi_transcendental hS (IsAlgebraic.of_pow (n := 2) two_pos ?_)
      rw [hpi2]
      exact ((((isAlgebraic_natCast (R := ℚ) (A := ℂ) 2).mul (isAlgebraic_intCast _)).mul
        (isAlgebraic_one.sub hualg)).mul (((isAlgebraic_intCast _).mul algI).mul
        (isAlgebraic_one.add hualg)).inv)
    have hg1 : g 1 = 0 := by rw [hg0] at h01; simpa using h01
    have hg2 : g 2 = 0 := by
      rw [hg0] at hy
      have : (g 2 : ℝ) * Real.pi = 0 := by simp at hy; simpa using hy
      rcases mul_eq_zero.mp this with h | h
      · exact_mod_cast h
      · exact absurd h Real.pi_ne_zero
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  have hliQ := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hli
  set t : Fin 3 → ℂ := ![(l : ℂ), (Real.pi : ℂ), (z.im : ℂ)]
  have hl : IsAlgebraic (Algebra.adjoin ℚ (range t)) (l : ℂ) := Fork.alg_mem ⟨0, rfl⟩
  have hp : IsAlgebraic (Algebra.adjoin ℚ (range t)) (Real.pi : ℂ) := Fork.alg_mem ⟨1, rfl⟩
  have hy : IsAlgebraic (Algebra.adjoin ℚ (range t)) (z.im : ℂ) := Fork.alg_mem ⟨2, rfl⟩
  have hI : IsAlgebraic (Algebra.adjoin ℚ (range t)) I := Fork.alg_ofQ algI
  have hzA : IsAlgebraic (Algebra.adjoin ℚ (range t)) z := by rw [hz]; exact hp.inv.add (hy.mul hI)
  have hzbA : IsAlgebraic (Algebra.adjoin ℚ (range t)) ((starRingEnd ℂ) z) := by
    rw [hzb]; exact hp.inv.sub (hy.mul hI)
  refine schanuel_fintype hS _ t hliQ (fun i => ?_) (fun i => ?_)
  · fin_cases i
    · exact hzA
    · exact hzbA
    · exact hp.mul hI
  · fin_cases i
    · show IsAlgebraic _ (exp z)
      rw [h]; exact hl.mul hzA
    · show IsAlgebraic _ (exp ((starRingEnd ℂ) z))
      rw [h']; exact hl.mul hzbA
    · show IsAlgebraic _ (exp (Real.pi * I))
      rw [exp_pi_mul_I]; exact isAlgebraic_one.neg

/-- In particular the multiplier is transcendental, as Bickford suggested. -/
theorem multiplier_transcendental (hS : SchanuelConjecture) {l : ℝ} {z : ℂ} (h : exp z = l * z)
    (hre : z.re * Real.pi = 1) (him : z.im ≠ 0) : Transcendental ℚ (l : ℂ) :=
  (multiplier_algebraicIndependent hS h hre him).transcendental 0

end ExpDust.Multiplier
