module

public import Diaz.ExpDynamicsMod

/-! # The equation `exp z − log z = 2πi n` and points of period two of `exp`

The strip theorem is a result of Devaney and Krych (*Dynamics of exp(z)*, 1984, §4) after a change of strips; the
proof here is direct. M. Bickford (arXiv:2606.01668, §14, Question 3) asks for existence and uniqueness of a solution `z_n` of
`exp z − log z = 2πi n` (`log` principal) for every `n ≥ 1`.

* `Spectrum.existsUnique_strip`: for `n ≥ 1` and every `m : ℤ` there is exactly one solution in the strip
  `(2m − 1)π < Im z ≤ (2m + 1)π`. So the solution is unique in `−π < Im z ≤ π`, and not unique in `ℂ`.
* `Spectrum.exp_exp_eq`: every solution satisfies `exp (exp z) = z`.
* `Spectrum.two_pi_mul_lt_norm_exp`: in the strip `−π < Im z ≤ π`, the level `‖exp z‖` is greater than `2πn`.
* `Spectrum.solutions_pi_algebraicIndependent`: under Schanuel's conjecture, all the solutions (every `n`, every
  strip) together with `π` are algebraically independent over `ℚ`.

The first three need no conjecture. Written by Claude (Anthropic). -/

public section

open Complex Set Diaz Diaz.Consequences Diaz.Consequences.ModTwoPiI

namespace ExpDust.Spectrum

/-- One step of the inverse dynamics: the `n`-th branch of `log`, then the `m`-th. -/
private noncomputable def step (n m : ℤ) (z : ℂ) : ℂ :=
  log (log z + n * (2 * Real.pi * I)) + m * (2 * Real.pi * I)

private theorem im_branch (n : ℤ) (z : ℂ) :
    (log z + n * (2 * Real.pi * I)).im = arg z + n * (2 * Real.pi) := by
  simp [log_im]

private theorem re_branch (n : ℤ) (z : ℂ) :
    (log z + n * (2 * Real.pi * I)).re = Real.log ‖z‖ := by
  simp [log_re]

private theorem pi_lt_im {n : ℤ} (hn : 1 ≤ n) (z : ℂ) :
    Real.pi < (log z + n * (2 * Real.pi * I)).im := by
  rw [im_branch]
  have h1 := neg_pi_lt_arg z
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Real.pi_pos]

private theorem pi_lt_norm {n : ℤ} (hn : 1 ≤ n) (z : ℂ) :
    Real.pi < ‖log z + n * (2 * Real.pi * I)‖ :=
  (pi_lt_im hn z).trans_le ((le_abs_self _).trans (abs_im_le_norm _))

private theorem one_lt_log_pi : 1 < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  linarith [Real.exp_one_lt_d9, Real.pi_gt_three]

private theorem step_re {n : ℤ} (hn : 1 ≤ n) (m : ℤ) (z : ℂ) : Real.log Real.pi ≤ (step n m z).re := by
  rw [step, re_branch]
  exact Real.log_le_log Real.pi_pos (pi_lt_norm hn z).le

private theorem solution_iff {n : ℤ} (hn : 1 ≤ n) (m : ℤ) (z : ℂ) :
    (exp z - log z = n * (2 * Real.pi * I) ∧ (2 * m - 1) * Real.pi < z.im ∧ z.im ≤ (2 * m + 1) * Real.pi) ↔
      step n m z = z := by
  have hw0 : log z + n * (2 * Real.pi * I) ≠ 0 := by
    intro h
    have := pi_lt_im hn z
    rw [h] at this
    simp at this
    linarith [Real.pi_pos]
  constructor
  · rintro ⟨h, h1, h2⟩
    have hw : log z + n * (2 * Real.pi * I) = exp (z - m * (2 * Real.pi * I)) := by
      rw [exp_sub, exp_int_mul_two_pi_mul_I, div_one]
      linear_combination -h
    have him : (z - m * (2 * Real.pi * I)).im = z.im - m * (2 * Real.pi) := by simp
    rw [step, hw, log_exp (by rw [him]; linarith) (by rw [him]; linarith)]
    ring
  · intro h
    have him : z.im = arg (log z + n * (2 * Real.pi * I)) + m * (2 * Real.pi) := by
      conv_lhs => rw [← h]
      rw [step, im_branch]
    refine ⟨?_, ?_, ?_⟩
    · have : exp z = log z + n * (2 * Real.pi * I) := by
        conv_lhs => rw [← h]
        rw [step, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_log hw0]
      rw [this]; ring
    · rw [him]; linarith [neg_pi_lt_arg (log z + n * (2 * Real.pi * I))]
    · rw [him]; linarith [arg_le_pi (log z + n * (2 * Real.pi * I))]

private theorem step_lipschitz {n : ℤ} (hn : 1 ≤ n) (m : ℤ) :
    LipschitzOnWith (1 / 3) (step n m) {z : ℂ | Real.log Real.pi ≤ z.re} := by
  refine (convex_halfSpace_re_ge _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun z => z⁻¹ / (log z + n * (2 * Real.pi * I))) (fun z hz => ?_) (fun z hz => ?_)
  · have hz1 : 1 < z.re := one_lt_log_pi.trans_le hz
    have h1 : HasDerivAt log z⁻¹ z := hasDerivAt_log (Or.inl (by linarith))
    have h2 := (h1.add_const (n * (2 * Real.pi * I))).clog
      (Or.inr (by have := pi_lt_im hn z; linarith [Real.pi_pos]))
    exact (h2.add_const (m * (2 * Real.pi * I))).hasDerivWithinAt
  · have hz1 : 1 < z.re := one_lt_log_pi.trans_le hz
    have hz2 : 1 ≤ ‖z‖ := (hz1.le.trans (le_abs_self _)).trans (abs_re_le_norm z)
    have hw : 3 ≤ ‖log z + n * (2 * Real.pi * I)‖ :=
      (Real.pi_gt_three.trans (pi_lt_norm hn z)).le
    rw [← NNReal.coe_le_coe, coe_nnNorm, norm_div, norm_inv]
    push_cast
    exact div_le_div₀ zero_le_one (inv_le_one_of_one_le₀ hz2) (by norm_num) hw

/-- **Bickford's Question 3.** For every `n ≥ 1` and every `m`, the equation `exp z − log z = 2πi n` has exactly one
solution in the strip `(2m − 1)π < Im z ≤ (2m + 1)π`. -/
theorem existsUnique_strip {n : ℤ} (hn : 1 ≤ n) (m : ℤ) :
    ∃! z : ℂ, exp z - log z = n * (2 * Real.pi * I) ∧ (2 * m - 1) * Real.pi < z.im ∧
      z.im ≤ (2 * m + 1) * Real.pi := by
  simp only [solution_iff hn m]
  set D : Set ℂ := {z : ℂ | Real.log Real.pi ≤ z.re}
  have hmaps : MapsTo (step n m) D D := fun z _ => step_re hn m z
  have hlip := step_lipschitz hn m
  have hfix : ∀ z, step n m z = z → z ∈ D := fun z h => by
    rw [← h]; exact step_re hn m z
  have hcontr : ContractingWith (1 / 3) (hmaps.restrict (step n m) D D) :=
    ⟨by rw [← NNReal.coe_lt_coe]; norm_num, hlip.mapsToRestrict hmaps⟩
  have hclosed : IsClosed D := isClosed_le continuous_const continuous_re
  obtain ⟨z, hzD, hz, -⟩ := hcontr.exists_fixedPoint' hclosed.isComplete hmaps
    (x := step n m 0) (step_re hn m 0) (edist_ne_top _ _)
  refine ⟨z, hz, fun y hy => ?_⟩
  have h := hlip.dist_le_mul y (hfix y hy) z hzD
  rw [hy, hz] at h
  push_cast at h
  have : dist y z = 0 := by linarith [dist_nonneg (x := y) (y := z)]
  exact dist_eq_zero.mp this

/-- For `n ≥ 1` the solution is unique in `−π < Im z ≤ π`. -/
theorem existsUnique_principal {n : ℤ} (hn : 1 ≤ n) :
    ∃! z : ℂ, exp z - log z = n * (2 * Real.pi * I) ∧ -Real.pi < z.im ∧ z.im ≤ Real.pi := by
  simpa using existsUnique_strip hn 0

/-- In `ℂ` the solution is never unique: for `n ≥ 1` there are infinitely many. -/
theorem infinite_solutions {n : ℤ} (hn : 1 ≤ n) :
    {z : ℂ | exp z - log z = n * (2 * Real.pi * I)}.Infinite := by
  choose f hf using fun m : ℤ => (existsUnique_strip hn m).exists
  refine Set.infinite_of_injective_forall_mem (f := f) (fun a b hab => ?_) fun m => (hf m).1
  have ha := (hf a).2
  have hb := (hf b).2
  rw [hab] at ha
  have h1 : (2 * (a : ℝ) - 1) < 2 * b + 1 := lt_of_mul_lt_mul_right (ha.1.trans_le hb.2) Real.pi_pos.le
  have h2 : (2 * (b : ℝ) - 1) < 2 * a + 1 := lt_of_mul_lt_mul_right (hb.1.trans_le ha.2) Real.pi_pos.le
  have h1' : a < b + 1 := by
    have : (a : ℝ) < b + 1 := by linarith
    exact_mod_cast this
  have h2' : b < a + 1 := by
    have : (b : ℝ) < a + 1 := by linarith
    exact_mod_cast this
  omega

/-- A solution satisfies `exp (exp z) = z`. -/
theorem exp_exp_eq {z : ℂ} (hz : z ≠ 0) {n : ℤ} (h : exp z - log z = n * (2 * Real.pi * I)) :
    exp (exp z) = z := by
  rw [show exp z = log z + n * (2 * Real.pi * I) by rw [← h]; ring, exp_add, exp_int_mul_two_pi_mul_I,
    mul_one, exp_log hz]

/-- In the strip `−π < Im z ≤ π` the level `‖exp z‖` exceeds `2πn`. -/
theorem two_pi_mul_lt_norm_exp {n : ℤ} (hn : 1 ≤ n) {z : ℂ}
    (h : exp z - log z = n * (2 * Real.pi * I)) (h1 : -Real.pi < z.im) (h2 : z.im ≤ Real.pi) :
    2 * Real.pi * n < ‖exp z‖ := by
  have hw : exp z = log z + n * (2 * Real.pi * I) := by rw [← h]; ring
  have him : (exp z).im = arg z + n * (2 * Real.pi) := by rw [hw, im_branch]
  have hpos : 0 < (exp z).im := by
    rw [hw]; linarith [pi_lt_im hn z, Real.pi_pos]
  have hsin : 0 < Real.sin z.im := by
    rw [exp_im] at hpos
    exact pos_of_mul_pos_right hpos (Real.exp_pos _).le
  have hz : 0 < z.im := by
    by_contra hle
    exact absurd hsin (not_lt.mpr (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle) h1.le))
  have harg : 0 < arg z := by
    rcases (arg_nonneg_iff.mpr hz.le).lt_or_eq with h | h
    · exact h
    · exact absurd (arg_eq_zero_iff.mp h.symm).2 hz.ne'
  calc 2 * Real.pi * n < (exp z).im := by rw [him]; linarith
    _ ≤ ‖exp z‖ := (le_abs_self _).trans (abs_im_le_norm _)

/-- **All solutions of `exp z − log z ∈ 2πiℤ`, with `π`, are algebraically independent**, under Schanuel's
conjecture: they are periodic points of `exp`. -/
theorem solutions_pi_algebraicIndependent (hS : SchanuelConjecture) :
    AlgebraicIndependent ℚ
      (withPi (fun z : {z : ℂ // z ≠ 0 ∧ ∃ n : ℤ, exp z - log z = n * (2 * Real.pi * I)} => (z : ℂ))) := by
  let f : {z : ℂ // z ≠ 0 ∧ ∃ n : ℤ, exp z - log z = n * (2 * Real.pi * I)} →
      {z : ℂ // ∃ n, 0 < n ∧ exp^[n] z = z} :=
    fun z => ⟨z, 2, two_pos, exp_exp_eq z.2.1 z.2.2.choose_spec⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (Subtype.mk.inj h)
  have := (periodicPoints_pi_algebraicIndependent hS).comp (Option.map f) (Option.map_injective hf)
  convert this using 1
  funext o
  cases o <;> rfl

end ExpDust.Spectrum
