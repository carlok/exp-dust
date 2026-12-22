module

public import Diaz.ExpDynamicsMod
public import Diaz.LindemannWeierstrass

/-! # The Möbius orbit of one transcendental number

For `w : ℂ` let `moebiusOrbit w` be the set of all `(a w + b)/(c w + d)` with `a b c d : ℚ` and `a d ≠ b c`.

* `Moebius.moebiusOrbit_dense`: if `w` is not real, the orbit is dense in `ℂ`.
* `Moebius.transcendental_of_mem_moebiusOrbit`: if `w` is transcendental, so is every point of the orbit.
* `Moebius.moebiusOrbit_relation`, `Moebius.moebiusOrbit_not_algebraicIndependent`: any two points `x`, `y` of the orbit
  satisfy `c x y + d y = a x + b` with rational `a b c d`, `a d ≠ b c`; they are algebraically dependent over `ℚ`.
* `Moebius.fixedPoint_transcendental`: every fixed point of `exp` is transcendental (Hermite–Lindemann).
* `Moebius.fixedPoint_moebiusOrbit`: the three properties for a fixed point of `exp`.

No conjecture is used. Contrast with `Diaz.Consequences.ModTwoPiI.periodicPoints_pi_algebraicIndependent`. Elementary.
Written by Claude (Anthropic). -/

public section

open Complex Set Diaz Diaz.Consequences Diaz.Consequences.ModTwoPiI

namespace ExpDust.Moebius

/-- The images of `w` under the Möbius maps with rational coefficients. -/
@[expose] def moebiusOrbit (w : ℂ) : Set ℂ :=
  {x | ∃ a b c d : ℚ, a * d - b * c ≠ 0 ∧ (c : ℂ) * w + d ≠ 0 ∧ x = (a * w + b) / (c * w + d)}

/-- The orbit of a non-real number is dense in the plane. -/
theorem moebiusOrbit_dense {w : ℂ} (hw : w.im ≠ 0) : Dense (moebiusOrbit w) := by
  -- already the points `a w + b` with `a ≠ 0` are dense
  have hcont : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * w + p.2 := by fun_prop
  have hsurj : Function.Surjective fun p : ℝ × ℝ => (p.1 : ℂ) * w + p.2 := fun x => by
    refine ⟨(x.im / w.im, x.re - x.im / w.im * w.re), ?_⟩
    apply Complex.ext
    · simp
    · simp [div_mul_cancel₀ _ hw]
  have hQ : Dense (((↑) : ℚ → ℝ) '' {a | a ≠ 0}) := by
    have h1 : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
    refine (h1.sdiff_singleton 0).mono ?_
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    exact ⟨a, by simpa using ha, rfl⟩
  have hd : Dense ((((↑) : ℚ → ℝ) '' {a | a ≠ 0}) ×ˢ range ((↑) : ℚ → ℝ)) :=
    hQ.prod Rat.denseRange_cast
  refine (hsurj.denseRange.dense_image hcont hd).mono ?_
  rintro _ ⟨⟨_, _⟩, ⟨⟨a, ha, rfl⟩, ⟨b, rfl⟩⟩, rfl⟩
  exact ⟨a, b, 0, 1, by simpa using ha, by simp, by simp⟩

private theorem alg_rat (q : ℚ) : IsAlgebraic ℚ (q : ℂ) := isAlgebraic_algebraMap q

/-- Every point of the orbit of a transcendental number is transcendental. -/
theorem transcendental_of_mem_moebiusOrbit {w x : ℂ} (hw : Transcendental ℚ w) (hx : x ∈ moebiusOrbit w) :
    Transcendental ℚ x := by
  obtain ⟨a, b, c, d, hdet, hne, rfl⟩ := hx
  intro h
  set x : ℂ := (a * w + b) / (c * w + d) with hx
  have e : (a - c * x) * w = d * x - b := by
    have : x * (c * w + d) = a * w + b := by rw [hx, div_mul_cancel₀ _ hne]
    linear_combination -this
  by_cases h0 : (a : ℂ) - c * x = 0
  · -- then `c x = a` and `d x = b`, so `a d = b c`
    rw [h0, zero_mul] at e
    have : (a : ℂ) * d - b * c = 0 := by linear_combination (d : ℂ) * h0 - (c : ℂ) * e
    exact hdet (by exact_mod_cast this)
  · apply hw
    have : w = (d * x - b) * (a - c * x)⁻¹ := by rw [← e]; field_simp
    rw [this]
    exact (((alg_rat d).mul h).sub (alg_rat b)).mul (((alg_rat a).sub ((alg_rat c).mul h)).inv)

/-- Any two points of an orbit are related by a Möbius equation with rational coefficients. -/
theorem moebiusOrbit_relation {w x y : ℂ} (hx : x ∈ moebiusOrbit w) (hy : y ∈ moebiusOrbit w) :
    ∃ a b c d : ℚ, a * d - b * c ≠ 0 ∧ (c : ℂ) * x * y + d * y = a * x + b := by
  obtain ⟨a, b, c, d, hdet, hne, rfl⟩ := hx
  obtain ⟨a', b', c', d', hdet', hne', rfl⟩ := hy
  refine ⟨a' * d - b' * c, b' * a - a' * b, c' * d - d' * c, d' * a - c' * b, ?_, ?_⟩
  · have : (a' * d - b' * c) * (d' * a - c' * b) - (b' * a - a' * b) * (c' * d - d' * c) =
        (a * d - b * c) * (a' * d' - b' * c') := by ring
    rw [this]; exact mul_ne_zero hdet hdet'
  · push_cast
    field_simp
    ring

/-- Any two points of an orbit are algebraically dependent over `ℚ`. -/
theorem moebiusOrbit_not_algebraicIndependent {w x y : ℂ} (hx : x ∈ moebiusOrbit w)
    (hy : y ∈ moebiusOrbit w) : ¬ AlgebraicIndependent ℚ ![x, y] := by
  intro hind
  obtain ⟨a, b, c, d, hdet, h⟩ := moebiusOrbit_relation hx hy
  set P : MvPolynomial (Fin 2) ℚ := MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C d * MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0 - MvPolynomial.C b with hP
  have h0 : P = 0 := by
    apply (algebraicIndependent_iff_injective_aeval.mp hind)
    simp only [hP, map_sub, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, eq_ratCast]
    linear_combination h
  have ev : ∀ s t : ℚ, c * s * t + d * t - a * s - b = 0 := fun s t => by
    have := congrArg (MvPolynomial.eval ![s, t]) h0
    simpa [hP] using this
  have hb := ev 0 0
  have ha := ev 1 0
  have hd := ev 0 1
  have hc := ev 1 1
  apply hdet
  have hb0 : b = 0 := by linarith
  have ha0 : a = 0 := by linarith
  rw [ha0, hb0]; ring

/-- Every fixed point of `exp` is transcendental: the Hermite–Lindemann theorem. -/
theorem fixedPoint_transcendental {z : ℂ} (hz : exp z = z) : Transcendental ℚ z := by
  intro h
  have h0 : z ≠ 0 := by rw [← hz]; exact exp_ne_zero z
  have hZ : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr h
  have := _root_.transcendental_exp h0 hZ
  rw [hz] at this
  exact this hZ

/-- A fixed point of `exp` is not real. -/
theorem fixedPoint_im_ne_zero {z : ℂ} (hz : exp z = z) : z.im ≠ 0 := by
  intro h
  have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h)
  have h1 : Real.exp z.re = z.re := by
    have := congrArg Complex.re hz
    rw [exp_re, h, Real.cos_zero, mul_one] at this
    exact this
  linarith [Real.add_one_le_exp z.re]

/-- **The Möbius dust of a fixed point of `exp`**: a dense set of transcendental numbers, any two of which are
algebraically dependent. -/
theorem fixedPoint_moebiusOrbit {z : ℂ} (hz : exp z = z) :
    Dense (moebiusOrbit z) ∧ (∀ x ∈ moebiusOrbit z, Transcendental ℚ x) ∧
      ∀ x ∈ moebiusOrbit z, ∀ y ∈ moebiusOrbit z, ¬ AlgebraicIndependent ℚ ![x, y] :=
  ⟨moebiusOrbit_dense (fixedPoint_im_ne_zero hz),
    fun _ hx => transcendental_of_mem_moebiusOrbit (fixedPoint_transcendental hz) hx,
    fun _ hx _ hy => moebiusOrbit_not_algebraicIndependent hx hy⟩

end ExpDust.Moebius
