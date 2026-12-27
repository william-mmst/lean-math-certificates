import Mathlib

/-!
# TriRlrvStab: a uniform zero-free band for the 2-adic local factor

For a sequence `c : ℕ → ℂ` and real angles `d : ℕ → ℝ`, define

  `J c d a = ∑' j, c j * exp (I * (d j + j * a))`.

This is the 2-adic local factor of the RL02 route.  We prove:

* `summable_J`: absolute convergence in every horizontal strip where
  `∑ ‖c j‖ exp (j δ) < ∞`;
* `norm_band_diff_le`: moving `a` vertically by `y` changes `J` by at most
  `2 |y| M₁`, with `M₁ = ∑' j, j * ‖c j‖ * exp (2 j δ₀)` (for `|y| ≤ δ₀`);
* `band_lower_bound`: if `‖J c d a‖ ≥ η` on the real axis, then
  `‖J c d (a + I y)‖ ≥ η / 2` whenever `|y| ≤ min δ₀ (η / (4 M₁))`.

The constants are not optimised.  This is the first lemma of the RL02
stability route ('uniform zero-free band'); the analytic-multiplier stability
lemma itself is not formalised here.
-/

namespace TriRlrvStab

open Complex Real
open scoped BigOperators

noncomputable section

/-- The 2-adic local factor as a function of the complex phase `a`. -/
def J (c : ℕ → ℂ) (d : ℕ → ℝ) (a : ℂ) : ℂ :=
  ∑' j : ℕ, c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * a))

/-- The exponential majorant `M₁ = ∑' j, j * ‖c j‖ * exp (2 j δ₀)`. -/
def M1 (c : ℕ → ℂ) (δ₀ : ℝ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) * ‖c j‖ * Real.exp (2 * (j : ℝ) * δ₀)

lemma norm_term (c : ℕ → ℂ) (d : ℕ → ℝ) (a : ℂ) (j : ℕ) :
    ‖c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * a))‖
      = ‖c j‖ * Real.exp (-(j : ℝ) * a.im) := by
  rw [norm_mul, Complex.norm_exp]
  congr 1
  have h : (Complex.I * ((d j : ℂ) + (j : ℂ) * a)).re = -(j : ℝ) * a.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [h]

lemma summable_J (c : ℕ → ℂ) (d : ℕ → ℝ) {a : ℂ} {δ : ℝ} (hδ : |a.im| ≤ δ)
    (h : Summable (fun j : ℕ => ‖c j‖ * Real.exp ((j : ℝ) * δ))) :
    Summable (fun j : ℕ => c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * a))) := by
  apply Summable.of_norm_bounded h
  intro j
  rw [norm_term]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1 : -(j : ℝ) * a.im ≤ |-(j : ℝ) * a.im| := le_abs_self _
  have h2 : |-(j : ℝ) * a.im| = (j : ℝ) * |a.im| := by
    rw [abs_mul, abs_neg, abs_of_nonneg hj]
  have h3 : (j : ℝ) * |a.im| ≤ (j : ℝ) * δ := mul_le_mul_of_nonneg_left hδ hj
  linarith

/-- The majorant without the factor `j` is summable. -/
lemma summable_exp_majorant (c : ℕ → ℂ) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hM : Summable (fun j : ℕ => (j : ℝ) * ‖c j‖ * Real.exp (2 * (j : ℝ) * δ₀))) :
    Summable (fun j : ℕ => ‖c j‖ * Real.exp ((j : ℝ) * δ₀)) := by
  have htail : Summable (fun j : ℕ => ‖c (j + 1)‖ * Real.exp (((j + 1 : ℕ) : ℝ) * δ₀)) := by
    apply Summable.of_nonneg_of_le
      (fun j => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) _ ((summable_nat_add_iff 1).mpr hM)
    intro j
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj0' : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg (j + 1)
    have hexp : Real.exp (((j + 1 : ℕ) : ℝ) * δ₀) ≤
        Real.exp (2 * ((j + 1 : ℕ) : ℝ) * δ₀) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hstep1 : ‖c (j + 1)‖ * Real.exp (((j + 1 : ℕ) : ℝ) * δ₀) ≤
        ((j + 1 : ℕ) : ℝ) * (‖c (j + 1)‖ * Real.exp (((j + 1 : ℕ) : ℝ) * δ₀)) := by
      have h := mul_le_mul_of_nonneg_right hj1
        (mul_nonneg (norm_nonneg (c (j + 1)))
          (Real.exp_pos (((j + 1 : ℕ) : ℝ) * δ₀)).le)
      linarith
    have hstep2 : ((j + 1 : ℕ) : ℝ) * (‖c (j + 1)‖ * Real.exp (((j + 1 : ℕ) : ℝ) * δ₀)) ≤
        ((j + 1 : ℕ) : ℝ) * (‖c (j + 1)‖ * Real.exp (2 * ((j + 1 : ℕ) : ℝ) * δ₀)) := by
      apply mul_le_mul_of_nonneg_left _ hj0'
      exact mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    calc ‖c (j + 1)‖ * Real.exp (((j + 1 : ℕ) : ℝ) * δ₀)
        ≤ ((j + 1 : ℕ) : ℝ) * (‖c (j + 1)‖ * Real.exp (((j + 1 : ℕ) : ℝ) * δ₀)) := hstep1
      _ ≤ ((j + 1 : ℕ) : ℝ) * (‖c (j + 1)‖ * Real.exp (2 * ((j + 1 : ℕ) : ℝ) * δ₀)) := hstep2
      _ = ((j + 1 : ℕ) : ℝ) * ‖c (j + 1)‖ * Real.exp (2 * ((j + 1 : ℕ) : ℝ) * δ₀) := by ring
  exact (summable_nat_add_iff 1).mp htail

/-- Scalar inequality: `|exp t - 1| ≤ 2 |t| exp (2 |t|)` for all real `t`. -/
lemma abs_exp_sub_one_le_two (t : ℝ) :
    |Real.exp t - 1| ≤ 2 * |t| * Real.exp (2 * |t|) := by
  by_cases ht : |t| ≤ 1
  · have h := Real.abs_exp_sub_one_le ht
    have h1 : (1 : ℝ) ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
    have h2 : (0 : ℝ) ≤ 2 * |t| := by positivity
    calc |Real.exp t - 1| ≤ 2 * |t| := h
      _ = 2 * |t| * 1 := by ring
      _ ≤ 2 * |t| * Real.exp (2 * |t|) := mul_le_mul_of_nonneg_left h1 h2
  · push Not at ht
    have h1 : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
    have h2 : (1 : ℝ) ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
    have h3 : Real.exp |t| ≤ |t| * Real.exp (2 * |t|) := by
      have ht1 : (1 : ℝ) ≤ |t| := ht.le
      have hexp : Real.exp |t| ≤ Real.exp (2 * |t|) := Real.exp_le_exp.mpr (by nlinarith [abs_nonneg t])
      have hmul : (1 : ℝ) * Real.exp |t| ≤ |t| * Real.exp (2 * |t|) := by
        apply mul_le_mul ht1 hexp (Real.exp_pos _).le (by norm_num)
      linarith
    have h4 : |Real.exp t - 1| ≤ Real.exp |t| + 1 := by
      rw [abs_le]
      constructor
      · linarith [Real.exp_pos t, h1]
      · linarith [Real.exp_pos t, h1]
    have h5 : Real.exp |t| + 1 ≤ 2 * Real.exp |t| := by linarith
    have h6 : 2 * Real.exp |t| ≤ 2 * (|t| * Real.exp (2 * |t|)) := by linarith
    have h7 : 2 * (|t| * Real.exp (2 * |t|)) = 2 * |t| * Real.exp (2 * |t|) := by ring
    linarith

/-- Vertical displacement bound for `J`. -/
lemma norm_band_diff_le (c : ℕ → ℂ) (d : ℕ → ℝ) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hM : Summable (fun j : ℕ => (j : ℝ) * ‖c j‖ * Real.exp (2 * (j : ℝ) * δ₀)))
    (a y : ℝ) (hy : |y| ≤ δ₀) :
    ‖J c d ((a : ℂ) + (y : ℂ) * Complex.I) - J c d (a : ℂ)‖ ≤ 2 * |y| * M1 c δ₀ := by
  have hbase : Summable (fun j : ℕ => ‖c j‖ * Real.exp ((j : ℝ) * δ₀)) :=
    summable_exp_majorant c hδ₀ hM
  have hfa : |(a : ℂ).im| ≤ δ₀ := by
    have : (a : ℂ).im = 0 := by simp
    rw [this]
    exact hδ₀
  have hfb : |((a : ℂ) + (y : ℂ) * Complex.I).im| ≤ δ₀ := by
    have : ((a : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [this]
    exact hy
  have hf : Summable (fun j : ℕ => c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * (a : ℂ)))) :=
    summable_J c d hfa hbase
  have hg : Summable (fun j : ℕ => c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * ((a : ℂ) + (y : ℂ) * Complex.I)))) :=
    summable_J c d hfb hbase
  have hsub : J c d ((a : ℂ) + (y : ℂ) * Complex.I) - J c d (a : ℂ)
      = ∑' j : ℕ, (c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * ((a : ℂ) + (y : ℂ) * Complex.I)))
          - c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * (a : ℂ)))) := by
    rw [J, J, ← hg.tsum_sub hf]
  rw [hsub]
  have hterm : ∀ j : ℕ,
      ‖c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * ((a : ℂ) + (y : ℂ) * Complex.I)))
          - c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * (a : ℂ)))‖
        ≤ 2 * |y| * ((j : ℝ) * ‖c j‖ * Real.exp (2 * (j : ℝ) * δ₀)) := by
    intro j
    have hfac : c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * ((a : ℂ) + (y : ℂ) * Complex.I)))
          - c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * (a : ℂ)))
        = c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * (a : ℂ))) *
            (Complex.exp (-(j : ℂ) * (y : ℂ)) - 1) := by
      have harg : Complex.I * ((d j : ℂ) + (j : ℂ) * ((a : ℂ) + (y : ℂ) * Complex.I))
          = Complex.I * ((d j : ℂ) + (j : ℂ) * (a : ℂ)) + (-(j : ℂ) * (y : ℂ)) := by
        ring_nf
        simp [Complex.I_sq]
        ring
      rw [harg, Complex.exp_add]
      ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_exp]
    have hre : (Complex.I * ((d j : ℂ) + (j : ℂ) * (a : ℂ))).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero, mul_one]
    have hexpnorm : ‖Complex.exp (-(j : ℂ) * (y : ℂ)) - 1‖ = |Real.exp (-(j : ℝ) * y) - 1| := by
      have : -(j : ℂ) * (y : ℂ) = ((-(j : ℝ) * y : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_exp]
      have hcast : ((Real.exp (-(j : ℝ) * y) : ℝ) : ℂ) - 1 = (((Real.exp (-(j : ℝ) * y) - 1 : ℝ)) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [hexpnorm]
    have hscal := abs_exp_sub_one_le_two (-(j : ℝ) * y)
    have habs : |-(j : ℝ) * y| = (j : ℝ) * |y| := by
      rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]
    rw [habs] at hscal
    have hexp_le : Real.exp (2 * ((j : ℝ) * |y|)) ≤ Real.exp (2 * (j : ℝ) * δ₀) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) j)
      nlinarith
    calc ‖c j‖ * |Real.exp (-(j : ℝ) * y) - 1|
        ≤ ‖c j‖ * (2 * ((j : ℝ) * |y|) * Real.exp (2 * ((j : ℝ) * |y|))) := by
          apply mul_le_mul_of_nonneg_left hscal (norm_nonneg _)
      _ ≤ ‖c j‖ * (2 * ((j : ℝ) * |y|) * Real.exp (2 * (j : ℝ) * δ₀)) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have hy0 : (0 : ℝ) ≤ 2 * ((j : ℝ) * |y|) := by positivity
          exact mul_le_mul_of_nonneg_left hexp_le hy0
      _ = 2 * |y| * ((j : ℝ) * ‖c j‖ * Real.exp (2 * (j : ℝ) * δ₀)) := by ring
  have hG : Summable (fun j : ℕ => 2 * |y| * ((j : ℝ) * ‖c j‖ * Real.exp (2 * (j : ℝ) * δ₀))) :=
    hM.mul_left (2 * |y|)
  have hnormsum : Summable (fun j : ℕ => ‖c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * ((a : ℂ) + (y : ℂ) * Complex.I)))
          - c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * (a : ℂ)))‖) := by
    apply Summable.of_nonneg_of_le (fun j => norm_nonneg _) hterm hG
  calc ‖∑' j : ℕ, (c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * ((a : ℂ) + (y : ℂ) * Complex.I)))
          - c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * (a : ℂ))))‖
      ≤ ∑' j : ℕ, ‖c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * ((a : ℂ) + (y : ℂ) * Complex.I)))
          - c j * Complex.exp (Complex.I * ((d j : ℂ) + (j : ℂ) * (a : ℂ)))‖ := norm_tsum_le_tsum_norm hnormsum
    _ ≤ ∑' j : ℕ, 2 * |y| * ((j : ℝ) * ‖c j‖ * Real.exp (2 * (j : ℝ) * δ₀)) := by
        apply Summable.tsum_le_tsum hterm hnormsum hG
    _ = 2 * |y| * M1 c δ₀ := by
        rw [M1, tsum_mul_left]

/-- **Uniform zero-free band.**  If the local factor is bounded below by `η` on
the real axis, it stays `≥ η/2` in the band `|Im a| ≤ min δ₀ (η/(4 M₁))`. -/
theorem band_lower_bound (c : ℕ → ℂ) (d : ℕ → ℝ) {δ₀ η : ℝ} (hδ₀ : 0 ≤ δ₀) (hη : 0 < η)
    (hM : Summable (fun j : ℕ => (j : ℝ) * ‖c j‖ * Real.exp (2 * (j : ℝ) * δ₀)))
    (hreal : ∀ a : ℝ, η ≤ ‖J c d (a : ℂ)‖)
    (a y : ℝ) (hy : |y| ≤ min δ₀ (η / (4 * M1 c δ₀))) :
    η / 2 ≤ ‖J c d ((a : ℂ) + (y : ℂ) * Complex.I)‖ := by
  have hM0 : 0 ≤ M1 c δ₀ := by
    apply tsum_nonneg
    intro j
    positivity
  have hy0 : |y| ≤ δ₀ := le_trans hy (min_le_left _ _)
  have hy1 : |y| ≤ η / (4 * M1 c δ₀) := le_trans hy (min_le_right _ _)
  have hdiff := norm_band_diff_le c d hδ₀ hM a y hy0
  have htri : ‖J c d (a : ℂ)‖ ≤
      ‖J c d ((a : ℂ) + (y : ℂ) * Complex.I)‖ + ‖J c d ((a : ℂ) + (y : ℂ) * Complex.I) - J c d (a : ℂ)‖ := by
    calc ‖J c d (a : ℂ)‖
        = ‖J c d ((a : ℂ) + (y : ℂ) * Complex.I) - (J c d ((a : ℂ) + (y : ℂ) * Complex.I) - J c d (a : ℂ))‖ := by
          congr 1
          ring
      _ ≤ ‖J c d ((a : ℂ) + (y : ℂ) * Complex.I)‖ + ‖J c d ((a : ℂ) + (y : ℂ) * Complex.I) - J c d (a : ℂ)‖ :=
          norm_sub_le _ _
  have hgap : 2 * |y| * M1 c δ₀ ≤ η / 2 := by
    rcases eq_or_lt_of_le hM0 with hzero | hpos
    · rw [← hzero]
      linarith [hη]
    · have hmul := mul_le_mul_of_nonneg_right hy1 (by positivity : (0 : ℝ) ≤ 4 * M1 c δ₀)
      have hone : η / (4 * M1 c δ₀) * (4 * M1 c δ₀) = η := by
        field_simp
      rw [hone] at hmul
      nlinarith
  have hreal_a := hreal a
  linarith

end

end TriRlrvStab
