import Mathlib

/-!
TriRlrvJet.lean

Elementary Lean certificate extracted from the RL/RV attempt:
the diagonal-subtracted cell score of a single zero of multiplicity m
equals m * (m - 1) * sum_j ||w_j z||^2.

Consequences:
* a single simple zero (m = 1) contributes exactly 0;
* a single double zero (m = 2) contributes 2 * sum_j ||w_j z||^2 >= 0,
  strictly positive as soon as one window weight at z is nonzero.

This is the algebraic mechanism behind the brief of RL01
("a fixed exact double zero can trigger a positive cell score").
-/

namespace TriRlrv

/-- Pointwise algebraic identity for one cell/root term. -/
lemma term_eq (m : ℕ) (w : ℂ) :
    ‖(m : ℂ) * w‖ ^ 2 - (m : ℝ) * ‖w‖ ^ 2 = ((m : ℝ) * ((m : ℝ) - 1)) * ‖w‖ ^ 2 := by
  rw [norm_mul, Complex.norm_natCast, mul_pow]
  ring

/-- Summed form for a single root of multiplicity `m`. -/
lemma singleton_off (K m : ℕ) (w : ℕ → ℂ) :
    (∑ j ∈ Finset.range K, (‖(m : ℂ) * w j‖ ^ 2 - (m : ℝ) * ‖w j‖ ^ 2))
      = ((m : ℝ) * ((m : ℝ) - 1)) * ∑ j ∈ Finset.range K, ‖w j‖ ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => term_eq m (w j))

/-- A single simple zero contributes zero. -/
lemma simple_zero_off (K : ℕ) (w : ℕ → ℂ) :
    (∑ j ∈ Finset.range K, (‖(1 : ℂ) * w j‖ ^ 2 - (1 : ℝ) * ‖w j‖ ^ 2)) = 0 := by
  simp

/-- A single double zero contributes twice the summed squared weights. -/
lemma double_zero_off (K : ℕ) (w : ℕ → ℂ) :
    (∑ j ∈ Finset.range K, (‖(2 : ℂ) * w j‖ ^ 2 - (2 : ℝ) * ‖w j‖ ^ 2))
      = 2 * ∑ j ∈ Finset.range K, ‖w j‖ ^ 2 := by
  have h := singleton_off K 2 w
  norm_num at h
  simpa [Finset.sum_sub_distrib] using h

lemma double_zero_nonneg (K : ℕ) (w : ℕ → ℂ) :
    0 ≤ (∑ j ∈ Finset.range K, (‖(2 : ℂ) * w j‖ ^ 2 - (2 : ℝ) * ‖w j‖ ^ 2)) := by
  have h := double_zero_off K w
  rw [h]
  positivity

/-- Strict positivity as soon as one window weight is nonzero. -/
lemma double_zero_pos (K : ℕ) (w : ℕ → ℂ) (j : ℕ) (hj : j ∈ Finset.range K) (hw : w j ≠ 0) :
    0 < (∑ i ∈ Finset.range K, (‖(2 : ℂ) * w i‖ ^ 2 - (2 : ℝ) * ‖w i‖ ^ 2)) := by
  have h := double_zero_off K w
  rw [h]
  apply mul_pos (by norm_num)
  apply Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, hj, ?_⟩
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)

end TriRlrv
