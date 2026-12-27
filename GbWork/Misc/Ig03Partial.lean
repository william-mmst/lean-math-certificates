import Mathlib

/-!
# IG03: checked partial results

This file does **not** prove the negated IG03 template.  It records:

* the pointwise bound for `Λ_P` from the statement;
* the correct elementary `O(N² (log N)^4)` bound for `S(Λ_P,N)`;
* the conditional fact that a *linear* `O(N (log N)^4)` bound would indeed
  rule out positive-density power-sized excess.

The linear bound itself is not proved here (and the previous attempt to derive
it by dropping the inner triangle sum is invalid).
-/

open scoped BigOperators

namespace Ig03Partial

noncomputable section

/-- The decomposition-counting function `d P n` from the IG03 statement. -/
def dCount (P : ℕ → Bool) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    ((Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
      (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
      ∀ i, (f i).val ≠ 0 → P (i.val + 2))).card

/-- `A_P(x)` from the statement. -/
def Acount (P : ℕ → Bool) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dCount P n : ℝ)

/-- `L P n = Λ_P(n)` from the statement. -/
def LambdaP (P : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 2 n,
    if P p ∧ 0 < ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card
    then Real.log p else 0

/-- The ordered-pair triangle sum `S(f,N)` from the statement. -/
def Ssum (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 N, (f a - 1) * ∑ b ∈ Finset.Icc 1 (N - a), (f b - 1)

/-- `diff P N = Δ_P(N)` from the statement. -/
def diffP (P : ℕ → Bool) (N : ℕ) : ℝ :=
  Ssum (LambdaP P) N - Ssum (fun n => ArithmeticFunction.vonMangoldt n) N

lemma LambdaP_nonneg (P : ℕ → Bool) (n : ℕ) : 0 ≤ LambdaP P n := by
  classical
  unfold LambdaP
  apply Finset.sum_nonneg
  intro p hp
  split_ifs with h
  · have hp2 : 1 ≤ p := le_trans (by norm_num) (Finset.mem_Icc.mp hp).1
    exact Real.log_nonneg (by exact_mod_cast hp2)
  · exact le_rfl

/-- Crude pointwise bound: at most `n` contributing generators, each at most `log n`. -/
lemma LambdaP_le_mul_log (P : ℕ → Bool) (n : ℕ) :
    LambdaP P n ≤ (n : ℝ) * Real.log n := by
  classical
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [LambdaP]
  · have hn2 : 2 ≤ n := hn
    have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hle : LambdaP P n ≤ ∑ _p ∈ Finset.Icc 2 n, Real.log n := by
      unfold LambdaP
      apply Finset.sum_le_sum
      intro p hp
      split_ifs with h
      · have hp_pos : (0 : ℝ) < p := by
          exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) (Finset.mem_Icc.mp hp).1)
        exact Real.log_le_log hp_pos (by exact_mod_cast (Finset.mem_Icc.mp hp).2)
      · exact hlog_nonneg
    calc LambdaP P n ≤ ∑ _p ∈ Finset.Icc 2 n, Real.log n := hle
      _ = ((Finset.Icc 2 n).card : ℝ) * Real.log n := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((n - 1 : ℕ) : ℝ) * Real.log n := by rw [Nat.card_Icc]; norm_num
      _ ≤ (n : ℝ) * Real.log n := by
            have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            exact mul_le_mul_of_nonneg_right hcast hlog_nonneg

/-- The sharper pointwise estimate `Λ_P(n) ≤ (log n)^2 / log 2` for `n ≥ 2`.

For each `k` there is at most one base `p ≥ 2` with `p^k = n`, and every
contributing `k` satisfies `2^k ≤ n`, i.e. `k ≤ Nat.log2 n`. -/
lemma LambdaP_le_log_sq (P : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) :
    LambdaP P n ≤ (Real.log n) ^ 2 / Real.log 2 := by
  classical
  let T : Finset ℕ :=
    (Finset.Icc 2 n).filter
      (fun p => P p ∧ 0 < ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card)
  have hL : LambdaP P n = ∑ p ∈ T, Real.log p := by
    unfold LambdaP
    rw [← Finset.sum_filter]
  have hk_exists : ∀ p : {p // p ∈ T},
      ∃ k, k ∈ Finset.Icc 1 n ∧ p.val ^ k = n := by
    intro p
    have hc : 0 < ((Finset.Icc 1 n).filter (fun k : ℕ => p.val ^ k = n)).card :=
      (Finset.mem_filter.mp p.2).2.2
    rcases Finset.card_pos.mp hc with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mp hk⟩
  let kOf : {p // p ∈ T} → ℕ := fun p => Classical.choose (hk_exists p)
  have hk_spec : ∀ p : {p // p ∈ T},
      kOf p ∈ Finset.Icc 1 n ∧ p.val ^ (kOf p) = n :=
    fun p => Classical.choose_spec (hk_exists p)
  have hk_le_log2 : ∀ p : {p // p ∈ T}, kOf p ∈ Finset.Icc 1 (Nat.log2 n) := by
    intro p
    have hspec := hk_spec p
    have hk1 : 1 ≤ kOf p := (Finset.mem_Icc.mp hspec.1).1
    have hkpow : p.val ^ (kOf p) = n := hspec.2
    have hp2 : 2 ≤ p.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp p.2).1).1
    have h2k : 2 ^ (kOf p) ≤ n := by
      calc 2 ^ (kOf p) ≤ p.val ^ (kOf p) := Nat.pow_le_pow_left hp2 _
        _ = n := hkpow
    have hnne : n ≠ 0 := by omega
    exact Finset.mem_Icc.mpr ⟨hk1, (Nat.le_log2 hnne).mpr h2k⟩
  have hinj : Function.Injective kOf := by
    intro p q hpq
    have hsp := hk_spec p
    have hsq := hk_spec q
    have hkpos : kOf p ≠ 0 := by
      have hk1 : 1 ≤ kOf p := (Finset.mem_Icc.mp hsp.1).1
      omega
    have hpow : p.val ^ (kOf p) = q.val ^ (kOf p) := by
      rw [hsp.2, hpq, hsq.2]
    exact Subtype.ext (Nat.pow_left_injective hkpos hpow)
  have hcard : T.card ≤ Nat.log2 n := by
    calc T.card = T.attach.card := (Finset.card_attach).symm
      _ ≤ (Finset.Icc 1 (Nat.log2 n)).card := by
            apply Finset.card_le_card_of_injOn kOf
            · intro p _hp
              exact hk_le_log2 p
            · intro p _hp q _hq hpq
              exact hinj hpq
      _ = Nat.log2 n := by rw [Nat.card_Icc]; omega
  have hTbound : ∑ p ∈ T, Real.log p ≤ (T.card : ℝ) * Real.log n := by
    calc ∑ p ∈ T, Real.log p ≤ ∑ _p ∈ T, Real.log n := by
          apply Finset.sum_le_sum
          intro p hp
          have hp_le : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
          have hp_pos : (0 : ℝ) < p := by
            have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hp2)
          exact Real.log_le_log hp_pos (by exact_mod_cast hp_le)
      _ = (T.card : ℝ) * Real.log n := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hklog : (Nat.log2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have hpow_nat : 2 ^ (Nat.log2 n) ≤ n := Nat.log2_self_le (by omega)
    have hpow_real : ((2 : ℝ) ^ (Nat.log2 n)) ≤ (n : ℝ) := by exact_mod_cast hpow_nat
    calc (Nat.log2 n : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ (Nat.log2 n)) := by rw [Real.log_pow]
      _ ≤ Real.log n := Real.log_le_log (by positivity) hpow_real
  have hk_le : (Nat.log2 n : ℝ) ≤ Real.log n / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (by linarith)
  have hk_mul_le : (Nat.log2 n : ℝ) * Real.log n ≤
      (Real.log n / Real.log 2) * Real.log n :=
    mul_le_mul_of_nonneg_right hk_le (le_of_lt hlog_pos)
  have hrewrite : (Real.log n / Real.log 2) * Real.log n =
      (Real.log n) ^ 2 / Real.log 2 := by
    field_simp [hlog2_pos.ne']
  rw [hL]
  calc ∑ p ∈ T, Real.log p ≤ (T.card : ℝ) * Real.log n := hTbound
    _ ≤ (Nat.log2 n : ℝ) * Real.log n := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hlog_pos)
    _ ≤ (Real.log n / Real.log 2) * Real.log n := hk_mul_le
    _ = (Real.log n) ^ 2 / Real.log 2 := hrewrite

lemma abs_LambdaP_sub_one_le (P : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) :
    |LambdaP P n - 1| ≤ 1 + (Real.log n) ^ 2 / Real.log 2 := by
  have hL0 : 0 ≤ LambdaP P n := LambdaP_nonneg P n
  have hLbound : LambdaP P n ≤ (Real.log n) ^ 2 / Real.log 2 := LambdaP_le_log_sq P hn
  calc |LambdaP P n - 1| ≤ |LambdaP P n| + |(-1 : ℝ)| := by
        simpa [sub_eq_add_neg] using abs_add_le (LambdaP P n) (-1)
    _ = LambdaP P n + 1 := by rw [abs_of_nonneg hL0, abs_neg, abs_one]
    _ ≤ 1 + (Real.log n) ^ 2 / Real.log 2 := by linarith

/-- Elementary absolute bound for the triangle sum: if `|f n - 1| ≤ B` on
`1 ≤ n ≤ N`, then `|S(f,N)| ≤ B² N²`.  There are `N(N-1)/2` pairs in the
triangle, so a pointwise bound alone cannot give a linear-in-`N` estimate. -/
lemma Ssum_abs_le_of_pointwise (f : ℕ → ℝ) (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n ∈ Finset.Icc 1 N, |f n - 1| ≤ B) :
    |Ssum f N| ≤ B ^ 2 * (N : ℝ) ^ 2 := by
  classical
  unfold Ssum
  have hinner : ∀ a ∈ Finset.Icc 1 N,
      |∑ b ∈ Finset.Icc 1 (N - a), (f b - 1)| ≤ B * (N : ℝ) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haN : a ≤ N := (Finset.mem_Icc.mp ha).2
    calc |∑ b ∈ Finset.Icc 1 (N - a), (f b - 1)|
        ≤ ∑ b ∈ Finset.Icc 1 (N - a), |f b - 1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ Finset.Icc 1 (N - a), B := by
            apply Finset.sum_le_sum
            intro b hb
            apply hf b
            rw [Finset.mem_Icc] at hb ⊢
            constructor <;> omega
      _ = ((Finset.Icc 1 (N - a)).card : ℝ) * B := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * B := by
            have hcardle : (Finset.Icc 1 (N - a)).card ≤ N := by
              rw [Nat.card_Icc]
              omega
            have hcast : ((Finset.Icc 1 (N - a)).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardle
            exact mul_le_mul_of_nonneg_right hcast hB
      _ = B * (N : ℝ) := by ring
  calc |∑ a ∈ Finset.Icc 1 N, (f a - 1) * ∑ b ∈ Finset.Icc 1 (N - a), (f b - 1)|
      ≤ ∑ a ∈ Finset.Icc 1 N,
          |(f a - 1) * ∑ b ∈ Finset.Icc 1 (N - a), (f b - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ Finset.Icc 1 N, B * (B * (N : ℝ)) := by
          apply Finset.sum_le_sum
          intro a ha
          rw [abs_mul]
          exact mul_le_mul (hf a ha) (hinner a ha) (abs_nonneg _) hB
    _ = ((Finset.Icc 1 N).card : ℝ) * (B * (B * (N : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = B ^ 2 * (N : ℝ) ^ 2 := by
          rw [Nat.card_Icc]
          norm_num
          ring

/-- Pointwise bound on `1 ≤ n ≤ N` with the endpoint `N ≥ 2`. -/
lemma LambdaP_pointwise_bound (P : ℕ → Bool) {N : ℕ} (_hN : 2 ≤ N) :
    ∀ n ∈ Finset.Icc 1 N,
      |LambdaP P n - 1| ≤ 1 + (Real.log N) ^ 2 / Real.log 2 := by
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · simp only [LambdaP, Finset.Icc_eq_empty (by norm_num : ¬ 2 ≤ 1), Finset.sum_empty]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnonneg : 0 ≤ (Real.log (N : ℕ)) ^ 2 / Real.log 2 := by positivity
    norm_num
    linarith
  · have hn2' : 2 ≤ n := hn2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog_le : Real.log n ≤ Real.log N := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hnN
    have hsq_le : (Real.log n) ^ 2 ≤ (Real.log N) ^ 2 := by nlinarith
    have hdiv_le : (Real.log n) ^ 2 / Real.log 2 ≤ (Real.log N) ^ 2 / Real.log 2 :=
      div_le_div_of_nonneg_right hsq_le (le_of_lt hlog2_pos)
    have hbase := abs_LambdaP_sub_one_le P hn2'
    linarith

/-- The bound actually obtained from the pointwise estimate is quadratic in `N`
(with a fourth power of `log N`), not linear in `N`. -/
theorem S_LambdaP_abs_le (P : ℕ → Bool) {N : ℕ} (hN : 2 ≤ N) :
    |Ssum (LambdaP P) N| ≤
      (1 + (Real.log N) ^ 2 / Real.log 2) ^ 2 * (N : ℝ) ^ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ 1 + (Real.log N) ^ 2 / Real.log 2 := by positivity
  exact Ssum_abs_le_of_pointwise (LambdaP P) N hB (LambdaP_pointwise_bound P hN)

/-- If one *assumed* the missing linear bound `|g N| ≤ C N (log N)^4` for all
`N ≥ 1`, then positive-density power-sized excess is impossible.  This isolates
exactly the analytic step that the earlier refutation failed to prove. -/
theorem no_dense_power_excess_of_linear_bound
    (g : ℕ → ℝ) {C δ η : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η)
    (hbound : ∀ N : ℕ, 1 ≤ N → |g N| ≤ C * (N : ℝ) * (Real.log N) ^ 4) :
    ¬ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      η * (M : ℝ) ≤ (((Finset.Icc 2 M).filter fun r =>
        ((2 : ℝ) ^ r) ^ ((1 : ℝ) + δ) ≤ g (2 ^ r)).card : ℝ) := by
  classical
  intro hex
  obtain ⟨M₀, hM⟩ := hex
  let A : ℝ := (2 : ℝ) ^ δ
  have hA : 1 < A := by
    rw [Real.one_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 2)]
    exact Or.inl ⟨by norm_num, hδ⟩
  have hlim : Filter.Tendsto (fun r : ℕ => (r : ℝ) ^ 4 / A ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 4 hA
  let D : ℝ := C * (Real.log 2) ^ 4
  have hD : 0 ≤ D := by
    have hlog2_nonneg : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
    dsimp [D]
    positivity
  have hε : 0 < 1 / (D + 1) := by positivity
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim (1 / (D + 1)) hε
  have hfail : ∀ r : ℕ, R ≤ r → ¬ ((2 : ℝ) ^ r) ^ ((1 : ℝ) + δ) ≤ g (2 ^ r) := by
    intro r hr hle
    have hdist := hR r hr
    rw [Real.dist_eq, sub_zero] at hdist
    have hApos : 0 < A ^ r := pow_pos (lt_trans zero_lt_one hA) r
    have hD1pos : 0 < D + 1 := by positivity
    have hratio_nonneg : 0 ≤ (r : ℝ) ^ 4 / A ^ r := by positivity
    have hratio_lt : (r : ℝ) ^ 4 / A ^ r < 1 / (D + 1) := by
      rwa [abs_of_nonneg hratio_nonneg] at hdist
    have hmul := (div_lt_div_iff₀ hApos hD1pos).mp hratio_lt
    have hr4_mul : (D + 1) * (r : ℝ) ^ 4 < A ^ r := by nlinarith
    have hDr4_lt : D * (r : ℝ) ^ 4 < A ^ r := by
      calc D * (r : ℝ) ^ 4 ≤ (D + 1) * (r : ℝ) ^ 4 := by
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < A ^ r := hr4_mul
    have hlog2_pow : Real.log ((2 : ℝ) ^ r) = (r : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have hNnat : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hb := hbound (2 ^ r) hNnat
    have hNcast : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by norm_num
    rw [hNcast] at hb
    have hmain : C * ((2 : ℝ) ^ r) * (Real.log ((2 : ℝ) ^ r)) ^ 4 <
        ((2 : ℝ) ^ r) ^ ((1 : ℝ) + δ) := by
      have hAeq : A ^ r = ((2 : ℝ) ^ r) ^ δ := by
        calc A ^ r = ((2 : ℝ) ^ δ) ^ (r : ℝ) := (Real.rpow_natCast ((2 : ℝ) ^ δ) r).symm
          _ = (2 : ℝ) ^ (δ * (r : ℝ)) := (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) δ (r : ℝ)).symm
          _ = (2 : ℝ) ^ ((r : ℝ) * δ) := by ring_nf
          _ = ((2 : ℝ) ^ (r : ℝ)) ^ δ := Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (r : ℝ) δ
          _ = ((2 : ℝ) ^ r) ^ δ := by rw [Real.rpow_natCast]
      have hlogterm : C * (Real.log ((2 : ℝ) ^ r)) ^ 4 = D * (r : ℝ) ^ 4 := by
        rw [hlog2_pow]
        dsimp [D]
        ring
      calc C * ((2 : ℝ) ^ r) * (Real.log ((2 : ℝ) ^ r)) ^ 4
          = (2 : ℝ) ^ r * (D * (r : ℝ) ^ 4) := by
              rw [← hlogterm]
              ring
        _ < (2 : ℝ) ^ r * A ^ r := by
              apply mul_lt_mul_of_pos_left hDr4_lt (by positivity)
        _ = ((2 : ℝ) ^ r) ^ ((1 : ℝ) + δ) := by
              rw [Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ r), Real.rpow_one, ← hAeq]
    have hgle : g (2 ^ r) < ((2 : ℝ) ^ r) ^ ((1 : ℝ) + δ) :=
      lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt hb hmain)
    exact not_le_of_gt hgle hle
  obtain ⟨M, hMbig⟩ := exists_nat_gt
    (max (max (M₀ : ℝ) (R : ℝ)) ((R : ℝ) / η))
  have hMge0 : M₀ ≤ M := by
    have h1 : (M₀ : ℝ) ≤ (M : ℝ) := by
      exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_lt hMbig)
    exact_mod_cast h1
  have hMgeR : R ≤ M := by
    have h1 : (R : ℝ) ≤ (M : ℝ) := by
      exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_of_lt hMbig)
    exact_mod_cast h1
  have hRlt : (R : ℝ) < η * (M : ℝ) := by
    have h1 : (R : ℝ) / η < (M : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hMbig
    have h2 := (div_lt_iff₀ hη).mp h1
    nlinarith
  have hcardM := hM M hMge0
  have hsub : ((Finset.Icc 2 M).filter fun r =>
      ((2 : ℝ) ^ r) ^ ((1 : ℝ) + δ) ≤ g (2 ^ r)) ⊆ Finset.range R := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_range]
    by_contra hnot
    exact hfail r (le_of_not_gt hnot) hr.2
  have hcardle : (((Finset.Icc 2 M).filter fun r =>
      ((2 : ℝ) ^ r) ^ ((1 : ℝ) + δ) ≤ g (2 ^ r)).card : ℝ) ≤ (R : ℝ) := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_range] at h
    exact_mod_cast h
  linarith

/-- The same conditional statement specialized to `Δ_P`. -/
theorem no_dense_power_excess_of_linear_bound_diffP (P : ℕ → Bool)
    {C δ η : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η)
    (hbound : ∀ N : ℕ, 1 ≤ N →
      |diffP P N| ≤ C * (N : ℝ) * (Real.log N) ^ 4) :
    ¬ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      η * (M : ℝ) ≤ (((Finset.Icc 2 M).filter fun r =>
        ((2 : ℝ) ^ r) ^ ((1 : ℝ) + δ) ≤ diffP P (2 ^ r)).card : ℝ) :=
  no_dense_power_excess_of_linear_bound (diffP P) hC hδ hη hbound

/-- Logic check: a proof of the negated template `¬ (RH → X)` would in
particular prove `RiemannHypothesis`. -/
theorem neg_implication_implies_RH (X : Prop)
    (h : ¬ (RiemannHypothesis → X)) : RiemannHypothesis := by
  by_contra hn
  exact h (fun hr => (hn hr).elim)

end

end Ig03Partial

#print axioms Ig03Partial.LambdaP_le_log_sq
#print axioms Ig03Partial.S_LambdaP_abs_le
#print axioms Ig03Partial.no_dense_power_excess_of_linear_bound
#print axioms Ig03Partial.neg_implication_implies_RH

