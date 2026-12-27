import Mathlib

/-!
TriDm5Double.lean

Combinatorial doubling lemma behind the half-target squaring construction
for DM01 (triangle-log-saving).

For a finite set S of natural numbers and a modulus d, cnt S d j counts the
elements of S congruent to j modulo d.

If two finite sets P, Q have equal counts in every residue class modulo d
for every d in the half-target set
  {1, ..., M} union {odd d : M < d < 2M},
then the doubled sets 2P, 2Q have equal counts modulo every n <= 2M.
-/

namespace TriDm5

/-- Number of elements of S congruent to j modulo d. -/
def cnt (S : Finset ℕ) (d j : ℕ) : ℕ :=
  (S.filter (fun m => m % d = j)).card

/-- Equal residue-count profiles for all moduli up to D. -/
def SameUpTo (D : ℕ) (A B : Finset ℕ) : Prop :=
  ∀ d, 1 ≤ d → d ≤ D → ∀ j, j < d → cnt A d j = cnt B d j

/-- The half-target set of moduli: 1..M and the odd numbers in (M, 2M). -/
def HalfTarget (M d : ℕ) : Prop :=
  (1 ≤ d ∧ d ≤ M) ∨ (M < d ∧ d < 2 * M ∧ d % 2 = 1)

lemma two_mul_injective : Function.Injective (fun x : ℕ => 2 * x) := by
  intro x y h
  change 2 * x = 2 * y at h
  omega

/-- For every a and n, a * (n + 1) is congruent to a modulo n. -/
lemma mul_succ_modEq_self (a n : ℕ) : a * (n + 1) ≡ a [MOD n] := by
  rw [Nat.ModEq]
  have h : a * (n + 1) = a + n * a := by ring
  rw [h]
  exact Nat.add_mul_mod_self_left a n a

/-- Even modulus, even residue: doubling maps the class of j mod e onto the
class of 2j mod 2e. -/
lemma cnt_double_even_even (S : Finset ℕ) (e j : ℕ) :
    cnt (S.image (fun x => 2 * x)) (2 * e) (2 * j) = cnt S e j := by
  unfold cnt
  have hset : (S.image (fun x => 2 * x)).filter (fun y => y % (2 * e) = 2 * j)
      = (S.filter (fun x => x % e = j)).image (fun x => 2 * x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      have h1 : (2 * x) % (2 * e) = 2 * (x % e) := Nat.mul_mod_mul_left 2 x e
      rw [h1] at hy
      omega
    · rintro ⟨x, ⟨hx, hxmod⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      have h1 : (2 * x) % (2 * e) = 2 * (x % e) := Nat.mul_mod_mul_left 2 x e
      rw [h1, hxmod]
  rw [hset, Finset.card_image_of_injective _ two_mul_injective]

/-- Even modulus, odd residue: no doubled element lies in that class. -/
lemma cnt_double_even_odd (S : Finset ℕ) {e j : ℕ} (hodd : j % 2 = 1) :
    cnt (S.image (fun x => 2 * x)) (2 * e) j = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y hy hyj
  simp only [Finset.mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have h1 : (2 * x) % (2 * e) = 2 * (x % e) := Nat.mul_mod_mul_left 2 x e
  rw [h1] at hyj
  omega

/-- Odd modulus: doubling permutes the residue classes, via the inverse
(n + 1) / 2 of 2 modulo n. -/
lemma cnt_double_odd (S : Finset ℕ) {n j : ℕ} (hn : n % 2 = 1) (hj : j < n) :
    cnt (S.image (fun x => 2 * x)) n j = cnt S n ((j * ((n + 1) / 2)) % n) := by
  unfold cnt
  have hm : 2 * ((n + 1) / 2) = n + 1 := by omega
  have hset : (S.image (fun x => 2 * x)).filter (fun y => y % n = j)
      = (S.filter (fun x => x % n = (j * ((n + 1) / 2)) % n)).image (fun x => 2 * x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      have h1 : (2 * x) ≡ j [MOD n] := by
        rw [Nat.ModEq, hy, Nat.mod_eq_of_lt hj]
      have h2 : (2 * x) * ((n + 1) / 2) ≡ j * ((n + 1) / 2) [MOD n] := h1.mul_right _
      have h3 : (2 * x) * ((n + 1) / 2) = x * (n + 1) := by
        calc (2 * x) * ((n + 1) / 2) = x * (2 * ((n + 1) / 2)) := by ring
          _ = x * (n + 1) := by rw [hm]
      rw [h3] at h2
      have h4 : x * (n + 1) ≡ x [MOD n] := mul_succ_modEq_self x n
      exact h4.symm.trans h2
    · rintro ⟨x, ⟨hx, hxmod⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      have h1 : x ≡ j * ((n + 1) / 2) [MOD n] := hxmod
      have h2 : x * 2 ≡ (j * ((n + 1) / 2)) * 2 [MOD n] := h1.mul_right 2
      have hL : x * 2 = 2 * x := by ring
      have hR : (j * ((n + 1) / 2)) * 2 = j * (n + 1) := by
        calc (j * ((n + 1) / 2)) * 2 = j * (2 * ((n + 1) / 2)) := by ring
          _ = j * (n + 1) := by rw [hm]
      rw [hL, hR] at h2
      have h4 : j * (n + 1) ≡ j [MOD n] := mul_succ_modEq_self j n
      have h5 : 2 * x ≡ j [MOD n] := h2.trans h4
      rw [Nat.ModEq, Nat.mod_eq_of_lt hj] at h5
      exact h5
  rw [hset, Finset.card_image_of_injective _ two_mul_injective]

/-- Doubling lemma: half-target matching for P, Q implies full matching
for 2P, 2Q up to 2M. -/
theorem double_same {M : ℕ} {P Q : Finset ℕ}
    (h : ∀ d, HalfTarget M d → ∀ j, j < d → cnt P d j = cnt Q d j) :
    SameUpTo (2 * M) (P.image (fun x => 2 * x)) (Q.image (fun x => 2 * x)) := by
  intro n hn1 hn2 j hj
  have hdm := Nat.div_add_mod n 2
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hodd
  · -- n even
    have hn : n = 2 * (n / 2) := by omega
    have he : 0 < n / 2 := by omega
    have heM : n / 2 ≤ M := by omega
    rw [hn]
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · have hj' : j = 2 * (j / 2) := by omega
      have hjdiv : j / 2 < n / 2 := by omega
      rw [hj', cnt_double_even_even P (n / 2) (j / 2), cnt_double_even_even Q (n / 2) (j / 2)]
      exact h (n / 2) (Or.inl ⟨he, heM⟩) (j / 2) hjdiv
    · rw [cnt_double_even_odd P hj1, cnt_double_even_odd Q hj1]
  · -- n odd
    have hhalf : HalfTarget M n := by
      by_cases hle : n ≤ M
      · exact Or.inl ⟨hn1, hle⟩
      · exact Or.inr ⟨by omega, by omega, hodd⟩
    rw [cnt_double_odd P hodd hj, cnt_double_odd Q hodd hj]
    exact h n hhalf _ (Nat.mod_lt _ (by omega))

end TriDm5
