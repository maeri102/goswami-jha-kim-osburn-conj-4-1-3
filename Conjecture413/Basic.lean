import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Basic Definitions and Exact Values for Conjecture 4.1(3)

This file defines the character `χ_k` (Eq. (3)), the sequences `C_n` (Eq. (6)) and
`B_n` (Eq. (5)), and the trigonometric sum `G_{χ_k}^{(0)}(r)` (Eq. (7)) and `S_n(k)` (Eq. (10))
from "A Proof of Conjecture 4.1(3) of Goswami, Jha, Kim, and Osburn".

It proves the simplification of `C_n` using the oddness of `χ_k` and reflection symmetry
of Bernoulli polynomials, together with the exact values `C_0 = 1`, `B_0 = 1` (Eq. (8))
and `C_1 = k(k+1)`, `B_1 = k` (Eq. (9)).
-/

noncomputable section

open scoped Nat Real BigOperators
open Finset

namespace Conjecture413

/-- Period `M = 4k + 2`. -/
def M (k : ℕ) : ℕ := 4 * k + 2

lemma M_pos (k : ℕ) : 0 < M k := by
  unfold M; omega

lemma M_cast_pos (k : ℕ) : (0 : ℝ) < (M k : ℝ) := by
  exact_mod_cast M_pos k

lemma M_cast_ne_zero (k : ℕ) : (M k : ℝ) ≠ 0 :=
  ne_of_gt (M_cast_pos k)

lemma two_k_add_one_pos (k : ℕ) : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity

/-- The odd periodic function `χ_k : ℤ → {-1, 0, 1}` of period `M = 4k + 2` (Equation (3)). -/
def chi (k : ℕ) (n : ℤ) : ℝ :=
  let r := n % (M k : ℤ)
  if r = (k : ℤ) ∨ r = (k : ℤ) + 1 then 1
  else if r = 3 * (k : ℤ) + 1 ∨ r = 3 * (k : ℤ) + 2 then -1
  else 0

lemma chi_periodic (k : ℕ) (n : ℤ) : chi k (n + M k) = chi k n := by
  simp [chi]

lemma chi_odd {k : ℕ} (hk : 1 ≤ k) (n : ℤ) : chi k (-n) = -chi k n := by
  unfold chi M
  have hM : (0 : ℤ) < 4 * (k : ℤ) + 2 := by omega
  set r := n % (4 * (k : ℤ) + 2)
  have hr0 : 0 ≤ r := Int.emod_nonneg n (ne_of_gt hM)
  have hrM : r < 4 * (k : ℤ) + 2 := Int.emod_lt_of_pos n hM
  have hdiv : (4 * (k : ℤ) + 2) * (n / (4 * (k : ℤ) + 2)) + r = n :=
    Int.mul_ediv_add_emod n (4 * (k : ℤ) + 2)
  have hneg : (-n) % (4 * (k : ℤ) + 2) =
      if r = 0 then 0 else (4 * (k : ℤ) + 2) - r := by
    split_ifs with hr
    · have h1 : -n = (4 * (k : ℤ) + 2) * (-(n / (4 * (k : ℤ) + 2))) := by linarith
      rw [h1, Int.mul_emod_right]
    · have h1 : -n = (4 * (k : ℤ) + 2) * (-(n / (4 * (k : ℤ) + 2)) - 1) +
          ((4 * (k : ℤ) + 2) - r) := by linarith
      rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hcast : ((4 * k + 2 : ℕ) : ℤ) = 4 * (k : ℤ) + 2 := by push_cast; ring
  simp only [hcast]
  change (if (-n) % (4 * (k : ℤ) + 2) = (k : ℤ) ∨ (-n) % (4 * (k : ℤ) + 2) = (k : ℤ) + 1 then (1 : ℝ)
      else if (-n) % (4 * (k : ℤ) + 2) = 3 * (k : ℤ) + 1 ∨ (-n) % (4 * (k : ℤ) + 2) = 3 * (k : ℤ) + 2 then -1
      else 0) =
    -(if r = (k : ℤ) ∨ r = (k : ℤ) + 1 then (1 : ℝ)
      else if r = 3 * (k : ℤ) + 1 ∨ r = 3 * (k : ℤ) + 2 then -1
      else 0)
  rw [hneg]
  by_cases hrz : r = 0
  · simp only [hrz, ↓reduceIte]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  · simp only [hrz, ↓reduceIte]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)

lemma chi_sub {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    chi k ((M k : ℤ) - m) = -chi k m := by
  have : ((M k : ℤ) - m) = (- (m : ℤ)) + M k := by ring
  rw [this, chi_periodic, chi_odd hk]

/-- Evaluating any sum weighted by `χ_k` over `1..M` reduces to the four nonzero residues. -/
lemma sum_Icc_chi {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 (M k), chi k m * f m =
      f k + f (k + 1) - f (3 * k + 1) - f (3 * k + 2) := by
  have hS : ({k, k + 1, 3 * k + 1, 3 * k + 2} : Finset ℕ) ⊆ Icc 1 (M k) := by
    intro m hm
    simp only [mem_insert, mem_singleton] at hm
    simp only [mem_Icc, M]
    omega
  rw [← Finset.sum_subset hS]
  · have h1 : k ∉ ({k + 1, 3 * k + 1, 3 * k + 2} : Finset ℕ) := by simp; omega
    have h2 : k + 1 ∉ ({3 * k + 1, 3 * k + 2} : Finset ℕ) := by simp; omega
    have h3 : 3 * k + 1 ∉ ({3 * k + 2} : Finset ℕ) := by simp
    rw [sum_insert h1, sum_insert h2, sum_insert h3, sum_singleton]
    have hc1 : chi k (k : ℤ) = 1 := by
      unfold chi
      have hmod : (k : ℤ) % (M k : ℤ) = k := by
        unfold M; exact Int.emod_eq_of_lt (by omega) (by omega)
      simp only [hmod, true_or, ↓reduceIte]
    have hc2 : chi k ((k + 1 : ℕ) : ℤ) = 1 := by
      unfold chi
      have hmod : ((k + 1 : ℕ) : ℤ) % (M k : ℤ) = (k : ℤ) + 1 := by
        unfold M; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
      simp only [hmod, or_true, ↓reduceIte]
    have hc3 : chi k ((3 * k + 1 : ℕ) : ℤ) = -1 := by
      unfold chi
      have hmod : ((3 * k + 1 : ℕ) : ℤ) % (M k : ℤ) = 3 * (k : ℤ) + 1 := by
        unfold M; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
      simp only [hmod, true_or, ↓reduceIte]
      split_ifs with h
      · exfalso; omega
      · rfl
    have hc4 : chi k ((3 * k + 2 : ℕ) : ℤ) = -1 := by
      unfold chi
      have hmod : ((3 * k + 2 : ℕ) : ℤ) % (M k : ℤ) = 3 * (k : ℤ) + 2 := by
        unfold M; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
      simp only [hmod, or_true, ↓reduceIte]
      split_ifs with h
      · exfalso; omega
      · rfl
    rw [hc1, hc2, hc3, hc4]
    ring
  · intro m hm hnot
    simp only [mem_Icc, M] at hm
    simp only [mem_insert, mem_singleton, not_or] at hnot
    have hchi0 : chi k (m : ℤ) = 0 := by
      unfold chi
      by_cases heq : m = 4 * k + 2
      · have hmod : (m : ℤ) % (M k : ℤ) = 0 := by
          rw [heq]; unfold M; exact Int.emod_self
        simp only [hmod]
        split_ifs <;> first | rfl | (exfalso; omega)
      · have hmod : (m : ℤ) % (M k : ℤ) = (m : ℤ) := by
          unfold M; exact Int.emod_eq_of_lt (by omega) (by omega)
        simp only [hmod]
        split_ifs <;> first | rfl | (exfalso; omega)
    rw [hchi0, zero_mul]

/-- The sequence `C_n` from Equation (6) (via Bernoulli polynomials). -/
def C (k n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * ((M k : ℝ) ^ (2 * n) / (2 * n + 1 : ℝ)) *
    ∑ m ∈ Icc 1 (M k), chi k m * bernoulliFun (2 * n + 1) ((m : ℝ) / (M k : ℝ))

/-- The sequence `B_n` from Equation (5). -/
def B (k n : ℕ) : ℝ :=
  (1 / ((2 * k + 1 : ℝ) ^ n)) *
    ∑ j ∈ range (n + 1), (Nat.choose n j : ℝ) * (k : ℝ) ^ (2 * (n - j)) * C k j

/-- The trigonometric character sum `G_{χ_k}^{(0)}(r)` from Equation (7). -/
def G_chi_0 (k r : ℕ) : ℝ :=
  (2 / Real.sqrt (M k)) *
    ∑ m ∈ Icc 1 (M k), chi k m * Real.sin (2 * π * m * r / M k)

/-- The leading cosine constant `c_k = cos(π / (2(2k+1)))`. -/
def c_k (k : ℕ) : ℝ :=
  Real.cos (π / (2 * (2 * k + 1 : ℝ)))

/-- The infinite series `S_n(k)` from Equation (10). -/
def S_n (k n : ℕ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j * Real.cos ((2 * j + 1 : ℝ) * π / (2 * (2 * k + 1 : ℝ))) /
    ((2 * j + 1 : ℝ) ^ (2 * n + 1))

/-- The remainder `R_n(k) = S_n(k) - c_k`. -/
def R_n (k n : ℕ) : ℝ := S_n k n - c_k k

/-- Simplified formula for `C_n` in terms of `u = k / M` and `v = (k + 1) / M` (page 2). -/
theorem C_eq_two_mul {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    C k n = (-1 : ℝ) ^ (n + 1) * (2 * (M k : ℝ) ^ (2 * n) / (2 * n + 1 : ℝ)) *
      (bernoulliFun (2 * n + 1) ((k : ℝ) / (M k : ℝ)) +
        bernoulliFun (2 * n + 1) (((k : ℝ) + 1) / (M k : ℝ))) := by
  unfold C
  rw [sum_Icc_chi hk]
  have hM : (M k : ℝ) ≠ 0 := M_cast_ne_zero k
  have h3k1 : ((3 * k + 1 : ℕ) : ℝ) / (M k : ℝ) = 1 - (((k : ℝ) + 1) / (M k : ℝ)) := by
    unfold M; push_cast; field_simp; ring
  have h3k2 : ((3 * k + 2 : ℕ) : ℝ) / (M k : ℝ) = 1 - ((k : ℝ) / (M k : ℝ)) := by
    unfold M; push_cast; field_simp; ring
  have hkp1 : ((k + 1 : ℕ) : ℝ) / (M k : ℝ) = ((k : ℝ) + 1) / (M k : ℝ) := by push_cast; rfl
  rw [h3k1, h3k2, hkp1, bernoulliFun_eval_one_sub, bernoulliFun_eval_one_sub]
  have hodd : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
    rw [pow_add, pow_mul]; norm_num
  rw [hodd]
  ring

/-- Explicit formula for the 3rd Bernoulli polynomial: `B_3(x) = x (x - 1/2) (x - 1)`. -/
theorem bernoulliFun_three (x : ℝ) :
    bernoulliFun 3 x = x * (x - 1 / 2) * (x - 1) := by
  have hderiv : ∀ t, HasDerivAt (fun y : ℝ => bernoulliFun 3 y - y * (y - 1 / 2) * (y - 1)) 0 t := by
    intro t
    have h1 := hasDerivAt_bernoulliFun 3 t
    have h2 : HasDerivAt (fun y : ℝ => y * (y - 1 / 2) * (y - 1))
        (3 * (t ^ 2 - t + 6⁻¹)) t := by
      have hp : HasDerivAt (fun y : ℝ => y ^ 3 - (3 / 2 : ℝ) * y ^ 2 + (1 / 2 : ℝ) * y)
          (3 * t ^ 2 - (3 / 2 : ℝ) * (2 * t) + (1 / 2 : ℝ) * 1) t := by
        have ha : HasDerivAt (fun y : ℝ => y ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        have hb : HasDerivAt (fun y : ℝ => (3 / 2 : ℝ) * y ^ 2) ((3 / 2 : ℝ) * (2 * t)) t := by
          simpa using (hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ)
        have hc : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * y) ((1 / 2 : ℝ) * 1) t := by
          simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
        exact (ha.sub hb).add hc
      refine (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by ring)).congr_deriv ?_
      ring
    have hsub := h1.sub h2
    refine hsub.congr_deriv ?_
    simp [bernoulliFun_two]
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hderiv t).differentiableAt) (fun t => (hderiv t).deriv) x 0
  have h0 : bernoulliFun 3 0 = 0 := by
    rw [bernoulliFun_eval_zero, bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1),
      bernoulli'_three]
    simp
  simp only [h0, zero_mul, sub_self] at hconst
  linarith

/-- Equation (8): `C_0 = 1`. -/
theorem C_zero {k : ℕ} (hk : 1 ≤ k) : C k 0 = 1 := by
  rw [C_eq_two_mul hk 0]
  simp only [zero_add, pow_one, mul_zero, pow_zero, Nat.cast_zero, bernoulliFun_one]
  have hM : (M k : ℝ) ≠ 0 := M_cast_ne_zero k
  have huv : (k : ℝ) / (M k : ℝ) + ((k : ℝ) + 1) / (M k : ℝ) = 1 / 2 := by
    unfold M; push_cast; field_simp; ring
  linarith

/-- Equation (8): `B_0 = 1`. -/
theorem B_zero {k : ℕ} (hk : 1 ≤ k) : B k 0 = 1 := by
  unfold B
  simp [C_zero hk]

/-- Equation (9): `C_1 = k(k + 1)`. -/
theorem C_one {k : ℕ} (hk : 1 ≤ k) : C k 1 = (k : ℝ) * ((k : ℝ) + 1) := by
  rw [C_eq_two_mul hk 1]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_one, bernoulliFun_three]
  have hM : (M k : ℝ) ≠ 0 := M_cast_ne_zero k
  have hMdef : (M k : ℝ) = 4 * (k : ℝ) + 2 := by unfold M; push_cast; ring
  field_simp [hM]
  rw [hMdef]
  ring

/-- Equation (9): `B_1 = k`. -/
theorem B_one {k : ℕ} (hk : 1 ≤ k) : B k 1 = (k : ℝ) := by
  unfold B
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
    mul_zero, pow_zero, pow_one, Nat.cast_one, one_mul, mul_one, C_zero hk, C_one hk]
  have hpos : (2 * (k : ℝ) + 1) ≠ 0 := ne_of_gt (two_k_add_one_pos k)
  field_simp [hpos]
  ring

end Conjecture413
