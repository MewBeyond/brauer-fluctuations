import Fluct.Totient
import Fluct.Multiples
import Fluct.SquareKernel
import Fluct.PowerTail
import Mathlib.Algebra.BigOperators.Field

open Finset

noncomputable section
namespace Fluct

structure RankBudget (D : Finset ℕ) (b : ℕ) : Prop where
  pos : Positive D
  bound : ∑ h ∈ D, h.totient ≤ b

variable {D : Finset ℕ} {b h k : ℕ}

lemma RankBudget.size (hd : RankBudget D b) : D.card ≤ b := by
  calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ _ := (sum_le_sum (fun h hh => Nat.totient_pos.mpr (hd.pos h hh))).trans hd.bound

lemma RankBudget.length (hd : RankBudget D b) : ∑ h ∈ D, h ≤ 2*b^2 := by
  have hie (h : ℕ) (hh : h ∈ D) : h ≤ 2 * (b * h.totient) := by
    have hb : h.totient ≤ b := (single_le_sum (f := Nat.totient)
      (fun _ _ => Nat.zero_le _) hh).trans hd.bound
    apply (square_totient (hd.pos h hh)).trans
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
  apply (sum_le_sum hie).trans
  rw [← mul_sum, ← mul_sum, sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd.bound)

lemma RankBudget.mass (hd : RankBudget D b) (n : ℕ) :
    Fluct.mass D ordinary n ≤ 2*(b:ℝ)^2 := by
  apply le_trans _ (show ∑ h ∈ D, (h:ℝ) ≤ 2*(b:ℝ)^2 by
    rw [← Nat.cast_sum]; exact_mod_cast hd.length)
  apply sum_le_sum
  intro h _
  unfold ordinary
  split <;> simp

lemma row_entry (hh : 0 < h) (hk : 0 < k) :
    gcdPair h k ≤ mass h.divisors ordinary k / h := by
  have hs : (Nat.gcd h k:ℝ) ≤ mass h.divisors ordinary k :=
    mass_single (fun _ _ => Nat.cast_nonneg _)
      (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hh.ne'⟩) (Nat.gcd_dvd_right _ _)
  apply le_trans _ (div_le_div_of_nonneg_right hs (by positivity))
  have ht : (Nat.gcd h k:ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd hk (Nat.gcd_dvd_right h k)
  unfold gcdPair
  rw [div_mul_eq_div_div_swap, sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

def triangle (h k : ℕ) := if k ≤ h then gcdPair h k else 0

lemma row_bound (hp : Positive D) (hh : 0 < h) :
    ∑ k ∈ D, triangle h k ≤ 2*(h.totient:ℝ) := by
  have hs : D.filter (· ≤ h) ⊆ Icc 1 h := by
    intro k hk
    obtain ⟨hm,ht⟩ := mem_filter.mp hk
    exact mem_Icc.mpr ⟨hp k hm,ht⟩
  unfold triangle
  rw [← sum_filter]
  apply le_trans (sum_le_sum fun k hk => row_entry hh (hp k (mem_filter.mp hk).1))
  rw [← sum_div]
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => mass_ordinary_nn _ _)) (by positivity))
  apply (div_le_iff₀ (by positivity : (0:ℝ) < h)).mpr
  exact (mean_mass (H := h.divisors) (fun _ hd => Nat.pos_of_mem_divisors hd) h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast tau_totient hh) (by positivity))

lemma pair_triangle (h k : ℕ) : gcdPair h k ≤ triangle h k + triangle k h := by
  have e : gcdPair k h = gcdPair h k := by unfold gcdPair; rw [Nat.gcd_comm, mul_comm]
  have hp : 0 ≤ gcdPair h k := by unfold gcdPair; positivity
  unfold triangle
  rw [e]
  split_ifs <;> linarith

theorem RankBudget.energy (hd : RankBudget D b) :
    ∑ h ∈ D, ∑ k ∈ D, gcdPair h k ≤ 4*(b:ℝ) := by
  have ht : ∑ h ∈ D, ∑ k ∈ D, triangle h k ≤ 2*(b:ℝ) := by
    apply (sum_le_sum fun h hh => row_bound hd.pos (hd.pos h hh)).trans
    rw [← mul_sum]
    rw [← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd.bound) (by norm_num)
  apply (sum_le_sum fun h _ => sum_le_sum fun k _ => pair_triangle h k).trans
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun h k => triangle k h)]
  linarith

theorem RankBudget.square (hd : RankBudget D b) (S : Finset ℕ) :
    ∑ n ∈ S, (divSum D ordinary n)^2 ≤ zetaTwo * (4*b) := by
  apply le_trans (finite_square hd.pos ordinary _)
  apply mul_le_mul_of_nonneg_left _ zetaTwo_nn
  apply le_trans _ hd.energy
  exact le_of_eq (sum_congr rfl fun h hh => sum_congr rfl fun k hk =>
    kernel_ordinary (hd.pos h hh) (hd.pos k hk))

theorem one_tail {m : ℕ} (hm : 0 < m) (S : Finset ℕ) (hS : ∀ n ∈ S, m < n) :
    ∑ n ∈ S, 1 / (n:ℝ)^2 ≤ 1/(m:ℝ) := by
  have h := power_tail (t := 1) (by norm_num) hm S hS
  rw [show (1:ℝ)+1 = (2:ℕ) by norm_num] at h
  simpa only [Real.rpow_natCast, Real.rpow_one, div_one] using h

theorem RankBudget.tail (hd : RankBudget D b) {m : ℕ} (hm : 0 < m)
    (S : Finset ℕ) (hS : ∀ n ∈ S, m < n) :
    ∑ n ∈ S, (divSum D ordinary n)^2 ≤ 4*(b:ℝ)^4 / m := by
  have he (n : ℕ) : (divSum D ordinary n)^2 ≤ 4*(b:ℝ)^4 * (1/(n:ℝ)^2) := by
    rw [divSum, div_pow, ← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (pow_le_pow_left₀ (mass_ordinary_nn _ _) (hd.mass n) 2).trans (le_of_eq (by ring))
  apply (sum_le_sum fun n _ => he n).trans
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (one_tail hm S hS) (by positivity))
  rw [← mul_div_assoc, mul_one]

end Fluct
