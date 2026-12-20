import Fluct.GalFactors
import Fluct.Loss

open Real Finset

noncomputable section
namespace Fluct

def tau (n : ℕ) : ℝ := n.divisors.card
def logStar (n : ℕ) := max 1 (log n)

lemma tau_pos {n : ℕ} (hn : 0 < n) : 0 < tau n := by
  unfold tau
  exact_mod_cast card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩⟩

lemma omega_le {s n : ℕ} (hs : s ∈ n.divisors) :
    (2:ℝ)^s.primeFactors.card ≤ tau n := by
  have h := Nat.mem_divisors.mp hs
  apply le_trans _ (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd h.2 h.1)) :
    (s.divisors.card:ℝ) ≤ tau n)
  have he : 2^s.primeFactors.card ≤ s.divisors.card := by
    rw [Nat.card_divisors (Nat.pos_of_mem_divisors hs).ne', ← prod_const]
    apply prod_le_prod'
    intro p hp
    have : s.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    omega
  exact_mod_cast he

lemma tau_ge {n : ℕ} (hn : 0 < n) : 1 ≤ tau n := by
  unfold tau
  have h : 1 ≤ n.divisors.card := card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩⟩
  exact_mod_cast h

lemma logStar_bound {n : ℕ} (hn : 0 < n) :
    logStar n ≤ 32 * (n:ℝ)^(1/32:ℝ) := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  apply max_le
  · linarith [Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 1/32)]
  · linarith [Real.log_le_rpow_div (by positivity : 0 ≤ (n:ℝ)) (by norm_num : (0:ℝ) < 1/32)]

end Fluct
