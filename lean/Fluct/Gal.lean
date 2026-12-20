import Fluct.PrimeCosts
import Fluct.GalFactors

open Real Finset

noncomputable section
namespace Fluct

def ell (C : ℝ) := 1 + log (log (3*C))

lemma log_scale {C : ℝ} (hC : 2 ≤ C) : 1 < log (3*C) := by
  have hh := Real.log_lt_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 < 3*C by linarith)
  rw [log_pow] at hh
  norm_num at hh
  linarith [log_two_lower]

lemma ell_ge {C : ℝ} (hC : 2 ≤ C) : 1 ≤ ell C :=
  le_add_of_nonneg_right (log_nonneg (log_scale hC).le)

lemma sqrt_ell_ge {C : ℝ} (hC : 2 ≤ C) : 1 ≤ √(ell C) := by
  exact Real.one_le_sqrt.mpr (ell_ge hC)

lemma ceil_log_bounds {C : ℝ} (hC : 2 ≤ C) :
    2 ≤ ⌈log (3*C)⌉₊ ∧ 1+log (⌈log (3*C)⌉₊:ℝ) ≤ 2 * ell C := by
  have ha := log_scale hC
  have hp : 0 < log (3*C) := by linarith
  have hb := Nat.le_ceil (log (3*C))
  have h1 : (1:ℝ) < ⌈log (3*C)⌉₊ := ha.trans_le hb
  have h2 : (1:ℕ) < ⌈log (3*C)⌉₊ := by exact_mod_cast h1
  have hh := Nat.ceil_lt_add_one hp.le
  have he := log_le_log (by linarith : (0:ℝ) < ⌈log (3*C)⌉₊)
    (show (⌈log (3*C)⌉₊:ℝ) ≤ 2 * log (3*C) by linarith)
  rw [Real.log_mul (by norm_num) hp.ne'] at he
  unfold ell
  exact ⟨h2,by linarith [log_two_upper, log_nonneg ha.le]⟩

namespace Gal

def cost (u : Bool) := exp 1 * (growth u (exp 4 * 2) * exp 18)

lemma cost_pos (u : Bool) : 0 < cost u := by cases u <;> simp [cost,growth] <;> positivity

lemma size_power {N L : ℕ} (hL : 0 < L) (hN : 0 < N) (he : log N ≤ L) :
    (N:ℝ)^gamma (1/L) * (N:ℝ)^gamma (1/L) ≤ N * exp 1 := by
  have hp : 0 < (N:ℝ) := by positivity
  rw [← Real.rpow_add hp, show gamma (1/L) + gamma (1/L) = 1 + 1/(L:ℝ) by unfold gamma; ring,
    Real.rpow_add hp, Real.rpow_one]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [rpow_def_of_pos hp, exp_le_exp, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
  exact he

lemma total_cost (u : Bool) {L : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hl : 2 ≤ L) :
    ∏ p ∈ P, primeCost u L p ≤ growth u (exp 4 * (1 + log L)) * exp 18 := by
  have h : 0 ≤ growth u (exp 4 * (1 + log L)) := by unfold growth; split <;> positivity
  rw [← prod_filter_mul_prod_filter_not P (fun p => p ≤ L)]
  exact mul_le_mul (small_product _ hl (fun p hp => hP p (mem_filter.mp hp).1)
      (fun _ hp => (mem_filter.mp hp).2))
    (large_product _ hl (fun _ hp => lt_of_not_ge (mem_filter.mp hp).2))
    (prod_nonneg (fun p hp => (primeCost_pos u _ (hP p (mem_filter.mp hp).1)).le)) h

theorem gcd_bound (u : Bool) {C : ℝ} (hC : 2 ≤ C) {H : Finset ℕ}
    (hp : Positive H) (hc : (H.card:ℝ) ≤ C) :
    ∑ a ∈ H, ∑ b ∈ H, kernel (weight u) a b ≤ cost u * H.card * growth u (ell C) := by
  rcases H.eq_empty_or_nonempty with rfl | hH
  · simp
  let L := ⌈log (3*C)⌉₊
  obtain ⟨hl,h1⟩ := ceil_log_bounds hC
  have hl0 : 0 < L := lt_of_lt_of_le (by norm_num) hl
  have hn := card_pos.mpr hH
  have he : log H.card ≤ (L:ℝ) :=
    (log_le_log (by positivity) (by linarith : (H.card:ℝ) ≤ 3*C)).trans (Nat.le_ceil _)
  rw [← rect_kernel u hp]
  apply (rectangular u hl0 (good_support H) (separates hp) (separates hp)).trans
  have hb : 0 ≤ exp 4 * (1 + log L) := by
    have h := log_q_pos hl
    change 0 ≤ exp 4 * (1 + log ⌈log (3*C)⌉₊)
    positivity
  have hA := growth_mono u hb (mul_le_mul_of_nonneg_left h1 (exp_pos 4).le)
  rw [← mul_assoc, growth_mul u (by positivity : 0 ≤ exp 4 * 2)] at hA
  have hB := (total_cost u (good_support H) hl).trans
    (mul_le_mul_of_nonneg_right hA (exp_pos 18).le)
  apply (mul_le_mul (size_power hl0 hn he) hB
    (prod_nonneg (fun p h => (primeCost_pos u _ (good_support H p h)).le))
      (by positivity)).trans
  unfold cost
  exact le_of_eq (by ring)

end Gal

theorem weighted_gal {C : ℝ} (hC : 2 ≤ C) {H : Finset ℕ} (hp : Positive H)
    (hc : (H.card:ℝ) ≤ C) :
    ∑ h ∈ H, ∑ k ∈ H, kernel primitive h k ≤ Gal.cost true * H.card * √(ell C) :=
  Gal.gcd_bound true hC hp hc

theorem ordinary_gal {C : ℝ} (hC : 2 ≤ C) {H : Finset ℕ} (hp : Positive H)
    (hc : (H.card:ℝ) ≤ C) :
    ∑ h ∈ H, ∑ k ∈ H, gcdPair h k ≤ Gal.cost false * H.card * (ell C)^2 := by
  apply le_trans _ (Gal.gcd_bound false hC hp hc)
  exact le_of_eq (sum_congr rfl fun h hh => sum_congr rfl fun k hk =>
    (kernel_ordinary (hp h hh) (hp k hk)).symm)

end Fluct
