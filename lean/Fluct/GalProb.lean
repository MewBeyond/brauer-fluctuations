import Fluct.GalBasics

open Real Finset

noncomputable section
namespace Fluct.Gal

variable {S : Finset ℕ} {x y : ℕ → ℝ} {d : ℝ}

lemma powered_le_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hd : 0 < d) : a ^ gamma d * b ^ gamma d ≤ √(a*b) := by
  rw [← Real.mul_rpow ha hb, sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_ge_of_imp (mul_nonneg ha hb) (mul_le_one₀ ha1 hb hb1)
    (by unfold gamma; linarith)
  intro _ he
  unfold gamma at he
  linarith

lemma twice_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 2*√(a*b) ≤ a + b := by
  rw [Real.sqrt_mul ha]
  nlinarith [sq_sqrt ha, sq_sqrt hb, sq_nonneg (√a - √b)]

lemma powered_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hd : 0 < d) (ht : 0 < t) :
    2*(a ^ gamma d * b ^ gamma d) ≤ a*t + b*t⁻¹ := by
  have h := twice_sqrt_le (mul_nonneg ha ht.le) (mul_nonneg hb (inv_pos.mpr ht).le)
  rw [mul_mul_mul_comm, mul_inv_cancel₀ ht.ne', mul_one] at h
  exact le_trans (by gcongr; exact powered_le_sqrt ha hb ha1 hb1 hd) h

def deficit (S : Finset ℕ) (x y : ℕ → ℝ) := 1 - ∑ i ∈ S, x i * y i

lemma deficit_eq (hx : Prob S x) (y : ℕ → ℝ) :
    deficit S x y = ∑ i ∈ S, x i * (1-y i) := by
  simp only [deficit, mul_sub, mul_one, sum_sub_distrib, hx.2]

lemma deficit_symm (S : Finset ℕ) (x y : ℕ → ℝ) :
    deficit S x y = deficit S y x := by
  simp only [deficit, mul_comm]

lemma deficit_range (hx : Prob S x) (hy : Prob S y) :
    0 ≤ deficit S x y ∧ deficit S x y ≤ 1 := by
  constructor
  · rw [deficit_eq hx]
    exact sum_nonneg fun _ hi => mul_nonneg (hx.1 _ hi) (sub_nonneg.mpr (hy.le_one hi))
  · exact sub_le_self _ (sum_nonneg fun _ hi => mul_nonneg (hx.1 _ hi) (hy.1 _ hi))

lemma deficit_pair (hx : Prob S x) (hy : Prob S y) {i j : ℕ}
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    1 ≤ (1-y i) + (1-x j) + deficit S x y := by
  have hsmall : y i + y j ≤ 1 := by
    rw [← hy.2]
    exact (show y i + y j = ∑ a ∈ ({i,j} : Finset ℕ), y a by simp [hne]).le.trans
      (sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩) (fun _ h _ => hy.1 _ h))
  have hl : x j * (1 - y j) ≤ deficit S x y := by
    rw [deficit_eq hx]
    exact single_le_sum (fun k hk => mul_nonneg (hx.1 _ hk) (sub_nonneg.mpr (hy.le_one hk))) hj
  nlinarith [mul_le_mul_of_nonneg_left hsmall (hx.1 j hj),
    mul_nonneg (sub_nonneg.mpr (hx.le_one hj)) (sub_nonneg.mpr (hy.le_one hi))]

lemma diag_bound (hx : Prob S x) (hy : Prob S y) (hd : 0 < d) (hd1 : d ≤ 1) :
    ∑ i ∈ S, x i ^ gamma d * y i ^ gamma d ≤ 1 - d * deficit S x y := by
  have h (i : ℕ) (hi : i ∈ S) :
      x i ^ gamma d * y i ^ gamma d ≤ (1-d)*((x i+y i)/2) + d*(x i*y i) := by
    have hi0 := hx.1 i hi
    have hj0 := hy.1 i hi
    have ht := mul_nonneg hi0 hj0
    have hm := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hd1) hd.le
      (sqrt_nonneg (x i*y i)) ht (by ring)
    rw [sqrt_eq_rpow, ← Real.rpow_mul ht, ← Real.rpow_add_of_nonneg ht
      (by nlinarith) hd.le, show 1/2*(1-d)+d=gamma d by unfold gamma; ring,
      Real.mul_rpow hi0 hj0, ← sqrt_eq_rpow] at hm
    exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left
      (by linarith [twice_sqrt_le hi0 hj0]) (sub_nonneg.mpr hd1)) le_rfl)
  apply (sum_le_sum h).trans
  simp only [sum_add_distrib, ← mul_sum, div_eq_mul_inv, ← sum_mul, hx.2, hy.2, deficit]
  linarith

end Fluct.Gal
