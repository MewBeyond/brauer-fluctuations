import Fluct.GalProb

open Finset Real

noncomputable section
namespace Fluct.Gal

variable {d t : ℝ} {S : Finset ℕ} {x y : ℕ → ℝ}

def rowCost (t : ℝ) (S : Finset ℕ) (x y : ℕ → ℝ) (i : ℕ) :=
  t * (x i * (1 - y i)) + t * deficit S x y * x i + t⁻¹ * x i

def colCost (t : ℝ) (x y : ℕ → ℝ) (j : ℕ) :=
  t * (y j * (1 - x j)) + 2 * t⁻¹ * y j

lemma row_nn (hx : Prob S x) (hy : Prob S y) (ht : 0 < t) (i : ℕ) (hi : i ∈ S) :
    0 ≤ rowCost t S x y i := by
  unfold rowCost
  have := (deficit_range hx hy).1
  have := hx.1 _ hi
  have := sub_nonneg.mpr (hy.le_one hi)
  positivity

lemma col_nn (hx : Prob S x) (hy : Prob S y) (ht : 0 < t) (j : ℕ) (hj : j ∈ S) :
    0 ≤ colCost t x y j := by
  unfold colCost
  have := hy.1 _ hj
  have := sub_nonneg.mpr (hx.le_one hj)
  positivity

lemma costs_sum (hx : Prob S x) (hy : Prob S y) (t : ℝ) :
    (∑ i ∈ S, rowCost t S x y i) + (∑ j ∈ S, colCost t x y j) =
      3 * (t * deficit S x y + t⁻¹) := by
  simp only [rowCost, colCost, sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2]
  rw [← deficit_eq hx, ← deficit_eq hy, deficit_symm S y x]
  ring

lemma weighted_young {a b c t v : ℝ} (h : v ≤ a * t + b * t⁻¹)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hc1 : c ≤ 1) (ht : 0 < t) :
    c * v ≤ t * (a * c) + t⁻¹ * b := by
  linarith only [mul_le_mul_of_nonneg_left h hc,
    mul_le_mul_of_nonneg_right hc1 (mul_nonneg hb (inv_pos.mpr ht).le)]

lemma off_cost (hx : Prob S x) (hy : Prob S y) (hd : 0 < d) (ht : 0 < t)
    {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    2 * (x i ^ gamma d * y j ^ gamma d) ≤ rowCost t S x y i + colCost t x y j := by
  have hx0 := hx.1 _ hi
  have hy0 := hy.1 _ hj
  have h1 := powered_le hx0 hy0 (hx.le_one hi) (hy.le_one hj) hd ht
  have h2 := powered_le hy0 hx0 (hy.le_one hj) (hx.le_one hi) hd ht
  rw [mul_comm (y j ^ gamma d)] at h2
  have ha := weighted_young h1 hy0 (sub_nonneg.mpr (hy.le_one hi))
    (sub_le_self _ (hy.1 _ hi)) ht
  have hb := weighted_young h2 hx0 (sub_nonneg.mpr (hx.le_one hj))
    (sub_le_self _ (hx.1 _ hj)) ht
  have hc := weighted_young h1 hy0 (deficit_range hx hy).1 (deficit_range hx hy).2 ht
  have hv : 0 ≤ 2 * (x i ^ gamma d * y j ^ gamma d) := by positivity
  unfold rowCost colCost
  linarith only [ha,hb,hc,mul_le_mul_of_nonneg_right (deficit_pair hx hy hi hj hne) hv]

end Fluct.Gal
