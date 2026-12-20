import Fluct.GalSchur
import Fluct.GalCost

open Finset Real

noncomputable section
namespace Fluct.Gal

variable {r d t : ℝ} {S : Finset ℕ} {x y : ℕ → ℝ}

lemma off_sum (h : 0 < r) (hr : r < 1) (hx : Prob S x) (hy : Prob S y)
    (hd : 0 < d) (ht : 0 < t) :
    ∑ i ∈ S, ∑ j ∈ S, 2 * (off r i j * (x i ^ gamma d * y j ^ gamma d)) ≤
    radius r * (3 * (t * deficit S x y + t⁻¹)) := by
  have he (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
      2 * (off r i j * (x i ^ gamma d * y j ^ gamma d)) ≤
        off r i j * rowCost t S x y i + off r j i * colCost t x y j := by
    by_cases hij : i = j
    · simp [hij,off]
    rw [off_symm r j i, mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (off_cost hx hy hd ht hi hj hij) (off_nn h _ _)
  apply (sum_le_sum (s := S) fun i hi => sum_le_sum (s := S) (he i hi)).trans
  simp only [sum_add_distrib]
  rw [← costs_sum hx hy, mul_add]
  apply add_le_add
  · exact row_sum_le (fun i _ => off_row h hr S i) _ (row_nn hx hy ht)
  · rw [sum_comm]
    exact row_sum_le (fun j _ => off_row h hr S j) _ (col_nn hx hy ht)

lemma split_entry (u : Bool) (h : 0 < r) (hr : r < 1)
    (i j : ℕ) : entry u r i j ≤ (if j = i then 1 else 0) + off r i j := by
  have h1 := mul_le_one₀ (wt_le u h.le i) (wt_pos u hr j).le (wt_le u h.le j)
  apply (mul_le_mul_of_nonneg_right h1 (pow_nonneg h.le (sep i j))).trans
  by_cases he : j = i
  · simp [he, sep, off]
  · simp [off, he, Ne.symm he]

lemma total_entry (u : Bool) (h : 0 < r) (hr : r < 1)
    (hx : Prob S x) (hy : Prob S y) (hd : 0 < d) (hd1 : d ≤ 1) (ht : 0 < t) :
    2 * bilinear u r d S x y ≤ 2 * (1 - d * deficit S x y) +
      radius r * (3 * (t * deficit S x y + t⁻¹)) := by
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (diag_bound hx hy hd hd1)
    (by norm_num : (0:ℝ) ≤ 2)) (off_sum h hr hx hy hd ht))
  unfold bilinear
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  have H : ∑ j ∈ S, (if j=i then (1:ℝ) else 0) * (x i ^ gamma d * y j ^ gamma d) =
      x i ^ gamma d * y i ^ gamma d := by simp [ite_mul, hi]
  apply le_trans _ (le_of_eq (congrArg (fun a => 2*a +
    ∑ j ∈ S, 2 * (off r i j * (x i ^ gamma d * y j ^ gamma d))) H))
  dsimp only
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [← mul_add, ← add_mul]
  have := hx.1 _ hi
  have := hy.1 _ hj
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (split_entry u h hr i j) (by positivity)) (by norm_num)

theorem large_local (u : Bool) (h : 0 < r) (hr : r < 1) (hx : Prob S x) (hy : Prob S y)
    (hd : 0 < d) (hd1 : d ≤ 1) :
    bilinear u r d S x y ≤ 1 + 9 * radius r ^ 2 / (4*d) := by
  have hR := radius_pos h hr
  have he := total_entry u h hr hx hy hd hd1
    (show 0 < 2*d/(3*radius r) by positivity)
  have hid : 2 * (1-d*deficit S x y) + radius r *
      (3 * (2*d/(3*radius r) * deficit S x y + (2*d/(3*radius r))⁻¹)) =
      2 * (1 + 9 * radius r ^ 2 / (4*d)) := by
    field_simp
    ring
  linarith

end Fluct.Gal
