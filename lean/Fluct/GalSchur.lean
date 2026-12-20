import Fluct.GalRows
import Fluct.GalProb

open Real Finset

noncomputable section
namespace Fluct.Gal

variable {r d B : ℝ} {u : Bool} {S : Finset ℕ} {x y : ℕ → ℝ}

def bilinear (u : Bool) (r d : ℝ) (S : Finset ℕ) (x y : ℕ → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, entry u r i j * (x i ^ gamma d * y j ^ gamma d)

lemma row_sum_le {R : ℕ → ℕ → ℝ} (hr : ∀ i ∈ S, ∑ j ∈ S, R i j ≤ B)
    (x : ℕ → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i) :
    ∑ i ∈ S, ∑ j ∈ S, R i j * x i ≤ B * ∑ i ∈ S, x i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (hx i hi)

lemma schur (h : 0 < r) (hr : r < 1) (hx : Prob S x) (hy : Prob S y)
    (hd : 0 < d) (v : ℕ → ℝ) (hv : ∀ i, 0 < v i)
    (hb : ∀ i ∈ S, ∑ j ∈ S, entry u r i j * (v j / v i) ≤ B) :
    bilinear u r d S x y ≤ B := by
  let R := fun i j => entry u r i j * (v j / v i)
  have he (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
      2 * (entry u r i j * (x i ^ gamma d * y j ^ gamma d)) ≤
      R i j * x i + R j i * y j := by
    have ha := powered_le (hx.1 _ hi) (hy.1 _ hj) (hx.le_one hi) (hy.le_one hj)
      hd (div_pos (hv j) (hv i))
    rw [inv_div] at ha
    unfold R
    rw [entry_symm u r j i]
    linarith only [mul_le_mul_of_nonneg_left ha (entry_nn u h hr i j)]
  have hl : (∑ i ∈ S, ∑ j ∈ S, R i j * x i) ≤ B :=
    (row_sum_le hb x hx.1).trans (by rw [hx.2, mul_one])
  have hu : (∑ i ∈ S, ∑ j ∈ S, R j i * y j) ≤ B := by
    rw [sum_comm]
    exact (row_sum_le hb y hy.1).trans (by rw [hy.2, mul_one])
  have ht := sum_le_sum (s := S) (fun i hi => sum_le_sum (s := S) (he i hi))
  simp only [sum_add_distrib, ← mul_sum] at ht
  unfold bilinear
  linarith

theorem small_local (u : Bool) (h : 0 < r) (hr : r < 1)
    (hx : Prob S x) (hy : Prob S y) (hd : 0 < d) :
    bilinear u r d S x y ≤ factor u r := by
  cases u with
  | true => exact schur h hr hx hy hd (vector r) (vector_pos hr) (fun i _ => weighted_row h hr S i)
  | false =>
    apply schur h hr hx hy hd (fun _ => 1) (fun _ => one_pos)
    intro i _
    simpa [factor] using ordinary_row h hr S i

end Fluct.Gal
