import Fluct.Tail
import Fluct.Gal

open Finset Real

noncomputable section
namespace Fluct

def shape (C : ℝ) := C * √(ell C)
def shortConstant := 3*(1884^2*zetaTwo + 3^2*(zetaTwo*Gal.cost true) + 8^2*(zetaTwo*4))
def globalConstant := shortConstant + 1

lemma shortConstant_nn : 0 ≤ shortConstant := by
  have := zetaTwo_nn
  have := Gal.cost_pos true
  unfold shortConstant
  positivity

lemma globalConstant_pos : 0 < globalConstant :=
  add_pos_of_nonneg_of_pos shortConstant_nn one_pos

variable {b q : ℕ} {z : Fin b → AC} {C : ℝ} {E : ℕ → ℝ} {D H S : Finset ℕ}

lemma shape_ge (hc : 2 ≤ C) : C ≤ shape C :=
  le_mul_of_one_le_right (by linarith) (sqrt_ell_ge hc)

lemma shape_bound (hc : 2 ≤ C) : shape C ≤ C * (ell C)^2 := by
  have ht := ell_ge hc
  have he := Real.sq_sqrt (le_trans zero_le_one ht)
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  nlinarith [sqrt_ell_ge hc]

lemma weighted_square (hc : 2 ≤ C) (hp : Positive H) (hr : (H.card:ℝ) ≤ C)
    (S : Finset ℕ) :
    ∑ n ∈ S, divSum H primitive n ^ 2 ≤ (zetaTwo * Gal.cost true) * shape C := by
  apply le_trans (finite_square hp primitive S)
  apply le_trans (mul_le_mul_of_nonneg_left (weighted_gal hc hp hr) zetaTwo_nn)
  have he := mul_le_mul_of_nonneg_left hr (Gal.cost_pos true).le
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))
    zetaTwo_nn)
  unfold shape
  exact le_of_eq (by ring)

lemma one_squares (S : Finset ℕ) : ∑ n ∈ S, (1/(n:ℝ))^2 ≤ zetaTwo := by
  simpa only [div_pow, one_pow] using
    (zetaTwo_sum.summable.sum_le_tsum S (fun n _ => by positivity)).trans zetaTwo_sum.tsum_eq.le

theorem short_square (hc : Control q z C D E) (hS : S ⊆ Icc 1 (wide C)) :
    ∑ n ∈ S, scaled C E n ^ 2 ≤ shortConstant * shape C := by
  obtain ⟨H,hp,hr,_,hs⟩ := short_bound hc.weil (wide_pos hc.one)
  have hb := hc.degree
  have hl := shape_ge hc.ge
  have hv : (H.card:ℝ) ≤ C := (Nat.cast_le.mpr hr).trans hb
  have ht (n : ℕ) (hn : n ∈ S) : scaled C E n ≤
      1884 * √C * (1/(n:ℝ)) + 3 * divSum H primitive n + 8 * divSum D ordinary n :=
    (hc.normalize (mem_Icc.mp (hS hn)).1).trans
      (add_le_add (short_point hc.weil hc.one hb (hs n (hS hn))) le_rfl)
  have ha : ∑ n ∈ S, (1884 * √C * (1/(n:ℝ)))^2 ≤ 1884^2 * zetaTwo * shape C := by
    apply (scale_squares _ S (fun n => 1/(n:ℝ)) (one_squares S)).trans
    rw [mul_pow, Real.sq_sqrt hc.pos.le]
    have := zetaTwo_nn
    linarith [mul_le_mul_of_nonneg_left hl zetaTwo_nn]
  have hd : ∑ n ∈ S, divSum D ordinary n ^ 2 ≤ (zetaTwo * 4) * shape C := by
    apply (hc.budget.square S).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb.trans hl) (by norm_num)) zetaTwo_nn
  apply (square_sum S (scaled C E) (fun n => 1884 * √C * (1/(n:ℝ)))
    (fun n => 3*divSum H primitive n) (fun n => 8*divSum D ordinary n)
    (fun n _ => hc.scaled_nonneg n) ht ha
    (scale_squares 3 S _ (weighted_square hc.ge hp hv S))
    (scale_squares 8 S _ hd)).trans
  unfold shortConstant
  exact le_of_eq (by ring)

theorem finite_energy (hbg : BiluGunHong) (hc : Control q z C D E)
    (S : Finset ℕ) : ∑ n ∈ S, scaled C E n ^ 2 ≤ globalConstant * shape C := by
  rw [← sum_filter_add_sum_filter_not S (fun n => n ≤ wide C), globalConstant, add_mul]
  apply add_le_add
  · let A := S.filter (fun n => n ≤ wide C)
    have hA : A.erase 0 ⊆ Icc 1 (wide C) := by
      intro n hn
      obtain ⟨he,hm⟩ := mem_erase.mp hn
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero he,(mem_filter.mp hm).2⟩
    have hs := short_square hc hA
    change ∑ n ∈ A, scaled C E n ^ 2 ≤ _
    by_cases hz : 0 ∈ A
    · rw [← add_sum_erase A _ hz]
      simpa [scaled] using hs
    · rwa [erase_eq_of_notMem hz] at hs
  · apply le_trans (tail_wide hbg hc (fun n hn => lt_of_not_ge (mem_filter.mp hn).2))
    rw [one_mul]
    exact hc.one.trans (shape_ge hc.ge)

end Fluct
