import Fluct.Envelope
import Fluct.Mean

open Real Finset

noncomputable section
namespace Fluct

def scaled (C : ℝ) (E : ℕ → ℝ) (n : ℕ) := E n / (n*C)

variable {b q M n : ℕ} {z : Fin b → AC} {C : ℝ} {E : ℕ → ℝ} {D : Finset ℕ}

lemma Control.ge (hc : Control q z C D E) : 2 ≤ C :=
  (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hc.complexity

lemma Control.one (hc : Control q z C D E) : 1 ≤ C := by linarith [hc.ge]

lemma Control.pos (hc : Control q z C D E) : 0 < C := one_pos.trans_le hc.one

lemma Control.degree (hc : Control q z C D E) : (b:ℝ) ≤ C := by linarith [hc.complexity]

lemma Control.scaled_nonneg (hc : Control q z C D E) (n : ℕ) : 0 ≤ scaled C E n :=
  div_nonneg (hc.nonneg n) (mul_nonneg (Nat.cast_nonneg _) hc.pos.le)

lemma Control.normalize (hc : Control q z C D E) (hn : 0 < n) :
    scaled C E n ≤ 4*(1/(n:ℝ)) + total z n / (C * log q) / n + 8*divSum D ordinary n := by
  apply le_trans (div_le_div_of_nonneg_right (hc.charge n hn) (mul_nonneg (by positivity) hc.pos.le))
  have hp := hc.pos
  have hl := log_q_pos hc.weil.1
  unfold divSum
  exact le_of_eq (by field_simp)

lemma Control.analytic (hc : Control q z C D E) (hM : 0 < M) :
    ∑ n ∈ Icc 1 M, total z n / log q ≤ 20*M*b + 2*(b:ℝ)^2*(M:ℝ) := by
  have hp := log_q_pos hc.weil.1
  rw [← Finset.sum_div]
  apply (div_le_iff₀ hp).mpr
  apply (analytic_mean hc.weil hM).trans
  linarith [mul_le_mul_of_nonneg_left (log_q_lower hc.weil.1)
    (by positivity : 0 ≤ (M:ℝ)*b)]

theorem mean_bound (hc : Control q z C D E) (hM : 0 < M) :
    ∑ n ∈ Icc 1 M, E n ≤ 34 * M * C^2 := by
  have hb := hc.degree
  have hp := hc.pos
  have ht : (D.card:ℝ) ≤ C := (Nat.cast_le.mpr hc.budget.size).trans hb
  have he := (mean_mass hc.budget.pos M).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg M))
  apply (sum_le_sum fun n hn => hc.charge n (mem_Icc.mp hn).1).trans
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel, ← mul_sum]
  have h1 : C ≤ C^2 := by nlinarith [hc.one]
  linarith [hc.analytic hM, mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2) (Nat.cast_nonneg (α := ℝ) M)]

lemma three_squares {x y u v : ℝ} (h : x ≤ y+u+v) (hx : 0 ≤ x) :
    x^2 ≤ 3*(y^2 + u^2 + v^2) := by
  linarith [pow_le_pow_left₀ hx h 2, sq_nonneg (y-u), sq_nonneg (u-v), sq_nonneg (v-y)]

lemma square_sum (S : Finset ℕ) (X A B L : ℕ → ℝ) {x y z : ℝ}
    (hX : ∀ n ∈ S, 0 ≤ X n) (h : ∀ n ∈ S, X n ≤ A n + B n + L n)
    (hA : ∑ n ∈ S, A n ^ 2 ≤ x) (hB : ∑ n ∈ S, B n ^ 2 ≤ y)
    (hL : ∑ n ∈ S, L n ^ 2 ≤ z) :
    ∑ n ∈ S, X n ^ 2 ≤ 3*(x+y+z) := by
  apply (sum_le_sum fun n hn => three_squares (h n hn) (hX n hn)).trans
  rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA hB) hL) (by norm_num)

lemma scale_squares (a : ℝ) (S : Finset ℕ) (X : ℕ → ℝ) {x : ℝ}
    (h : ∑ n ∈ S, X n^2 ≤ x) :
    ∑ n ∈ S, (a*X n)^2 ≤ a^2*x := by
  simp only [mul_pow, ← mul_sum]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end Fluct
