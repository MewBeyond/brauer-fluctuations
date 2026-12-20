import Fluct.Series

open Real Finset
open scoped Classical

noncomputable section
namespace Fluct

def AllRoots {b : ℕ} (z : Fin b → AC) := ∀ i, TorsionRoot (incl (z i))

variable {b q : ℕ} {z : Fin b → AC} {C : ℝ} {E : ℕ → ℝ} {D S : Finset ℕ}

lemma all_roots_term (hc : Control q z C D E) (ht : AllRoots z) (n : ℕ) :
    total z n / (C * log q) / n ≤ 1 / (n:ℝ) := by
  have h := torsion_sum hc.weil n
  simp only [if_pos (ht _)] at h
  have hl := log_q_pos hc.weil.1
  have hp := hc.pos
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity),one_mul]
  exact h.trans (mul_le_mul hc.degree
    (log_le_log (by norm_num) (by exact_mod_cast hc.weil.1))
    (log_nonneg (by norm_num)) hp.le)

lemma all_roots_point (hc : Control q z C D E) (ht : AllRoots z) (n : ℕ) :
    scaled C E n ^ 2 ≤ 2*(5^2*(1/(n:ℝ))^2 + 8^2*divSum D ordinary n ^ 2) := by
  by_cases hn : n = 0
  · subst n
    simp [scaled,divSum]
  have h := hc.normalize (Nat.pos_of_ne_zero hn)
  have hh : scaled C E n ≤ 5*(1/(n:ℝ)) + 8*divSum D ordinary n := by
    linarith [all_roots_term hc ht n]
  linarith [pow_le_pow_left₀ (hc.scaled_nonneg n) hh 2,
    sq_nonneg (5*(1/(n:ℝ))-8*divSum D ordinary n)]

lemma all_roots_sum (hc : Control q z C D E) (ht : AllRoots z)
    {A K : ℝ} (ha : ∑ n ∈ S, (1/(n:ℝ))^2 ≤ A)
    (hk : ∑ n ∈ S, divSum D ordinary n ^ 2 ≤ K) :
    ∑ n ∈ S, summand C E n ≤ 2*(5^2*A+8^2*K) := by
  apply (sum_le_sum fun n (_ : n ∈ S) => all_roots_point hc ht n).trans
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith

lemma all_roots_energy (hc : Control q z C D E) (ht : AllRoots z) (S : Finset ℕ) :
    ∑ n ∈ S, summand C E n ≤ 562 * zetaTwo * C := by
  apply (all_roots_sum hc ht (one_squares S) (hc.budget.square S)).trans
  linarith [mul_le_mul_of_nonneg_left hc.one zetaTwo_nn,
    mul_le_mul_of_nonneg_left hc.degree zetaTwo_nn]

theorem all_roots_square (hc : Control q z C D E) (ht : AllRoots z) :
    Summable (summand C E) ∧ ∑' n, summand C E n ≤ 562*zetaTwo*C := by
  have h := all_roots_energy hc ht
  have hs := summable_of_sum_le (f := summand C E) (fun _ => sq_nonneg _) h
  exact ⟨hs,hs.tsum_le_of_sum_le h⟩

theorem all_roots_tail (hc : Control q z C D E) (ht : AllRoots z)
    {m : ℕ} (hm : 0 < m) (hS : ∀ n ∈ S, m < n) :
    ∑ n ∈ S, summand C E n ≤ 562*C^4 / m := by
  have ha : ∑ n ∈ S, (1/(n:ℝ))^2 ≤ 1/(m:ℝ) := by
    simp only [div_pow, one_pow]
    exact one_tail hm S hS
  apply (all_roots_sum hc ht ha (hc.budget.tail hm S hS)).trans
  field_simp
  linarith [one_le_pow₀ hc.one (n := 4),pow_le_pow_left₀ (by positivity) hc.degree 4]

theorem all_roots_count (hc : Control q z C D E) (ht : AllRoots z)
    {ε : ℝ} (he : 0 < ε) : CountAtMost (bad C E ε) (562*zetaTwo*C / ε^2) := by
  apply count_transfer
  intro S hs
  have hu (n : ℕ) (hn : n ∈ S) : ε^2 ≤ summand C E n := by
    obtain ⟨h1,h2⟩ := hs hn
    have hp := hc.pos
    apply pow_le_pow_left₀ he.le
    rw [scaled,le_div_iff₀ (by positivity),← mul_assoc]
    exact h2.le
  have hx := (sum_le_sum hu).trans (all_roots_energy hc ht S)
  rw [sum_const, nsmul_eq_mul] at hx
  exact (le_div_iff₀ (by positivity)).mpr hx

structure PeriodicResults (C : ℝ) (E : ℕ → ℝ) : Prop extends MeanResults C E where
  converges : Summable (summand C E)
  square : ∑' n, summand C E n ≤ 562*zetaTwo*C
  tail : ∀ m : ℕ, 0 < m → (∑' n, if m < n then summand C E n else 0) ≤ 562*C^4 / m
  globalCount : ∀ ε : ℝ, 0 < ε → CountAtMost (bad C E ε) (562*zetaTwo*C / ε^2)

theorem periodic_results (hc : Control q z C D E) (ht : AllRoots z) :
    PeriodicResults C E := by
  obtain ⟨hs,hu⟩ := all_roots_square hc ht
  refine ⟨hc.mean_results,hs,hu,?_,fun _ => all_roots_count hc ht⟩
  intro m hm
  have hr : Summable (fun n => if m < n then summand C E n else 0) := by
    apply Summable.of_nonneg_of_le _ _ hs
    · intro n
      split
      · exact sq_nonneg _
      · exact le_rfl
    · intro n
      split
      · exact le_rfl
      · exact sq_nonneg _
  apply hr.tsum_le_of_sum_le
  intro S
  rw [← Finset.sum_filter]
  exact all_roots_tail hc ht hm (fun _ hn => (mem_filter.mp hn).2)

end Fluct
