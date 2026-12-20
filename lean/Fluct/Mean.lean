import Fluct.OffPeriod
import Fluct.Multiples

open Real Finset

noncomputable section
namespace Fluct

variable {M b q : ℕ} {z : Fin b → AC}

lemma angle_mean {x : ℂ} (hx : ‖x‖ = 1) (hM : 0 < M) :
    ∃ d : ℕ, 0 < d ∧ ∑ n ∈ Icc 1 M, single x n ≤
      10 * M + ∑ n ∈ Icc 1 M, (if d ∣ n then single x d else 0) := by
  obtain ⟨t,rfl⟩ := turn_angle hx
  obtain ⟨r,hr,he⟩ := dirichlet t hM
  refine ⟨r.den,r.den_pos,?_⟩
  rw [← sum_filter, ← sum_filter_add_sum_filter_not (Icc 1 M) (fun n => r.den ∣ n)
    (single (turn t)), add_comm]
  apply add_le_add (off_mean he hr)
  apply sum_le_sum
  intro n hn
  obtain ⟨hu,hd⟩ := mem_filter.mp hn
  exact dirichlet_multiple he (mem_Icc.mp hu).1 (mem_Icc.mp hu).2 hd

lemma charge_mean (hw : Weil q z) {h : ℕ} (hh : 0 < h) :
    total z h ≤ 2 * b * log q * ordinary h := by
  have ht : log 2 ≤ log q := log_le_log (by norm_num) (by exact_mod_cast hw.1)
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hl : log 2 ≤ h * log q :=
    ht.trans (le_mul_of_one_le_left (log_q_pos hw.1).le h1)
  unfold ordinary
  linarith [integer_evaluation hw h, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) b)]

theorem analytic_mean (hw : Weil q z) (hM : 0 < M) :
    ∑ n ∈ Icc 1 M, total z n ≤ 10 * M * b + 2 * b * log q * (b * (M:ℝ)) := by
  choose f hf using fun i => angle_mean (hw.2.1 i) hM
  let H := univ.image f
  have hp : Positive H := by
    intro h hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact (hf i).1
  have hc : H.card ≤ b := card_image_le.trans (by simp)
  let g := fun i => single (incl (z i))
  have hi (i : Fin b) :
      ∑ n ∈ Icc 1 M, g i n ≤ 10 * M + ∑ n ∈ Icc 1 M, mass H (g i) n := by
    apply (hf i).2.trans
    apply add_le_add le_rfl
    apply sum_le_sum
    intro n _
    have hn (j : ℕ) (_ : j ∈ H) : 0 ≤ g i j := single_nonneg _ _
    split
    · rename_i h
      exact mass_single hn (mem_image_of_mem _ (mem_univ i)) h
    · exact mass_nonneg hn _
  have hs := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    sum_comm (s := univ) (t := Icc 1 M) (f := fun i n => mass H (g i) n)] at hs
  unfold total
  rw [sum_comm]
  apply hs.trans
  rw [mul_comm (b:ℝ) (10*M)]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ n ∈ Icc 1 M, 2 * b * log q * mass H ordinary n :=
      sum_le_sum fun n _ => mass_combine n g ordinary (fun h hh => charge_mean hw (hp h hh))
    _ ≤ _ := by
      rw [← mul_sum]
      have ht := log_q_pos hw.1
      exact mul_le_mul_of_nonneg_left ((mean_mass hp M).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hc) (by positivity))) (by positivity)

end Fluct
