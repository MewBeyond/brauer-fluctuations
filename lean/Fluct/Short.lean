import Fluct.Hits
import Fluct.PrimitiveCharge
import Fluct.KernelSum

open Real Finset

noncomputable section
namespace Fluct

def charge (x : ℂ) (h : ℕ) : ℝ := loss ‖cy h x‖ + h.totient * log 2

lemma charge_nonneg (x : ℂ) (h : ℕ) : 0 ≤ charge x h :=
  add_nonneg (loss_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))

lemma charge_close (t : ℝ) {n : ℕ} (hn : 0 < n) :
    single (turn t) n ≤ charge (turn t) (closeRat t n).den := by
  have hd := closeRat_dvd t n
  have ht : |(n:ℝ) * (t - closeRat t n)| ≤ 1/2 := by
    rw [abs_mul, Nat.abs_cast, ← closeRat_error t hn]
    exact abs_sub_round _
  apply (multiple_loss hn hd ht).trans
  apply primitive_charge (r := closeRat t n)
  rw [den_error]
  have hb := residual_le (t := t) hn hd
  rw [abs_mul, Nat.abs_cast] at hb
  exact hb.trans ht

lemma one_denom {Y : ℕ} (hY : 0 < Y) {x : ℂ} (hx : ‖x‖ = 1) :
    ∃ h : ℕ, 0 < h ∧ h ≤ Y ∧ ∀ n ∈ Icc 1 Y, cutoffLog Y < single x n →
      h ∣ n ∧ single x n ≤ charge x h := by
  obtain ⟨t, rfl⟩ := turn_angle hx
  by_cases hit : ∃ m ∈ Icc 1 Y, cutoffLog Y < single (turn t) m
  · obtain ⟨m,hm,he⟩ := hit
    have hd := (Nat.le_of_dvd (mem_Icc.mp hm).1 (closeRat_dvd t m)).trans (mem_Icc.mp hm).2
    refine ⟨_, (closeRat t m).den_pos, hd, ?_⟩
    intro n hn hu
    rw [denominator_unique hY hm hn he hu]
    exact ⟨closeRat_dvd t n, charge_close t (mem_Icc.mp hn).1⟩
  · exact ⟨1, Nat.one_pos, hY, fun n hn he => False.elim (hit ⟨n,hn,he⟩)⟩

variable {q b : ℕ} {z : Fin b → AC}

lemma charge_bound (hw : Weil q z) {h : ℕ} (hh : 0 < h) :
    ∑ i, charge (incl (z i)) h ≤ 3 * b * log q * primitive h := by
  have h2 : log 2 ≤ log q := log_le_log (by norm_num) (by exact_mod_cast hw.1)
  unfold charge primitive
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [primitive_evaluation hw hh, mul_le_mul_of_nonneg_left h2
    (show 0 ≤ (b:ℝ)*h.totient by positivity)]

theorem short_bound (hw : Weil q z) {Y : ℕ} (hY : 0 < Y) :
    ∃ H : Finset ℕ, Positive H ∧ H.card ≤ b ∧ (∀ h ∈ H, h ≤ Y) ∧
      ∀ n ∈ Icc 1 Y, total z n ≤
        b * cutoffLog Y + 3 * b * log q * mass H primitive n := by
  choose f hf using fun i => one_denom hY (hw.2.1 i)
  let H := univ.image f
  have hp : Positive H := by
    intro h hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact (hf i).1
  refine ⟨H, hp, card_image_le.trans (by simp), ?_, ?_⟩
  · intro h hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact (hf i).2.1
  intro n hn
  let g := fun i => charge (incl (z i))
  have ht (i : Fin b) : single (incl (z i)) n ≤ cutoffLog Y + mass H (g i) n := by
    have hg (j : ℕ) (_ : j ∈ H) : 0 ≤ g i j := charge_nonneg _ _
    rcases le_or_gt (single (incl (z i)) n) (cutoffLog Y) with hle | hlt
    · exact hle.trans (le_add_of_nonneg_right (mass_nonneg hg _))
    obtain ⟨hd,hf'⟩ := (hf i).2.2 n hn hlt
    have hm : f i ∈ H := mem_image_of_mem _ (mem_univ _)
    exact hf'.trans ((mass_single hg hm hd).trans (le_add_of_nonneg_left (cutoffLog_nonneg hY)))
  have hs := sum_le_sum (s := univ) (fun i _ => ht i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact hs.trans (add_le_add le_rfl (mass_combine n g primitive
    (fun h hh => charge_bound hw (hp h hh))))

end Fluct
