import Fluct.Nearest
import Mathlib.Data.Nat.ModEq

open Real Finset

noncomputable section
namespace Fluct

def signedGap (r : ℚ) (t : ℝ) (n : ℕ) : ℤ := n * r.num - r.den * round (n*t)

def gap (r : ℚ) (t : ℝ) (n : ℕ) : ℕ := (signedGap r t n).natAbs

lemma reduce_dvd (r : ℚ) {v : ℤ} (h : (r.den:ℤ) ∣ v * r.num) : (r.den:ℤ) ∣ v := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul] at h
  exact r.reduced.symm.dvd_of_dvd_mul_right h

lemma gap_pos {r : ℚ} {n : ℕ} (t : ℝ) (hd : ¬r.den ∣ n) : 0 < gap r t n := by
  have he : signedGap r t n ≠ 0 := by
    intro e
    apply hd
    apply Int.natCast_dvd_natCast.mp
    exact reduce_dvd r ⟨round (n*t), sub_eq_zero.mp e⟩
  exact Int.natAbs_pos.mpr he

lemma same_gap {r : ℚ} {t : ℝ} {m n : ℕ} (he : signedGap r t m = signedGap r t n)
    (hu : m / r.den = n / r.den) : m = n := by
  have hm : m ≡ n [MOD r.den] := by
    rw [Nat.modEq_iff_dvd]
    apply reduce_dvd r
    refine ⟨round (n*t) - round (m*t), ?_⟩
    unfold signedGap at he
    linarith
  have h := Nat.mod_add_div m r.den
  change m % r.den = n % r.den at hm
  rw [hm, hu, Nat.mod_add_div] at h
  exact h.symm

lemma gap_count (r : ℚ) (t : ℝ) (M : ℕ) {S : Finset ℕ} (hs : ∀ n ∈ S, n ≤ M) (d : ℕ) :
    #{n ∈ S | gap r t n = d} ≤ (M/r.den + 1)*2 := by
  let f := fun n => (n / r.den, decide (0 ≤ signedGap r t n))
  let T := range (M/r.den + 1) ×ˢ (univ : Finset Bool)
  have ct : T.card = (M/r.den + 1)*2 := by simp [T]
  rw [← ct]
  apply card_le_card_of_injOn f
  · intro n hn
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (hs n (mem_filter.mp hn).1))), mem_univ _⟩
  intro m hm n hn he
  have hd : (signedGap r t m).natAbs = (signedGap r t n).natAbs :=
    (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
  have hp : (0 ≤ signedGap r t m) ↔ (0 ≤ signedGap r t n) := by
    simpa [f] using congrArg Prod.snd he
  apply same_gap (r := r) (t := t) _ (congrArg Prod.fst he)
  rcases Int.natAbs_eq_natAbs_iff.mp hd with e | e
  · exact e
  · omega

lemma log_step (n : ℕ) :
    (n:ℝ) * (log ((n:ℝ)+1) - log n) ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  have h : 0 < (n:ℝ) := by positivity
  have hu := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [log_div (by positivity) h.ne'] at hu
  apply (mul_le_mul_of_nonneg_left hu h.le).trans
  rw [mul_sub, mul_div_cancel₀ _ h.ne']
  linarith

lemma log_cost (h m : ℕ) :
    ∑ d ∈ Icc 1 m, (log (h:ℝ) - log (d:ℝ)) ≤
      (m:ℝ) + m * (log (h:ℝ) - log (m:ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    linarith [log_step m]

end Fluct
