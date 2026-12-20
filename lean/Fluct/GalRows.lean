import Fluct.GalBasics

open Finset

noncomputable section
namespace Fluct.Gal

def rate (r : ℝ) := 1 / (2 - r)
def vector (r : ℝ) (i : ℕ) := wt true r i * rate r ^ i
def factor (u : Bool) (r : ℝ) :=
  if u then 1 + r*(1-r)/2 else 1 + radius r

variable {r : ℝ}

lemma rate_pos (hr : r < 1) : 0 < rate r := div_pos one_pos (by linarith)

lemma vector_pos (hr : r < 1) (i : ℕ) : 0 < vector r i :=
  mul_pos (wt_pos _ hr _) (pow_pos (rate_pos hr) _)

lemma ratio (h : 0 < r) (hr : r < 1) : 0 < r * rate r ∧ r * rate r < 1 := by
  refine ⟨mul_pos h (rate_pos hr), ?_⟩
  rw [rate, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
  linarith

lemma row_prefix (r : ℝ) (i : ℕ) :
    ∑ j ∈ range (i+1), wt true r j ^ 2 * (r / rate r) ^ (i-j) = 1 := by
  induction i with
  | zero => simp [wt]
  | succ i hi =>
    rw [sum_range_succ]
    have he : ∑ j ∈ range (i+1), wt true r j ^ 2 * (r / rate r) ^ (i+1-j) =
        (∑ j ∈ range (i+1), wt true r j ^ 2 * (r / rate r) ^ (i-j)) * (r / rate r) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [show i+1-j=i-j+1 by omega, pow_succ (r / rate r), mul_assoc]
    rw [he, hi, Nat.sub_self, pow_zero]
    simp [wt, rate]
    ring

lemma row_left (hr : r < 1) {i j : ℕ} (hj : j ≤ i) :
    entry true r i j * (vector r j / vector r i) =
      wt true r j ^ 2 * (r / rate r) ^ (i-j) := by
  have ha := (wt_pos true hr i).ne'
  have ht := (rate_pos hr).ne'
  unfold entry vector sep
  rw [Nat.sub_eq_zero_of_le hj, Nat.add_zero, div_pow,
    show rate r ^ i = rate r ^ j * rate r ^ (i-j) by rw [← pow_add, Nat.add_sub_of_le hj]]
  field_simp

lemma row_right (hr : r < 1) {i j : ℕ} (hj : i < j) :
    entry true r i j * (vector r j / vector r i) =
      (1-r)^2 * (r * rate r)^(j-i) := by
  have ha := (wt_pos true hr i).ne'
  have ht := (rate_pos hr).ne'
  unfold entry vector sep
  rw [Nat.sub_eq_zero_of_le hj.le, Nat.zero_add, mul_pow,
    show rate r ^ j = rate r ^ i * rate r ^ (j-i) by rw [← pow_add, Nat.add_sub_of_le hj.le],
    show wt true r j = 1-r by simp [wt,show j ≠ 0 by omega]]
  field_simp

lemma weighted_row (h : 0 < r) (hr : r < 1) (S : Finset ℕ) (i : ℕ) :
    ∑ j ∈ S, entry true r i j * (vector r j / vector r i) ≤ 1 + r*(1-r)/2 := by
  rw [← sum_filter_add_sum_filter_not S (fun j => j ≤ i)]
  apply add_le_add
  · rw [← row_prefix r i]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (s := S.filter (· ≤ i)) (t := range (i+1))
      (f := fun j => wt true r j ^ 2 * (r / rate r) ^ (i-j))
      (fun _ hj => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2))
      (fun _ _ _ => by have := rate_pos hr; positivity))
    exact sum_le_sum fun _ hj => (row_left hr (mem_filter.mp hj).2).le
  · have hp := ratio h hr
    have hb := geo_bound hp.1.le hp.2 (S.filter (fun j => ¬j ≤ i)) (fun j => j-i)
      (fun _ hj => Nat.sub_pos_of_lt (lt_of_not_ge (mem_filter.mp hj).2)) (by
        intro j hj k hk he
        have := (mem_filter.mp hj).2
        have := (mem_filter.mp hk).2
        dsimp at he
        omega)
    have he := mul_le_mul_of_nonneg_left hb (sq_nonneg (1-r))
    rw [mul_sum] at he
    refine le_trans (sum_le_sum (fun j hj => (row_right hr
      (lt_of_not_ge (mem_filter.mp hj).2)).le)) (he.trans ?_)
    have hn : 1-r * rate r ≠ 0 := sub_ne_zero.mpr hp.2.ne'
    apply le_of_eq
    field_simp
    unfold rate
    have hd : 2-r ≠ 0 := by linarith
    field_simp
    ring

lemma ordinary_row (h : 0 < r) (hr : r < 1) (S : Finset ℕ) (i : ℕ) :
    ∑ j ∈ S, entry false r i j ≤ 1 + radius r := by
  calc
    _ = ∑ j ∈ S, ((if j = i then (1:ℝ) else 0) + off r i j) := by
      apply sum_congr rfl
      intro j _
      by_cases he : j = i
      · simp [he, entry, wt, sep, off]
      · simp [entry, wt, off, he, Ne.symm he]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq']
      exact add_le_add (by split <;> norm_num) (off_row h hr S i)

end Fluct.Gal
