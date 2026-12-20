import Fluct.Loss
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic

open Real Finset

noncomputable section
namespace Fluct.Gal

def sep (i j : ℕ) : ℕ := (i-j) + (j-i)

def wt (u : Bool) (r : ℝ) (i : ℕ) : ℝ := if u ∧ i ≠ 0 then 1-r else 1

def entry (u : Bool) (r : ℝ) (i j : ℕ) := wt u r i * wt u r j * r ^ sep i j

def off (r : ℝ) (i j : ℕ) := if i = j then 0 else r ^ sep i j

def radius (r : ℝ) := 2 * r / (1-r)

def gamma (d : ℝ) := (1 + d)/2

def Prob (S : Finset ℕ) (x : ℕ → ℝ) := (∀ i ∈ S, 0 ≤ x i) ∧ ∑ i ∈ S, x i = 1

variable {r : ℝ} {S : Finset ℕ} {x : ℕ → ℝ}

lemma Prob.le_one (hx : Prob S x) {i : ℕ} (hi : i ∈ S) : x i ≤ 1 :=
  (single_le_sum hx.1 hi).trans hx.2.le

lemma wt_pos (u : Bool) (hr : r < 1) (i : ℕ) : 0 < wt u r i := by
  unfold wt
  split <;> linarith

lemma wt_le (u : Bool) (hr : 0 ≤ r) (i : ℕ) : wt u r i ≤ 1 := by
  unfold wt
  split <;> linarith

lemma entry_nn (u : Bool) (h : 0 < r) (hr : r < 1) (i j : ℕ) : 0 ≤ entry u r i j :=
  mul_nonneg (mul_nonneg (wt_pos u hr i).le (wt_pos u hr j).le) (pow_nonneg h.le _)

lemma entry_symm (u : Bool) (r : ℝ) (i j : ℕ) : entry u r i j = entry u r j i := by
  rw [entry, entry, sep, sep, add_comm (i-j), mul_comm (wt u r i)]

lemma off_symm (r : ℝ) (i j : ℕ) : off r i j = off r j i := by
  simp only [off, sep, add_comm (i-j), eq_comm (a := i) (b := j)]

lemma off_nn (hr : 0 < r) (i j : ℕ) : 0 ≤ off r i j := by
  unfold off
  split <;> positivity

lemma radius_pos (h : 0 < r) (hr : r < 1) : 0 < radius r :=
  div_pos (by positivity) (by linarith)

lemma geo_bound (h : 0 ≤ r) (hr : r < 1) (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ∈ S, 0 < f i) (hi : Set.InjOn f S) :
    ∑ i ∈ S, r ^ f i ≤ r / (1 - r) := by
  let T := S.image f
  have ht : 0 ∉ T := by
    intro he
    obtain ⟨i,hs,he⟩ := mem_image.mp he
    exact (hf i hs).ne' he
  have hg := hasSum_geometric_of_lt_one h hr
  have hb := hg.summable.sum_le_tsum (insert 0 T) (fun i _ => pow_nonneg h i)
  rw [hg.tsum_eq, sum_insert ht, pow_zero] at hb
  have hid : (1-r)⁻¹ = 1 + r/(1-r) := by
    have hn : 1-r ≠ 0 := by linarith
    field_simp
    ring
  rw [hid] at hb
  rw [← sum_image hi]
  exact (le_of_add_le_add_left hb)

lemma off_row (h : 0 < r) (hr : r < 1) (S : Finset ℕ) (i : ℕ) :
    ∑ j ∈ S, off r i j ≤ radius r := by
  have hl := geo_bound h.le hr (S.filter (· < i)) (fun j => i-j)
    (fun j hj => Nat.sub_pos_of_lt (mem_filter.mp hj).2) (by
      intro j hj k hk he
      have := (mem_filter.mp hj).2
      have := (mem_filter.mp hk).2
      dsimp at he
      omega)
  have hu := geo_bound h.le hr (S.filter (i < ·)) (fun j => j-i)
    (fun j hj => Nat.sub_pos_of_lt (mem_filter.mp hj).2) (by
      intro j hj k hk he
      have := (mem_filter.mp hj).2
      have := (mem_filter.mp hk).2
      dsimp at he
      omega)
  have he : ∑ j ∈ S, off r i j =
      (∑ j ∈ S with j < i, r ^ (i-j)) + ∑ j ∈ S with i < j, r ^ (j-i) := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp [off, sep, hji.ne', hji, hji.not_gt, Nat.sub_eq_zero_of_le hji.le]
    · simp [off]
    · simp [off, sep, hij.ne, hij, hij.not_gt, Nat.sub_eq_zero_of_le hij.le]
  rw [he, radius, mul_div_assoc, two_mul]
  exact add_le_add hl hu

end Fluct.Gal
