import Fluct.GalBasics
import Mathlib.NumberTheory.ArithmeticFunction

open Real Finset

noncomputable section
namespace Fluct.Gal

def separate (P U : Finset ℕ) : Prop := ∀ a ∈ U, ∀ b ∈ U,
  (∀ p ∈ P, a.factorization p = b.factorization p) → a = b

def fibre (p : ℕ) (U : Finset ℕ) (i : ℕ) := U.filter (fun a => a.factorization p = i)

def prob (p : ℕ) (U : Finset ℕ) (i : ℕ) : ℝ := (fibre p U i).card / (U.card : ℝ)

def pairProd (u : Bool) (P : Finset ℕ) (a b : ℕ) : ℝ :=
  ∏ p ∈ P, entry u (1/p) (a.factorization p) (b.factorization p)

def rect (u : Bool) (P U V : Finset ℕ) : ℝ :=
  ∑ a ∈ U, ∑ b ∈ V, pairProd u P a b

variable {P U V S : Finset ℕ} {p : ℕ}

lemma split_separate (h : separate (insert p P) U) (i : ℕ) : separate P (fibre p U i) := by
  intro a ha b hb he
  obtain ⟨ha,hai⟩ := mem_filter.mp ha
  obtain ⟨hb,hbi⟩ := mem_filter.mp hb
  apply h a ha b hb
  intro q hq
  rcases mem_insert.mp hq with rfl | hv
  · exact hai.trans hbi.symm
  · exact he _ hv

lemma prob_fibres (hU : U.Nonempty)
    (hS : ∀ a ∈ U, Nat.factorization a p ∈ S) : Prob S (prob p U) := by
  have hc := card_pos.mpr hU
  constructor
  · intro i _
    unfold prob
    positivity
  · have he := sum_fiberwise_of_maps_to (g := fun a => Nat.factorization a p)
      hS (fun _ => (1:ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at he
    unfold prob fibre
    simp only [div_eq_mul_inv, ← sum_mul, he]
    exact mul_inv_cancel₀ (by positivity)

lemma rect_split (u : Bool) (hp : p ∉ P)
    (hu : ∀ a ∈ U, Nat.factorization a p ∈ S) (hv : ∀ b ∈ V, Nat.factorization b p ∈ S) :
    rect u (insert p P) U V =
      ∑ i ∈ S, ∑ j ∈ S, entry u (1/p) i j * rect u P (fibre p U i) (fibre p V j) := by
  unfold rect
  rw [← sum_fiberwise_of_maps_to hu]
  apply sum_congr rfl
  intro i _
  simp only [fibre, mul_sum]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro a ha
  rw [← sum_fiberwise_of_maps_to hv]
  refine sum_congr rfl fun j _ => sum_congr rfl fun b hb => ?_
  rw [pairProd, prod_insert hp, (mem_filter.mp ha).2, (mem_filter.mp hb).2]
  rfl

lemma base_card (h : separate ∅ U) : U.card ≤ 1 := by
  exact card_le_one.mpr fun a ha b hb => h a ha b hb (by simp)

lemma scale_prob (p : ℕ) (hU : U.Nonempty) (i : ℕ) (d : ℝ) :
    ((fibre p U i).card:ℝ) ^ gamma d = (U.card:ℝ) ^ gamma d * prob p U i ^ gamma d := by
  have hc := card_pos.mpr hU
  rw [prob, Real.div_rpow (by positivity) (by positivity), mul_div_cancel₀ _ (by positivity)]

end Fluct.Gal
