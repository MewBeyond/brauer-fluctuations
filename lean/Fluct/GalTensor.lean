import Fluct.GalPartition
import Fluct.GalLarge

open Finset Real

noncomputable section
namespace Fluct.Gal

def primeCost (u : Bool) (L p : ℕ) : ℝ :=
  if p ≤ L then factor u (1/p) else exp (9 * L / ((p:ℝ)-1)^2)

lemma inv_range {p : ℕ} (hp : Nat.Prime p) : 0 < 1 / (p:ℝ) ∧ 1 / (p:ℝ) < 1 := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

lemma primeCost_pos (u : Bool) (L : ℕ) {p : ℕ} (hp : p.Prime) : 0 < primeCost u L p := by
  have ⟨h,hr⟩ := inv_range hp
  have := radius_pos h hr
  have hs := sub_pos.mpr hr
  unfold primeCost factor
  split
  · split <;> positivity
  · positivity

lemma local_bound (u : Bool) {L p : ℕ} (hl : 0 < L) (hp : Nat.Prime p)
    {S : Finset ℕ} {x y : ℕ → ℝ} (hx : Prob S x) (hy : Prob S y) :
    bilinear u (1/p) (1/L) S x y ≤ primeCost u L p := by
  have ⟨h,hr⟩ := inv_range hp
  unfold primeCost
  split
  · exact small_local _ h hr hx hy (by positivity)
  · have h1 : (1:ℝ) ≤ L := by exact_mod_cast hl
    refine (large_local u h hr hx hy (by positivity) (one_div_le_one_div_of_le one_pos h1
      |>.trans (by norm_num))).trans ?_
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    have he : radius (1/(p:ℝ)) = 2/((p:ℝ)-1) := by
      unfold radius
      have hv : 1-1/(p:ℝ) ≠ 0 := by linarith
      have hw : (p:ℝ)-1 ≠ 0 := by linarith
      field_simp
    rw [he, add_comm]
    apply le_trans _ (Real.add_one_le_exp _)
    apply le_of_eq
    have hw : (p:ℝ)-1 ≠ 0 := by linarith
    field_simp
    ring

lemma rect_step {P U V S : Finset ℕ} {p L : ℕ} (u : Bool) (hp : p ∉ P)
    (hpr : p.Prime) (hl : 0 < L) (hU : U.Nonempty) (hV : V.Nonempty)
    (hu : ∀ a ∈ U, Nat.factorization a p ∈ S) (hv : ∀ b ∈ V, Nat.factorization b p ∈ S)
    {D : ℝ} (hD : 0 ≤ D)
    (ih : ∀ i j, rect u P (fibre p U i) (fibre p V j) ≤
      ((fibre p U i).card:ℝ)^gamma (1/L) * ((fibre p V j).card:ℝ)^gamma (1/L) * D) :
    rect u (insert p P) U V ≤
      (U.card:ℝ)^gamma (1/L) * (V.card:ℝ)^gamma (1/L) * (primeCost u L p * D) := by
  have h := local_bound u hl hpr (prob_fibres hU hu) (prob_fibres hV hv)
  obtain ⟨hr,hr1⟩ := inv_range hpr
  rw [rect_split u hp hu hv]
  let A := (U.card:ℝ)^gamma (1/L) * (V.card:ℝ)^gamma (1/L)
  have ha : 0 ≤ A := by unfold A; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hD) ha)
  unfold bilinear
  simp only [sum_mul, mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply (mul_le_mul_of_nonneg_left (ih i j) (entry_nn u hr hr1 i j)).trans
  rw [scale_prob p hU, scale_prob p hV]
  unfold A
  exact le_of_eq (by ring)

theorem rectangular (u : Bool) {L : ℕ} (hl : 0 < L)
    {P U V : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hu : separate P U) (hv : separate P V) :
    rect u P U V ≤ (U.card:ℝ)^gamma (1/L) * (V.card:ℝ)^gamma (1/L) *
      ∏ p ∈ P, primeCost u L p := by
  induction P using Finset.induction_on generalizing U V with
  | empty =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp [rect]; positivity
    rcases V.eq_empty_or_nonempty with rfl | hV
    · simp [rect]; positivity
    have h1 := le_antisymm (base_card hu) (card_pos.mpr hU)
    have h2 := le_antisymm (base_card hv) (card_pos.mpr hV)
    simp [rect,pairProd,h1,h2]
  | @insert p P hp ih =>
    have hvp := hP p (mem_insert_self _ _)
    have hs (j) (hj : j ∈ P) := hP j (mem_insert_of_mem hj)
    have he := prod_nonneg (s := insert p P) (f := primeCost u L)
      (fun a ha => (primeCost_pos u L (hP a ha)).le)
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp only [rect, sum_empty]; positivity
    rcases V.eq_empty_or_nonempty with rfl | hV
    · simp only [rect, sum_empty, sum_const_zero]; positivity
    let S := (U ∪ V).image (fun a => Nat.factorization a p)
    rw [prod_insert hp]
    exact rect_step (S := S) u hp hvp hl hU hV
      (fun _ h => mem_image_of_mem _ (mem_union_left _ h))
      (fun _ h => mem_image_of_mem _ (mem_union_right _ h))
      (prod_nonneg (fun a ha => (primeCost_pos u L (hs a ha)).le))
      (fun i j => ih hs (split_separate hu i) (split_separate hv j))

end Fluct.Gal
