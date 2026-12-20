import Fluct.ShiftedEuler
import Fluct.GalTensor

open Real Finset

noncomputable section
namespace Fluct.Gal

variable {P : Finset ℕ} {L : ℕ}

theorem large_product (u : Bool) (hl : 2 ≤ L) (hs : ∀ p ∈ P, L < p) :
    ∏ p ∈ P, primeCost u L p ≤ exp 18 := by
  have hi : Set.InjOn (fun n : ℕ => n-1) P := by
    intro a ha b hb he
    have := hs a ha
    have := hs b hb
    dsimp at he
    omega
  have ht := power_tail (by norm_num : (0:ℝ) < 1) (by omega : 0 < L-1)
    (P.image (fun n => n-1)) (by
      intro n h
      obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      have := hs m hm
      omega)
  rw [sum_image hi, Nat.cast_sub (by omega), Nat.cast_one, rpow_one, div_one,
    show (1:ℝ)+1=2 by norm_num] at ht
  have hb : ∑ p ∈ P, 9 * L / ((p:ℝ)-1)^2 ≤ 18 := by
    calc
      _ = 9 * L * ∑ p ∈ P, 1 / (((p-1 : ℕ):ℝ)^(2:ℝ)) := by
        rw [mul_sum]
        refine sum_congr rfl fun p hp => ?_
        have := hs p hp
        rw [Nat.cast_sub (by omega), Nat.cast_one, Real.rpow_two]
        ring
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 9*L)).trans
        have hL : (2:ℝ) ≤ L := by exact_mod_cast hl
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        linarith
  rw [show (∏ p ∈ P, primeCost u L p) =
      ∏ p ∈ P, exp (9 * L / ((p:ℝ)-1)^2) by
        exact prod_congr rfl (fun p hp => if_neg (hs p hp).not_ge)]
  rw [← Real.exp_sum]
  exact exp_le_exp.mpr hb

def growth (u : Bool) (x : ℝ) := if u then √x else x^2

lemma growth_mono (u : Bool) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    growth u x ≤ growth u y := by
  unfold growth
  split
  · exact Real.sqrt_le_sqrt h
  · exact pow_le_pow_left₀ hx h _

lemma growth_mul (u : Bool) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    growth u (x*y) = growth u x * growth u y := by
  cases u <;> simp [growth,Real.sqrt_mul hx,mul_pow]

lemma small_factor {p : ℕ} (hp : p.Prime) (u : Bool) :
    factor u (1/p) ≤ growth u (eulerTerm 1 p)⁻¹ := by
  have ⟨h,hr⟩ := inv_range hp
  simp only [eulerTerm, Real.rpow_one]
  generalize 1/(p:ℝ) = r at *
  have hs : 0 < 1-r := by linarith
  cases u with
  | true =>
    change 1 + r * (1-r)/2 ≤ √((1-r)⁻¹)
    apply (show 1 + r*(1-r)/2 ≤ 1+r/2 by nlinarith).trans
    apply Real.le_sqrt_of_sq_le
    rw [le_inv_comm₀ (by positivity) hs]
    field_simp
    nlinarith [pow_pos h 3]
  | false =>
    change 1 + radius r ≤ ((1-r)⁻¹)^2
    unfold radius
    field_simp
    nlinarith

lemma growth_prod (u : Bool) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, growth u (eulerTerm 1 p)⁻¹) = growth u (∏ p ∈ P, eulerTerm 1 p)⁻¹ := by
  induction P using Finset.induction_on with
  | empty => cases u <;> simp [growth]
  | @insert p P hp ih =>
    have he := euler_pos (hP p (mem_insert_self _ _)) (by norm_num : (0:ℝ)<1)
    rw [prod_insert hp, prod_insert hp, ih (fun i hi => hP i (mem_insert_of_mem hi)),
      mul_inv, growth_mul u (inv_pos.mpr he).le]

theorem small_product (u : Bool) (hl : 2 ≤ L) (hP : ∀ p ∈ P, Nat.Prime p)
    (hs : ∀ p ∈ P, p ≤ L) :
    ∏ p ∈ P, primeCost u L p ≤ growth u (exp 4 * (1 + log L)) := by
  have he : 0 < ∏ p ∈ P, eulerTerm 1 p :=
    prod_pos (fun p hp => euler_pos (hP _ hp) one_pos)
  apply le_trans _ (growth_mono u (inv_pos.mpr he).le (mertens hl hP hs))
  rw [← growth_prod u P hP]
  apply prod_le_prod (fun p hp => (primeCost_pos u L (hP p hp)).le)
  intro p hp
  rw [primeCost, if_pos (hs _ hp)]
  exact small_factor (hP _ hp) u

end Fluct.Gal
