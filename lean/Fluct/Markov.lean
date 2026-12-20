import Fluct.Energy
import Mathlib.Data.Set.Card

open Real Finset

noncomputable section
namespace Fluct

def bad (C : ℝ) (E : ℕ → ℝ) (ε : ℝ) : Set ℕ :=
  {n | 0 < n ∧ ε*n*C < E n}

def dyadic (C : ℝ) (E : ℕ → ℝ) (ε M : ℝ) : Set ℕ :=
  {n | n ∈ bad C E ε ∧ M < n ∧ (n:ℝ) ≤ 2*M}

def CountAtMost (A : Set ℕ) (L : ℝ) : Prop := A.Finite ∧ (A.ncard:ℝ) ≤ L

lemma count_transfer {A : Set ℕ} {L : ℝ}
    (h : ∀ S : Finset ℕ, ↑S ⊆ A → (S.card:ℝ) ≤ L) : CountAtMost A L := by
  have hf : A.Finite := by
    by_contra hi
    obtain ⟨S,hS,he⟩ := Set.Infinite.exists_subset_card_eq hi (⌊L⌋₊+1)
    have ht := h S hS
    rw [he, Nat.cast_add, Nat.cast_one] at ht
    exact (Nat.lt_floor_add_one L).not_ge ht
  exact ⟨hf,by rw [Set.ncard_eq_toFinset_card _ hf]; exact h _ hf.coe_toFinset.subset⟩

variable {b q : ℕ} {z : Fin b → AC} {C ε M : ℝ} {D : Finset ℕ} {E : ℕ → ℝ}

lemma mean_real (hc : Control q z C D E) (hm : 1 ≤ M) :
    ∑ n ∈ Icc 1 ⌊M⌋₊, E n ≤ 34 * M * C^2 := by
  apply (mean_bound hc (Nat.floor_pos.mpr hm)).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hm)) (by norm_num))
    (sq_nonneg _)

theorem dyadic_count (hc : Control q z C D E) (he : 0 < ε) (hm : 1 ≤ M) :
    CountAtMost (dyadic C E ε M) (68*C/ε) := by
  have hv := hc.pos
  have hu := one_pos.trans_le hm
  apply count_transfer
  intro S hs
  have ht : S ⊆ Icc 1 ⌊2*M⌋₊ := fun _ hn =>
    mem_Icc.mpr ⟨(hs hn).1.1, Nat.le_floor (hs hn).2.2⟩
  have hd (n : ℕ) (hn : n ∈ S) : ε*M*C ≤ E n :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hs hn).2.1.le he.le) hv.le).trans (hs hn).1.2.le
  have ha := ((sum_le_sum hd).trans (sum_le_sum_of_subset_of_nonneg ht
    (fun i _ _ => hc.nonneg i))).trans (mean_real hc (by linarith))
  rw [sum_const, nsmul_eq_mul] at ha
  rw [le_div_iff₀ he]
  apply le_of_mul_le_mul_right _ (mul_pos hu hv)
  linarith

theorem global_count (hbg : BiluGunHong) (hc : Control q z C D E) (he : 0 < ε) :
    CountAtMost (bad C E ε) (globalConstant * shape C / ε^2) := by
  apply count_transfer
  intro S hs
  have ht (n : ℕ) (hn : n ∈ S) : ε^2 ≤ scaled C E n ^ 2 := by
    obtain ⟨hp,hu⟩ := hs hn
    have hv := hc.pos
    apply pow_le_pow_left₀ he.le
    rw [scaled, le_div_iff₀ (by positivity), ← mul_assoc]
    exact hu.le
  have ha := (sum_le_sum ht).trans (finite_energy hbg hc S)
  rw [sum_const, nsmul_eq_mul] at ha
  exact (le_div_iff₀ (by positivity)).mpr ha

end Fluct
