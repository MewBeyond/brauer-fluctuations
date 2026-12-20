import Fluct.LayerPair
import Fluct.RankBudget

open Finset Module

noncomputable section
namespace Fluct

variable {M : Type*} [AddCommGroup M] [IsAddTorsionFree M] [Module.Finite ℤ M]
  {F : End ℤ M} {n h m b : ℕ}

lemma layer_rank (F : End ℤ M) (hn : 0 < n) {S : Finset ℕ} (hs : S ⊆ n.divisors) :
    ∑ h ∈ S, blockRank F h = finrank ℤ (layer F n S) := by
  induction S using Finset.induction_on with
  | empty =>
    haveI := layer_empty F hn
    rw [sum_empty, finrank_eq_card_basis (Basis.empty (layer F n ∅) (R := ℤ) (ι := Fin 0))]
    simp
  | @insert h S hh ih =>
    obtain ⟨hd,hs'⟩ := insert_subset_iff.mp hs
    have he := (join_full F hd hh).rank
    rw [finrank_prod] at he
    rw [sum_insert hh, ih hs', ← he]
    rfl

theorem sum_ranks (F : End ℤ M) (hn : 0 < n) :
    ∑ h ∈ n.divisors, blockRank F h = finrank ℤ (fixed F n) := by
  rw [layer_rank F hn (Subset.refl _), layer_top]

omit [IsAddTorsionFree M] in
lemma block_rank_le (F : End ℤ M) (h : ℕ) : blockRank F h ≤ finrank ℤ M :=
  LinearMap.finrank_le_finrank_of_injective (block F h).subtype_injective

def active (F : End ℤ M) (m : ℕ) := m.divisors.filter (fun h => 0 < blockRank F h)

lemma block_divides (hh : 0 < h) (hr : 0 < blockRank F h) (he : F^m = 1) : h ∣ m := by
  by_contra ht
  have hz (x : block F h) : x = 0 := by
    have hy : (x:M) ∈ fixed F m := mem_fixed.mpr (by rw [he]; rfl)
    have hd := (mem_block.mp x.property).2 m ht
    rw [orbit_on hy] at hd
    exact Subtype.ext ((nsmul_right_inj hh.ne').mp (by simpa using hd))
  obtain ⟨x,y,hxy⟩ := finrank_pos_iff.mp hr
  exact hxy ((hz x).trans (hz y).symm)

lemma mem_active (hm : 0 < m) (he : F^m = 1) (hh : 0 < h) :
    h ∈ active F m ↔ 0 < blockRank F h := by
  exact ⟨fun hx => (mem_filter.mp hx).2,fun hr =>
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨block_divides hh hr he,hm.ne'⟩,hr⟩⟩

theorem rank_budget (hm : 0 < m) (hr : finrank ℤ M ≤ b) (F : End ℤ M) :
    RankBudget (active F m) b := by
  have hp : Positive (active F m) := fun _ hh => Nat.pos_of_mem_divisors (mem_filter.mp hh).1
  refine ⟨hp,?_⟩
  apply le_trans (sum_le_sum fun h hh => exact_rank (hp h hh) (mem_filter.mp hh).2)
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun h => 0 < blockRank F h) m.divisors) (fun _ _ _ => Nat.zero_le _))
  rw [sum_ranks F hm]
  exact (LinearMap.finrank_le_finrank_of_injective (fixed F m).subtype_injective).trans hr

end Fluct
