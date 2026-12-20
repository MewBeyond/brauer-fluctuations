import Fluct.LatticeRanks

open Finset Module

noncomputable section
namespace Fluct

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [IsAddTorsionFree M] [IsAddTorsionFree N] [Module.Finite ℤ M] [Module.Finite ℤ N]
  {B : Pair M N} {F : End ℤ M} {G : End ℤ N} {n h m : ℕ} {S : Finset ℕ}

lemma empty_block (hb : GoodPair B F G) (hh : 0 < h) (hz : ¬0 < blockRank F h) :
    blockDisc B F G h = 1 := by
  have hv : ¬0 < blockRank G h := by rw [← hb.equal_rank hh]; exact hz
  haveI : Subsingleton (block F h) := not_nontrivial_iff_subsingleton.mp
    (fun hi => hz (finrank_pos_iff.mpr hi))
  haveI : Subsingleton (block G h) := not_nontrivial_iff_subsingleton.mp
    (fun hi => hv (finrank_pos_iff.mpr hi))
  exact disc_zero (hb.exact hh)

lemma layer_upper (hi : Invariant B F G) (hn : 0 < n) (hs : S ⊆ n.divisors)
    (hd : Nondeg (layers B F G n S)) :
    disc (layers B F G n S) ≤ ∏ h ∈ S, blockDisc B F G h := by
  induction S using Finset.induction_on with
  | empty =>
    haveI := layer_empty F hn
    haveI := layer_empty G hn
    rw [prod_empty, disc_zero hd]
  | @insert h S hh ih =>
    obtain ⟨hm,ht⟩ := insert_subset_iff.mp hs
    have hp := (layer_step hi hm hh hd).2
    have hi' := Nat.mul_pos (join_full F hm hh).pos (join_full G hm hh).pos
    apply le_trans (Nat.le_mul_of_pos_left _ hi')
    rw [← layer_factor hi hm hh hd, prod_insert hh]
    exact Nat.mul_le_mul_left _ (ih ht hp)

theorem fixed_determinant (hb : GoodPair B F G) (hn : 0 < n) :
    fixDisc B F G n ≤ ∏ h ∈ n.divisors, blockDisc B F G h := by
  have he := layer_upper hb.inv hn (Subset.refl _) (hb.top n)
  rw [layers, layer_top, layer_top] at he
  exact he

lemma GoodPair.fixed_pos (hb : GoodPair B F G) (n : ℕ) :
    0 < fixDisc B F G n :=
  disc_pos (fixed_nondeg hb.inv hb.first hb.second hb.nd n)

theorem active_determinant (hb : GoodPair B F G) (hm : 0 < m) (he : F^m = 1)
    (hn : 0 < n) : fixDisc B F G n ≤
      ∏ h ∈ (active F m).filter (· ∣ n), blockDisc B F G h := by
  apply le_trans (fixed_determinant hb hn)
  have hs : (active F m).filter (· ∣ n) ⊆ n.divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hn.ne'⟩
  apply le_of_eq
  symm
  apply Finset.prod_subset hs
  intro h hd hnot
  have hh := Nat.pos_of_mem_divisors hd
  exact empty_block hb hh fun hr => hnot (mem_filter.mpr
    ⟨(mem_active hm he hh).mpr hr,Nat.dvd_of_mem_divisors hd⟩)

end Fluct
