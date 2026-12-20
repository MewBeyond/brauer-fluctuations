import Fluct.Layers
import Fluct.Orthogonal
import Fluct.ExactRank

open Module Finset

noncomputable section
namespace Fluct

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {F : End ℤ M} {G : End ℤ N} {B : Pair M N}
  {h n : ℕ} {S : Finset ℕ}

def fixDisc (B : Pair M N) (F : End ℤ M) (G : End ℤ N) (n : ℕ) :=
  disc (paired B (fixed F n) (fixed G n))

def blockDisc (B : Pair M N) (F : End ℤ M) (G : End ℤ N) (h : ℕ) :=
  disc (paired B (block F h) (block G h))

def layers (B : Pair M N) (F : End ℤ M) (G : End ℤ N) (n : ℕ) (S : Finset ℕ) :=
  paired B (layer F n S) (layer G n S)

structure GoodPair (B : Pair M N) (F : End ℤ M) (G : End ℤ N) : Prop where
  nd : Nondeg B
  inv : Invariant B F G
  first : Periodic F
  second : Periodic G

variable [IsAddTorsionFree M] [IsAddTorsionFree N]

lemma layer_orth (hi : Invariant B F G) (hh : h ∈ n.divisors) (hs : h ∉ S) :
    OrthSum (pull (layers B F G n (insert h S)) (joinLayer F S hh) (joinLayer G S hh))
      (paired B (block F h) (block G h)) (layers B F G n S) := by
  intro x u y v
  change B ((x:M) + u) ((y:N) + v) = B x y + B u v
  have hn := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hh).2
  have hp := Nat.pos_of_mem_divisors hh
  have h1 := proj_orthogonal hi hn hp x.property (layer_le v.property)
    ((mem_layer.mp v.property).2 _ hh hs)
  have h2 := proj_orthogonal (B := B.flip) hi.flip hn hp y.property (layer_le u.property)
    ((mem_layer.mp u.property).2 _ hh hs)
  change B u y = 0 at h2
  simp only [map_add, LinearMap.add_apply, h1, h2, add_zero, zero_add]

lemma layer_step (hi : Invariant B F G) (hh : h ∈ n.divisors) (hs : h ∉ S)
    (hd : Nondeg (layers B F G n (insert h S))) :
    Nondeg (paired B (block F h) (block G h)) ∧ Nondeg (layers B F G n S) :=
  (layer_orth hi hh hs).nondeg (hd.pull (join_full F hh hs) (join_full G hh hs))

omit [IsAddTorsionFree M] [IsAddTorsionFree N] in
lemma GoodPair.top (hb : GoodPair B F G) (n : ℕ) :
    Nondeg (layers B F G n n.divisors) := by
  rw [layers, layer_top, layer_top]
  exact fixed_nondeg hb.inv hb.first hb.second hb.nd n

omit [IsAddTorsionFree M] [IsAddTorsionFree N] in
lemma GoodPair.last (hb : GoodPair B F G) (hh : 0 < h) :
    Nondeg (layers B F G h (insert h (h.divisors.erase h))) := by
  rw [insert_erase (Nat.mem_divisors_self h hh.ne')]
  exact hb.top _

lemma GoodPair.exact (hb : GoodPair B F G) (hh : 0 < h) :
    Nondeg (paired B (block F h) (block G h)) :=
  (layer_step hb.inv (Nat.mem_divisors_self h hh.ne') (notMem_erase _ _) (hb.last hh)).1

variable [Module.Finite ℤ M] [Module.Finite ℤ N]

theorem layer_factor (hi : Invariant B F G) (hh : h ∈ n.divisors) (hs : h ∉ S)
    (hd : Nondeg (layers B F G n (insert h S))) :
    blockDisc B F G h * disc (layers B F G n S) =
    idx (joinLayer F S hh) * idx (joinLayer G S hh) * disc (layers B F G n (insert h S)) := by
  have hf := join_full F hh hs
  have hg := join_full G hh hs
  exact ((layer_orth hi hh hs).factor (hd.pull hf hg)).symm.trans (disc_pull hd hf hg)

lemma GoodPair.equal_rank (hb : GoodPair B F G) (hh : 0 < h) :
    blockRank F h = blockRank G h := (hb.exact hh).rank

lemma GoodPair.block_pos (hb : GoodPair B F G) (hh : 0 < h) :
    0 < blockDisc B F G h := disc_pos (hb.exact hh)

theorem block_determinant (hb : GoodPair B F G) (hh : 0 < h) :
    blockDisc B F G h ≤ h^(2 * blockRank F h) * fixDisc B F G h := by
  have hm := Nat.mem_divisors_self h hh.ne'
  have hk := (layer_step hb.inv hm (notMem_erase _ _) (hb.last hh)).2
  apply le_trans (Nat.le_mul_of_pos_right _ (disc_pos hk))
  rw [layer_factor hb.inv hm (notMem_erase _ _) (hb.last hh)]
  have he : disc (layers B F G h (insert h (h.divisors.erase h))) = fixDisc B F G h := by
    rw [insert_erase hm, layers, layer_top, layer_top]
    rfl
  rw [he, two_mul, pow_add]
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul (projection_index F hh)
    (show idx (joinLayer G (h.divisors.erase h) hm) ≤ h^blockRank F h by
      rw [hb.equal_rank hh]; exact projection_index G hh)

end Fluct
