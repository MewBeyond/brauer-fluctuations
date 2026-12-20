import Fluct.PairProduct
import Fluct.Ramanujan

open Module Finset

noncomputable section
namespace Fluct

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {F : End ℤ M} {G : End ℤ N} {B : Pair M N} {h d n : ℕ} {x : M} {y : N}

def paired (B : Pair M N) (U : Submodule ℤ M) (V : Submodule ℤ N) : Pair U V :=
  pull B U.subtype V.subtype

def Invariant (B : Pair M N) (F : End ℤ M) (G : End ℤ N) : Prop :=
  ∀ x y, B (F x) (G y) = B x y

lemma Invariant.flip (hB : Invariant B F G) : Invariant B.flip G F := fun y x => hB x y

lemma Invariant.powers (hB : Invariant B F G) (m : ℕ) (x : M) (y : N) :
    B ((F^m) x) ((G^m) y) = B x y := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', End.mul_apply, pow_succ', End.mul_apply, hB, ih]

lemma Invariant.right_fixed (hB : Invariant B F G) (hy : y ∈ fixed G d)
    (n : ℕ) (x : M) : B (orbit F n d x) y = n • B x y := by
  have he (j : ℕ) : B ((F^(d*j)) x) y = B x y := by
    have e := hB.powers (d*j) x y
    rwa [mem_fixed.mp (fixed_mono (dvd_mul_right d j) hy)] at e
  simp only [orbit, LinearMap.sum_apply, ← pow_mul, map_sum, he, sum_const, card_range]

def Periodic (F : End ℤ M) : Prop := ∃ m : ℕ, 0 < m ∧ F^m = 1

lemma Periodic.trivializes (hf : Periodic F) : ∃ m : ℕ, 0 < m ∧ ∀ x, x ∈ fixed F m := by
  obtain ⟨m,hm,he⟩ := hf
  exact ⟨m,hm,fun x => mem_fixed.mpr (by rw [he]; rfl)⟩

lemma Invariant.right_test (hB : Invariant B F G) (hp : Periodic F)
    (hy : y ∈ fixed G n) (ht : ∀ x ∈ fixed F n, B x y = 0) (x : M) : B x y = 0 := by
  obtain ⟨m,hm,he⟩ := hp.trivializes
  apply (nsmul_right_inj hm.ne').mp
  rw [← hB.right_fixed hy, ht _ (orbit_fixed (he x) n), smul_zero]

lemma fixed_nondeg (hB : Invariant B F G) (hf : Periodic F) (hg : Periodic G)
    (h : Nondeg B) (n : ℕ) : Nondeg (paired B (fixed F n) (fixed G n)) := by
  constructor
  · intro x hx
    apply Subtype.ext
    exact h.left x (hB.flip.right_test hg x.property (fun y hy => hx ⟨y,hy⟩))
  · intro y hy
    apply Subtype.ext
    exact h.right y (hB.right_test hf y.property (fun x hx => hy ⟨x,hx⟩))

lemma Invariant.distinct (hB : Invariant B F G) (hh : 0 < h)
    (hx : x ∈ block F h) (hy : y ∈ fixed G d) (hne : ¬ h ∣ d) : B x y = 0 := by
  apply (nsmul_right_inj hh.ne').mp
  rw [← hB.right_fixed hy, (mem_block.mp hx).2 d hne, map_zero, smul_zero]
  rfl

lemma block_orthogonal (hB : Invariant B F G) (hh : 0 < h) (hd : 0 < d)
    (hx : x ∈ block F h) (hy : y ∈ block G d) (hne : h ≠ d) : B x y = 0 := by
  by_cases ht : h ∣ d
  · exact hB.flip.distinct hd hy (block_le hx) (fun hu => hne (Nat.dvd_antisymm ht hu))
  · exact hB.distinct hh hx (block_le hy) ht

lemma proj_orthogonal [IsAddTorsionFree N]
    (hB : Invariant B F G) (hn : 0 < n) (hh : 0 < h) (hx : x ∈ block F h)
    (hy : y ∈ fixed G n) (hz : proj G n h y = 0) : B x y = 0 := by
  apply (nsmul_right_inj hn.ne').mp
  rw [← map_nsmul, ← proj_decompose hn hy, map_sum, smul_zero]
  apply sum_eq_zero
  intro d hd
  by_cases he : h = d
  · subst d; rw [hz, map_zero]
  · have hp := Nat.pos_of_mem_divisors hd
    exact block_orthogonal hB hh hp hx (proj_range hn hy hp) he

end Fluct
