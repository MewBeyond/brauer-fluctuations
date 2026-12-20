import Fluct.Ramanujan
import Fluct.IndexBound

open Finset Module

noncomputable section
namespace Fluct

variable {M : Type*} [AddCommGroup M] {F : End ℤ M} {x : M} {n h : ℕ}
  {S T : Finset ℕ}

def layer (F : End ℤ M) (n : ℕ) (S : Finset ℕ) : Submodule ℤ M :=
  fixed F n ⊓ ⨅ d : ↥(n.divisors \ S), LinearMap.ker (proj F n d)

lemma mem_layer : x ∈ layer F n S ↔ x ∈ fixed F n ∧
    ∀ d ∈ n.divisors, d ∉ S → proj F n d x = 0 := by
  simp only [layer, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    Subtype.forall, mem_sdiff, and_imp]

lemma layer_le : layer F n S ≤ fixed F n := inf_le_left

lemma layer_mono (ht : S ⊆ T) : layer F n S ≤ layer F n T := by
  intro x hx
  obtain ⟨hv,hs⟩ := mem_layer.mp hx
  exact mem_layer.mpr ⟨hv,fun d hd h => hs d hd (fun hy => h (ht hy))⟩

lemma layer_top (F : End ℤ M) (n : ℕ) : layer F n n.divisors = fixed F n := by
  exact le_antisymm layer_le (fun _ hx => mem_layer.mpr ⟨hx,fun _ he h => (h he).elim⟩)

lemma layer_erase (hh : h ∈ n.divisors) : x ∈ layer F n (n.divisors.erase h) ↔
    x ∈ fixed F n ∧ proj F n h x = 0 := by
  rw [mem_layer]
  refine and_congr_right fun _ => ⟨fun he => he h hh (notMem_erase _ _), fun he d hd hn => ?_⟩
  by_cases e : d = h
  · exact e.symm ▸ he
  · exact (hn (mem_erase.mpr ⟨e,hd⟩)).elim

variable [IsAddTorsionFree M]

scoped instance torsionFree_submodule (S : Submodule ℤ M) : IsAddTorsionFree S :=
  Function.Injective.isAddTorsionFree S.subtype.toAddMonoidHom Subtype.val_injective

lemma layer_empty (F : End ℤ M) (hn : 0 < n) : Subsingleton (layer F n ∅) := by
  have he (x : layer F n ∅) : x = 0 := by
    apply Subtype.ext
    apply (nsmul_right_inj hn.ne').mp
    rw [← proj_decompose hn (layer_le x.property), Submodule.coe_zero, smul_zero]
    exact sum_eq_zero fun d hd => (mem_layer.mp x.property).2 d hd (notMem_empty _)
  exact ⟨fun x y => (he x).trans (he y).symm⟩

lemma block_in_layer (hh : h ∈ n.divisors) (hs : h ∈ S) : block F h ≤ layer F n S := by
  intro x hx
  have hn := fixed_mono (Nat.dvd_of_mem_divisors hh) (block_le hx)
  refine mem_layer.mpr ⟨hn,fun d hd ht => ?_⟩
  rw [proj_block hx (Nat.pos_of_mem_divisors hh) hn (Nat.pos_of_mem_divisors hd)]
  exact if_neg (fun e : h = d => ht (e ▸ hs))

def joinLayer (F : End ℤ M) (S : Finset ℕ) (hh : h ∈ n.divisors) :
    (block F h × layer F n S) →ₗ[ℤ] layer F n (insert h S) :=
  ((block F h).subtype.coprod (layer F n S).subtype).codRestrict _ fun u =>
    Submodule.add_mem _ (block_in_layer hh (mem_insert_self _ _) u.1.property)
      (layer_mono (subset_insert _ _) u.2.property)

lemma joinLayer_val (hh : h ∈ n.divisors) (u : block F h × layer F n S) :
    ↑(joinLayer F S hh u) = (u.1:M) + u.2 := rfl

def takeBlock (F : End ℤ M) (S : Finset ℕ) (hh : h ∈ n.divisors) :
    layer F n (insert h S) →ₗ[ℤ] block F h :=
  ((proj F n h).comp (layer F n (insert h S)).subtype).codRestrict _ fun x =>
    proj_range (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hh).2)
      (layer_le x.property) (Nat.pos_of_mem_divisors hh)

lemma take_join (hh : h ∈ n.divisors) (hs : h ∉ S) (u : block F h × layer F n S) :
    takeBlock F S hh (joinLayer F S hh u) = n • u.1 := by
  apply Subtype.ext
  change proj F n h (↑u.1 + ↑u.2) = n • (u.1:M)
  have he := fixed_mono (Nat.dvd_of_mem_divisors hh) (block_le u.1.property)
  have hp := Nat.pos_of_mem_divisors hh
  rw [map_add, proj_block u.1.property hp he hp, if_pos rfl,
    (mem_layer.mp u.2.property).2 _ hh hs, add_zero]

lemma join_range (hh : h ∈ n.divisors) (x : layer F n (insert h S)) (y : block F h)
    (hy : takeBlock F S hh x = n • y) : x ∈ LinearMap.range (joinLayer F S hh) := by
  have hx := mem_layer.mp x.property
  have ht := fixed_mono (Nat.dvd_of_mem_divisors hh) (block_le y.property)
  have hp := Nat.pos_of_mem_divisors hh
  have he : (x:M) - y ∈ layer F n S := by
    refine mem_layer.mpr ⟨Submodule.sub_mem _ hx.1 ht,fun d hd hds => ?_⟩
    rw [map_sub, proj_block y.property hp ht (Nat.pos_of_mem_divisors hd)]
    by_cases e : h = d
    · subst d
      rw [if_pos rfl, sub_eq_zero]
      exact congrArg Subtype.val hy
    · rw [if_neg e, sub_zero, hx.2 d hd (by simp [Ne.symm e,hds])]
  exact ⟨(y,⟨_,he⟩),Subtype.ext (by rw [joinLayer_val]; exact add_sub_cancel _ _)⟩

theorem join_full (F : End ℤ M) (hh : h ∈ n.divisors) (hs : h ∉ S) :
    Full (joinLayer F S hh) := by
  have hn := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hh).2
  constructor
  · intro u v he
    have ht := congrArg (takeBlock F S hh) he
    rw [take_join hh hs, take_join hh hs] at ht
    have h1 := (nsmul_right_inj hn.ne').mp ht
    have hu := congrArg Subtype.val he
    rw [joinLayer_val, joinLayer_val,h1] at hu
    exact Prod.ext h1 (Subtype.ext (add_left_cancel hu))
  · exact ⟨n,hn,fun x => join_range hh _ (takeBlock F S hh x) (map_nsmul _ _ _)⟩

theorem layer_index [Free ℤ M] [Module.Finite ℤ M] (F : End ℤ M)
    (S : Finset ℕ) (hh : h ∈ n.divisors) :
    idx (joinLayer F S hh) ≤ n ^ finrank ℤ (block F h) :=
  index_mod (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hh).2)
    (joinLayer F S hh) (takeBlock F S hh) (join_range hh)

theorem projection_index [Free ℤ M] [Module.Finite ℤ M] (F : End ℤ M) (hh : 0 < h) :
    idx (joinLayer F (h.divisors.erase h) (Nat.mem_divisors_self h hh.ne')) ≤
      h ^ finrank ℤ (block F h) :=
  layer_index _ _ _

end Fluct
