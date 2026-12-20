import Fluct.Tower

open Module

noncomputable section
namespace Fluct.Fibres

variable {X : Tower} (T : Fibres X)

def identityLattice : Submodule ℤ X.lattice :=
  (LinearMap.ker T.δ).map X.geom.π

lemma mem_identity {x : X.lattice} :
    x ∈ T.identityLattice ↔ ∃ a : X.points, T.δ a = 0 ∧ X.geom.π a = x := by
  simp only [identityLattice, Submodule.mem_map,LinearMap.mem_ker]

lemma stable : ∀ x ∈ T.identityLattice, X.F x ∈ T.identityLattice := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := T.mem_identity.mp hx
  exact T.mem_identity.mpr ⟨X.fp a,by rw [T.equivariant,ha,map_zero],X.geom.comm _⟩

def action : End ℤ T.identityLattice := X.F.restrict T.stable

lemma action_pow (x : T.identityLattice) (n : ℕ) :
    (↑((T.action^n) x) : X.lattice) = (X.F^n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',End.mul_apply,pow_succ',End.mul_apply]
    exact congrArg X.F ih

lemma periodic (hp : Periodic X.F) : Periodic T.action := by
  obtain ⟨n,hn,he⟩ := hp
  refine ⟨n,hn,?_⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [action_pow,he]
  rfl

lemma identity_index :
    0 < idx T.identityLattice.subtype ∧ idx T.identityLattice.subtype ≤ T.size := by
  obtain ⟨f,hf⟩ := Module.projective_lifting_property X.geom.π
    (LinearMap.id (R := ℤ) (M := X.lattice)) X.geom.onto
  apply index_finite (T.δ.comp f).toAddMonoidHom
  intro x hx
  rw [Submodule.range_subtype]
  exact T.mem_identity.mpr ⟨f x,hx,DFunLike.congr_fun hf x⟩

lemma full : Full T.identityLattice.subtype :=
  ⟨T.identityLattice.subtype_injective,covers_of_idx T.identity_index.1⟩

def embed (n : ℕ) : fixed T.action n →ₗ[ℤ] fixed X.F n :=
  T.identityLattice.subtype.restrict fun x hx => mem_fixed.mpr
    ((T.action_pow x n).symm.trans (congrArg Subtype.val (mem_fixed.mp hx)))

lemma embed_range (n : ℕ) (y : fixed X.F n) :
    y ∈ LinearMap.range (T.embed n) ↔ (y:X.lattice) ∈ T.identityLattice := by
  constructor
  · rintro ⟨x,rfl⟩
    exact x.val.property
  · intro hy
    let x : T.identityLattice := ⟨y,hy⟩
    have hx : x ∈ fixed T.action n := mem_fixed.mpr (Subtype.ext
      ((T.action_pow x n).trans (mem_fixed.mp y.property)))
    exact ⟨⟨x,hx⟩,rfl⟩

theorem embed_index (n : ℕ) :
    0 < idx (T.embed n) ∧ idx (T.embed n) ≤ T.size := by
  let A := T.identityLattice.toAddSubgroup
  haveI : Finite (X.lattice ⧸ A) := by
    apply AddSubgroup.index_ne_zero_iff_finite.mp
    have h := T.identity_index.1
    rw [idx, Submodule.range_subtype] at h
    exact h.ne'
  have h := index_finite (f := T.embed n)
    ((QuotientAddGroup.mk' A).comp (fixed X.F n).subtype.toAddMonoidHom)
    (fun y hy => (T.embed_range n y).mpr ((QuotientAddGroup.eq_zero_iff _).mp hy))
  have he := T.identity_index.2
  rw [idx, Submodule.range_subtype, AddSubgroup.index_eq_card] at he
  exact ⟨h.1,h.2.trans he⟩

lemma embed_full (n : ℕ) : Full (T.embed n) :=
  ⟨fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun u : fixed X.F n => (u:X.lattice)) e)),
    covers_of_idx (T.embed_index n).1⟩

end Fluct.Fibres
