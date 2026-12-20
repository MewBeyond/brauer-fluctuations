import Fluct.TraceExample

open Module

noncomputable section
namespace Fluct.Example

abbrev extension : End ℤ (ℤ × Constant) :=
  (LinearMap.fst ℤ ℤ Constant).prod (double.comp (LinearMap.snd ℤ ℤ Constant))

def forget : Equivariant extension (1 : End ℤ ℤ) :=
  ⟨LinearMap.fst ℤ ℤ Constant,fun x => ⟨(x,0),rfl⟩,fun _ => rfl⟩

def same : Equivariant (1 : End ℤ ℤ) (1 : End ℤ ℤ) :=
  ⟨LinearMap.id,Function.surjective_id,fun _ => rfl⟩

instance sameKernel : Subsingleton (LinearMap.ker same.π) :=
  ⟨fun x y => Subtype.ext ((LinearMap.mem_ker.mp x.property).trans
    (LinearMap.mem_ker.mp y.property).symm)⟩

def tower : Tower where
  points := ℤ × Constant
  classes := ℤ
  lattice := ℤ
  fp := extension
  fc := 1
  F := 1
  traceQuot := forget
  freeQuot := same

def kernelConstant : LinearMap.ker forget.π ≃ Constant where
  toFun x := x.val.2
  invFun y := ⟨(0,y),rfl⟩
  left_inv x := Subtype.ext (Prod.ext (LinearMap.mem_ker.mp x.property).symm rfl)
  right_inv _ := rfl

lemma lift_pow (n : ℕ) (x : ℤ × Constant) : (extension^n) x = (x.1,(double^n) x.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',End.mul_apply,ih,pow_succ' double]
    rfl

lemma shift_constant (n : ℕ) (x : LinearMap.ker forget.π) :
    kernelConstant (forget.shift n x) = (double^n - 1) (kernelConstant x) := by
  change ((extension^n) x.val - x.val).2 = _
  rw [lift_pow]
  rfl

theorem lang : tower.Lang := by
  intro n hn
  change Function.Surjective (forget.shift n)
  intro y
  obtain ⟨u,hu⟩ := constant_surjective hn (kernelConstant y)
  refine ⟨kernelConstant.symm u,kernelConstant.injective ?_⟩
  rw [shift_constant,kernelConstant.apply_symm_apply,hu]

def constants_fixed (n : ℕ) : LinearMap.ker (forget.shift n) ≃ fixed double n :=
  kernelConstant.subtypeEquiv fun x => by
    rw [fixed,LinearMap.mem_ker,LinearMap.mem_ker,← shift_constant]
    have h0 : kernelConstant 0 = 0 := rfl
    rw [← h0,kernelConstant.apply_eq_iff_eq]

theorem trace_count {n : ℕ} (hn : 0 < n) : tower.tracePoints n = (2^n-1)^2 := by
  change forget.torsionCount n = _
  rw [forget.torsion_eq,Nat.card_congr (constants_fixed n),constant_card hn]

lemma no_torsion (n : ℕ) : tower.fixedTorsion n = 1 := by
  have hh : tower.geometricTorsion = 1 := Nat.card_unique (α := LinearMap.ker same.π)
  exact le_antisymm ((tower.fixed_le _).trans hh.le) (tower.fixed_pos n)

def coordinate (n : ℕ) : tower.geom.recovered n →ₗ[ℤ] ℤ :=
  (fixed tower.F n).subtype.comp (tower.geom.inclusion n)

def axis (n : ℕ) : tower.geom.recovered n ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofBijective (coordinate n) (by
    constructor
    · intro x y he
      exact Subtype.ext (Subtype.ext he)
    intro y
    have hy : (y,(0:Constant)) ∈ fixed extension n := by rw [mem_fixed,lift_pow]; simp
    let x : fixed tower.fp n := ⟨(y,(0:Constant)),hy⟩
    exact ⟨⟨tower.geom.down n x,x,rfl⟩,rfl⟩)

lemma rank_one (n : ℕ) : tower.arithmeticRank n = 1 :=
  (axis n).finrank_eq.trans (finrank_self ℤ)

def components : Fibres tower where
  group := ZMod 2
  σ := 1
  δ := (Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.fst ℤ ℤ Constant)
  equivariant _ := rfl

lemma tamagawa (n : ℕ) : components.tamagawa n = 2 := by
  have h : fixed (1 : End ℤ (ZMod 2)) n = ⊤ := top_unique fun x _ => mem_fixed.mpr (by simp)
  change Nat.card (fixed (1 : End ℤ (ZMod 2)) n) = 2
  rw [h,Nat.card_congr (Submodule.topEquiv (R := ℤ) (M := ZMod 2)).toEquiv,Nat.card_zmod]

end Fluct.Example
