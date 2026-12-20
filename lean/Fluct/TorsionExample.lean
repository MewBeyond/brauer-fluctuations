import Fluct.Boundary

open Module Polynomial

noncomputable section
namespace Fluct.Example

/-- An algebraic test of descent. No geometric realization is asserted. -/
def shear {A : Type} [AddCommGroup A] (a : A) : End ℤ (ℤ × A) :=
  (LinearMap.fst ℤ ℤ A).prod
    ((LinearMap.toSpanSingleton ℤ A a).coprod (LinearMap.id : End ℤ A))

def quotient {A : Type} [AddCommGroup A] (a : A) :
    Equivariant (shear a) (1 : End ℤ ℤ) where
  π := LinearMap.fst ℤ ℤ A
  onto x := ⟨(x,0),rfl⟩
  comm _ := rfl

variable {A : Type} [AddCommGroup A] {a : A}

def kernelEquiv (a : A) : LinearMap.ker (quotient a).π ≃ A where
  toFun x := x.val.2
  invFun y := ⟨(0,y),rfl⟩
  left_inv x := Subtype.ext (Prod.ext (LinearMap.mem_ker.mp x.property).symm rfl)
  right_inv _ := rfl

instance finiteKernel [Finite A] (a : A) : Finite (LinearMap.ker (quotient a).π) :=
  Finite.of_equiv _ (kernelEquiv a).symm

lemma shear_powers (a : A) (n : ℕ) (x : ℤ × A) :
    (shear a ^ n) x = (x.1, n • (x.1 • a) + x.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', End.mul_apply,ih]
    change (x.1, x.1 • a + (n • (x.1 • a) + x.2)) = _
    rw [← add_assoc,← succ_nsmul']

theorem descent_test (a : A) (n : ℕ) :
    (quotient a).coindex n = 1 ↔ n • a = 0 := by
  rw [Equivariant.coindex_eq,AddSubgroup.index_eq_one]
  constructor
  · intro he
    let y : fixed (1 : End ℤ ℤ) n := ⟨1,mem_fixed.mpr (by simp)⟩
    have h : y ∈ ((quotient a).recovered n).toAddSubgroup := he.symm ▸ AddSubgroup.mem_top y
    obtain ⟨x,hx⟩ := h
    have hh : x.val.1 = 1 := congrArg Subtype.val hx
    have hu := congrArg Prod.snd (mem_fixed.mp x.property)
    rw [shear_powers] at hu
    simpa [hh] using hu
  intro he
  refine top_unique (fun y _ => ?_)
  have hx : (y.val,0) ∈ fixed (shear a) n := by
    rw [mem_fixed,shear_powers]
    simp [smul_comm n (y.val:ℤ) a,he]
  exact ⟨⟨_,hx⟩,rfl⟩

lemma unit_pair : GoodPair (LinearMap.mul ℤ ℤ) 1 1 := by
  refine ⟨⟨?_,?_⟩,fun _ _ => rfl,⟨1,one_pos,pow_one _⟩,⟨1,one_pos,pow_one _⟩⟩
  · intro x hx
    simpa using hx 1
  intro y hy
  simpa using hy 1

lemma unit_disc (n : ℕ) : fixDisc (LinearMap.mul ℤ ℤ) 1 1 n = 1 := by
  rw [fixDisc,disc,idx,AddSubgroup.index_eq_one]
  refine top_unique (fun f _ => ?_)
  let u : fixed (1 : End ℤ ℤ) n := ⟨1,mem_fixed.mpr (by simp)⟩
  let x : fixed (1 : End ℤ ℤ) n := ⟨f u,mem_fixed.mpr (by simp)⟩
  refine ⟨x,LinearMap.ext (fun y => ?_)⟩
  have he : (y:ℤ) • u = y := Subtype.ext (mul_one _)
  change f u * y.val = f y
  rw [mul_comm,← smul_eq_mul,← map_smul,he]

def singleton : Fin 1 → AC := fun _ => 1

lemma unit_weil {q : ℕ} (hq : 2 ≤ q) : Weil q singleton := by
  refine ⟨hq,fun _ => by simp [singleton],X-C (q:ℤ),monic_X_sub_C _,natDegree_X_sub_C _,?_⟩
  simp [singleton]

variable [Finite A]

def sizes (a : A) (n : ℕ) :=
  ((quotient a).torsionCount n / (quotient a).coindex n)^2

lemma identity (a : A) (n : ℕ) :
    sizes a n * surfaceDisc (quotient a) (LinearMap.mul ℤ ℤ) n =
      (quotient a).torsionCount n ^ 2 := by
  rw [sizes,surface_determinant unit_pair,unit_disc,mul_one,← mul_pow,
    Nat.div_mul_cancel ((quotient a).coindex_dvd n)]

theorem model {q : ℕ} (hq : 2 ≤ q) (a : A) :
    SurfaceInputs q singleton 0 (quotient a) (LinearMap.mul ℤ ℤ) (sizes a) := by
  refine ⟨unit_weil hq,unit_pair.nd,unit_pair.inv,unit_pair.first,?_,?_,?_⟩
  · intro n _
    rw [fixed_rank _ ((quotient a).full n),
      show fixed (1 : End ℤ ℤ) n = ⊤ from top_unique fun y _ => mem_fixed.mpr (by simp),
      finrank_top,finrank_self]
    simp [multiplicity,singleton]
  · intro n _
    have h := congrArg (fun u => 0 < u) (identity a n)
    exact Nat.pos_of_mul_pos_right (h.mpr (pow_pos ((quotient a).count_pos n) _))
  intro n _
  have ht : special singleton n = 1 := by simp [special,singleton,skipNorm]
  rw [mul_zero, Real.rpow_zero,one_mul,ht,mul_one]
  exact_mod_cast identity a n

end Fluct.Example
