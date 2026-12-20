import Fluct.FixedRank

open Module

noncomputable section
namespace Fluct

/-- Points over the geometric constants, Lang–Néron classes, and their free quotient. -/
structure Tower where
  points : Type
  classes : Type
  lattice : Type
  [pGroup : AddCommGroup points]
  [cGroup : AddCommGroup classes]
  [lGroup : AddCommGroup lattice]
  [torsionFree : IsAddTorsionFree lattice]
  [finiteRank : Module.Finite ℤ lattice]
  fp : End ℤ points
  fc : End ℤ classes
  F : End ℤ lattice
  traceQuot : Equivariant fp fc
  freeQuot : Equivariant fc F
  [finiteTorsion : Finite (LinearMap.ker freeQuot.π)]

attribute [instance] Tower.pGroup Tower.cGroup Tower.lGroup Tower.torsionFree Tower.finiteRank
  Tower.finiteTorsion

namespace Tower

variable (X : Tower)

def geom := X.freeQuot.comp X.traceQuot
def geometricTorsion := X.freeQuot.kernelSize
def fixedTorsion (n : ℕ) := X.freeQuot.torsionCount n
def tracePoints (n : ℕ) := X.traceQuot.torsionCount n
def arithmeticTorsion (n : ℕ) := X.geom.torsionCount n
def arithmeticRank (n : ℕ) := finrank ℤ (X.geom.recovered n)
def Lang : Prop := ∀ n > 0, Function.Surjective (X.traceQuot.shift n)

lemma geometric_pos : 0 < X.geometricTorsion := by
  exact Nat.card_pos (α := LinearMap.ker X.freeQuot.π)

lemma fixed_pos (n : ℕ) : 0 < X.fixedTorsion n := X.freeQuot.count_pos n

lemma fixed_le (n : ℕ) : X.fixedTorsion n ≤ X.geometricTorsion := X.freeQuot.torsion_le n

lemma arithmetic_count (hl : X.Lang) {n : ℕ} (hn : 0 < n) :
    X.arithmeticTorsion n = X.tracePoints n * X.fixedTorsion n :=
  X.freeQuot.count_product X.traceQuot n (hl n hn)

lemma full (hl : X.Lang) {n : ℕ} (hn : 0 < n) : Full (X.geom.inclusion n) :=
  X.freeQuot.trace_full X.traceQuot n (hl n hn)

lemma coindex_bound (hl : X.Lang) {n : ℕ} (hn : 0 < n) :
    0 < X.geom.coindex n ∧ X.geom.coindex n ≤ X.fixedTorsion n := by
  rw [geom, X.freeQuot.trace_coindex X.traceQuot n (hl n hn)]
  exact X.freeQuot.descent _

lemma rank_bound {b : ℕ} {z : Fin b → AC} (hl : X.Lang) (hp : Periodic X.F)
    (hr : ∀ n > 0, X.arithmeticRank n = multiplicity z n) :
    finrank ℤ X.lattice ≤ b := total_rank X.geom hp (fun _ hn => X.full hl hn) hr

lemma arithmetic_kernel_finite (hl : X.Lang) {n : ℕ} (hn : 0 < n) (h : 0 < X.tracePoints n) :
    Finite (LinearMap.ker (X.geom.down n)) := by
  have he : 0 < X.arithmeticTorsion n := by
    rw [X.arithmetic_count hl hn]
    exact Nat.mul_pos h (X.fixed_pos n)
  exact (Nat.card_pos_iff.mp he).2

end Tower

/-- The product of geometric component groups with its Frobenius action. -/
structure Fibres (X : Tower) where
  group : Type
  [comm : AddCommGroup group]
  [finite : Finite group]
  σ : End ℤ group
  δ : X.points →ₗ[ℤ] group
  equivariant : ∀ x, δ (X.fp x) = σ (δ x)

attribute [instance] Fibres.comm Fibres.finite

variable {X : Tower}

def Fibres.size (T : Fibres X) := Nat.card T.group
def Fibres.tamagawa (T : Fibres X) (n : ℕ) := Nat.card (fixed T.σ n)

lemma Fibres.size_pos (T : Fibres X) : 0 < T.size := Nat.card_pos

lemma Fibres.tamagawa_bounds (T : Fibres X) (n : ℕ) :
    0 < T.tamagawa n ∧ T.tamagawa n ≤ T.size :=
  ⟨Nat.card_pos, Nat.card_le_card_of_injective _ (fixed T.σ n).subtype_injective⟩

end Fluct
