import Fluct.Series
import Fluct.FixedRank
import Fluct.Identities

open Module

noncomputable section
namespace Fluct

def artinExponent (χ : ℤ) (pic : ℕ) : ℝ := (χ:ℝ) - 1 + pic
def orders (B : ℕ → ℕ) (n : ℕ) := (B n:ℝ)
def surfaceError (q : ℕ) (a : ℝ) (B D : ℕ → ℕ) (n : ℕ) :=
  |logQ q (B n) - n*a| + logQ q (D n)

variable {G M : Type*} [AddCommGroup G] [AddCommGroup M]
  {F : End ℤ G} {H : End ℤ M} {b q : ℕ} {z : Fin b → AC} {a : ℝ}
  {d : Equivariant F H} {P : Pair M M} {B : ℕ → ℕ}

def surfaceDisc (d : Equivariant F H) (P : Pair M M) (n : ℕ) : ℕ :=
  disc (pull (paired P (fixed H n) (fixed H n)) (d.inclusion n) (d.inclusion n))

def ArtinTate (q : ℕ) {b : ℕ} (z : Fin b → AC) (a : ℝ)
    (d : Equivariant F H) (P : Pair M M) (B : ℕ → ℕ) : Prop :=
  ∀ n > 0, (B n:ℝ) * surfaceDisc d P n =
    (q:ℝ)^((n:ℝ)*a) * (d.torsionCount n:ℝ)^2 * special z n

structure SurfaceInputs (q : ℕ) {b : ℕ} (z : Fin b → AC) (a : ℝ)
    (d : Equivariant F H) (P : Pair M M) (B : ℕ → ℕ) : Prop where
  polynomial : Weil q z
  hodge : Nondeg P
  invariant : Invariant P H H
  periodic : Periodic H
  tate : ∀ n > 0, finrank ℤ (d.recovered n) = multiplicity z n
  size : ∀ n > 0, 0 < B n
  formula : ArtinTate q z a d P B

lemma SurfaceInputs.good (s : SurfaceInputs q z a d P B) : GoodPair P H H :=
  ⟨s.hodge,s.invariant,s.periodic,s.periodic⟩

variable [IsAddTorsionFree M] [Module.Finite ℤ M] [Finite (LinearMap.ker d.π)]

theorem surface_determinant (hp : GoodPair P H H) (d : Equivariant F H)
    [Finite (LinearMap.ker d.π)] (n : ℕ) :
    surfaceDisc d P n = (d.coindex n)^2 * fixDisc P H H n := by
  rw [surfaceDisc, disc_pull (fixed_nondeg hp.inv hp.first hp.second hp.nd n)
    (d.full n) (d.full n), sq]
  rfl

lemma SurfaceInputs.disc_pos (s : SurfaceInputs q z a d P B) (n : ℕ) :
    0 < surfaceDisc d P n := by
  rw [surface_determinant s.good]
  exact Nat.mul_pos (pow_pos (d.descent n).1 _) (s.good.fixed_pos n)

lemma SurfaceInputs.law (s : SurfaceInputs q z a d P B) (n : ℕ) (hn : 0 < n) :
    Law q z a d.kernelSize n (orders B n) (fixDisc P H H n) (orders (surfaceDisc d P) n) := by
  have hi : 1 ≤ (d.coindex n:ℝ) := by exact_mod_cast (d.descent n).1
  exact surface_law (by unfold orders; exact_mod_cast s.size n hn)
    (Nat.cast_pos.mpr (s.good.fixed_pos _)) hi (Nat.cast_le.mpr (d.descent n).2)
    (Nat.cast_le.mpr (d.torsion_le n)) (by unfold orders; exact_mod_cast surface_determinant s.good d n)
    (s.formula n hn)

theorem surface_control (s : SurfaceInputs q z a d P B) :
    ∃ D : Finset ℕ, Control q z (complexity q b a d.kernelSize) D
      (surfaceError q a B (surfaceDisc d P)) := by
  have he : surfaceError q a B (surfaceDisc d P) =
      error q a (orders B) (orders (surfaceDisc d P)) := by
    funext n
    rw [surfaceError, error, orders, orders, abs_of_nonneg (logQ_nn s.polynomial.1
      (show 1 ≤ (surfaceDisc d P n:ℝ) by exact_mod_cast s.disc_pos n))]
  rw [he]
  have hr := total_rank d s.periodic (fun n _ => d.full n) s.tate
  have hw : 1 ≤ (d.kernelSize:ℝ) := by exact_mod_cast (Nat.card_pos (α := LinearMap.ker d.π))
  exact control_of_law s.good hr s.polynomial hw le_rfl s.law

theorem surface_mean (s : SurfaceInputs q z a d P B) :
    MeanResults (complexity q b a d.kernelSize) (surfaceError q a B (surfaceDisc d P)) := by
  obtain ⟨_,hc⟩ := surface_control s
  exact hc.mean_results

theorem surface (hbg : BiluGunHong) (s : SurfaceInputs q z a d P B) :
    Results (complexity q b a d.kernelSize) (surfaceError q a B (surfaceDisc d P)) := by
  obtain ⟨_,hc⟩ := surface_control s
  exact hc.results hbg

end Fluct
