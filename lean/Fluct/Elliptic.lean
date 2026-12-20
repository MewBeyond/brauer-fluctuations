import Fluct.Surface

open Module

noncomputable section
namespace Fluct

lemma artin_correction (pg irregularity pic : ℕ) (χ : ℤ)
    (he : χ = 1 - (irregularity:ℤ) + pg) :
    artinExponent χ pic = (pg:ℝ) - ((irregularity:ℝ)-pic) := by
  rw [artinExponent,he]
  push_cast
  ring

variable {U L : Type*} [AddCommGroup U] [AddCommGroup L]
  {F : End ℤ U} {H : End ℤ L} {d q b : ℕ} {z : Fin b → AC}
  {p : Equivariant F H} {P : Pair L L} {B : ℕ → ℕ}

lemma surface_complexity (p : Equivariant F H) [Subsingleton (LinearMap.ker p.π)]
    (q b : ℕ) (a : ℝ) :
    complexity q b a p.kernelSize = 2 + b + |a| := by
  have he : p.kernelSize = 1 := Nat.card_unique
  simp [complexity,he,logQ]

def ellComplexity (d : ℕ) := 13*(d:ℝ) - 1

lemma elliptic_size (p : Equivariant F H) [Subsingleton (LinearMap.ker p.π)]
    (q : ℕ) (hd : 0 < d) (he : b + 2 = 12*d) :
    complexity q b (artinExponent d 0) p.kernelSize = ellComplexity d := by
  have ht : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hu : (b:ℝ)+2 = 12*d := by exact_mod_cast he
  rw [surface_complexity, artinExponent, ellComplexity]
  push_cast
  rw [add_zero, abs_of_nonneg (sub_nonneg.mpr ht)]
  linarith

theorem trivial_torsion [IsAddTorsionFree L] [Module.Finite ℤ L]
    [Subsingleton (LinearMap.ker p.π)] {a : ℝ} (hbg : BiluGunHong)
    (s : SurfaceInputs q z a p P B) :
    Results (2+b+|a|) (surfaceError q a B (surfaceDisc p P)) := by
  rw [← surface_complexity p]
  exact surface hbg s

def ellError (q d : ℕ) (B D : ℕ → ℕ) := surfaceError q ((d:ℝ)-1) B D

variable [IsAddTorsionFree L] [Module.Finite ℤ L] [Subsingleton (LinearMap.ker p.π)]

theorem elliptic_mean (hd : 0 < d) (he : b + 2 = 12*d)
    (s : SurfaceInputs q z (artinExponent d 0) p P B) :
    MeanResults (ellComplexity d) (ellError q d B (surfaceDisc p P)) := by
  have h := surface_mean s
  rw [elliptic_size p q hd he] at h
  simpa [ellError, artinExponent] using h

theorem elliptic (hbg : BiluGunHong) (hd : 0 < d) (he : b + 2 = 12*d)
    (s : SurfaceInputs q z (artinExponent d 0) p P B) :
    Results (ellComplexity d) (ellError q d B (surfaceDisc p P)) := by
  have h := surface hbg s
  rw [elliptic_size p q hd he] at h
  simpa [ellError,artinExponent] using h

theorem degree_one (hbg : BiluGunHong)
    (s : SurfaceInputs q z (artinExponent 1 0) p P B) (he : b = 10) :
    Results 12 (surfaceError q 0 B (surfaceDisc p P)) := by
  have h := elliptic hbg (d := 1) (by decide) (by omega) s
  norm_num [ellComplexity, ellError] at h
  exact h

end Fluct
