import Fluct.BSD
import Fluct.Series
import Fluct.Identities
import Fluct.Surface

open Module

noncomputable section
namespace Fluct

variable {X Y : Tower} {q b f n : ℕ} {z : Fin b → AC} {γ : Fin (2*f) → ℂ}
  {χ : ℝ} {T : Fibres X} {Q : RealPair X.lattice Y.lattice}
  {B : ℕ → ℕ} {Reg : ℕ → ℝ}

def torsionProduct (X Y : Tower) := X.geometricTorsion * Y.geometricTorsion
def abelianComplexity (q b : ℕ) (a : ℝ) (T : Fibres X) (Y : Tower) :=
  complexity q b a (T.size * (torsionProduct X Y:ℝ))

def abelianError (q : ℕ) (a : ℝ) (X : Tower) (B : ℕ → ℕ) (Reg : ℕ → ℝ) :=
  error q a (orders B) (normalizedReg q X Reg)

lemma torsion_pos (X Y : Tower) : 1 ≤ (torsionProduct X Y:ℝ) := by
  exact_mod_cast Nat.mul_pos X.geometric_pos Y.geometric_pos

theorem abelian_special (s : BSDInputs q z γ χ T Q B Reg) {P : Pair T.identityLattice Y.lattice}
    (hi : Realizes T Q P) (hn : 0 < n) :
    Law q z (bsdExponent χ f) (T.size * (torsionProduct X Y:ℝ)) n
      (orders B n) (fixDisc P T.action Y.F n) (normalizedReg q X Reg n) := by
  have hp := s.heights.good hi s.period s.dualPeriod
  have hd := regulator_comparison s.polynomial.1 s.lang s.dualLang hp hi s.bases hn
  have hx := X.coindex_bound s.lang hn
  have hy := Y.coindex_bound s.dualLang hn
  have he := T.embed_index n
  have hv := T.tamagawa_bounds n
  apply abelian_law (t := (X.fixedTorsion n:ℝ)*Y.fixedTorsion n)
    (i := (X.geom.coindex n:ℝ)*Y.geom.coindex n) (τ := T.tamagawa n) (e := idx (T.embed n))
    (by exact_mod_cast s.size n hn)
    (Nat.cast_pos.mpr (hp.fixed_pos n)) _ _ _ _ _ _ _ _ hd (bsd_cancellation s hn)
  · exact_mod_cast Nat.mul_pos (X.fixed_pos n) (Y.fixed_pos n)
  · exact_mod_cast Nat.mul_le_mul (X.fixed_le n) (Y.fixed_le n)
  · exact_mod_cast Nat.mul_pos hx.1 hy.1
  · exact_mod_cast Nat.mul_le_mul hx.2 hy.2
  · exact_mod_cast he.1
  · exact_mod_cast he.2
  · exact_mod_cast hv.1
  · exact_mod_cast hv.2

theorem abelian_control (s : BSDInputs q z γ χ T Q B Reg) :
    ∃ D : Finset ℕ, Control q z (abelianComplexity q b (bsdExponent χ f) T Y) D
      (abelianError q (bsdExponent χ f) X B Reg) := by
  obtain ⟨P,hi⟩ := s.heights.lift
  have hp := s.heights.good hi s.period s.dualPeriod
  have hr := X.rank_bound s.lang s.period s.rank
  have hl := (LinearMap.finrank_le_finrank_of_injective
    T.identityLattice.subtype_injective).trans hr
  exact control_of_law hp hl s.polynomial (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast T.size_pos : 1 ≤ (T.size:ℝ)) (torsion_pos X Y))
    le_rfl (fun _ hn => abelian_special s hi hn)

theorem abelian_mean (s : BSDInputs q z γ χ T Q B Reg) :
    MeanResults (abelianComplexity q b (bsdExponent χ f) T Y)
      (abelianError q (bsdExponent χ f) X B Reg) := by
  obtain ⟨_,hc⟩ := abelian_control s
  exact hc.mean_results

theorem abelian (hbg : BiluGunHong) (s : BSDInputs q z γ χ T Q B Reg) :
    Results (abelianComplexity q b (bsdExponent χ f) T Y)
      (abelianError q (bsdExponent χ f) X B Reg) := by
  obtain ⟨_,hc⟩ := abelian_control s
  exact hc.results hbg

end Fluct
