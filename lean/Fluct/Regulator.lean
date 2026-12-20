import Fluct.Compare
import Fluct.DegreePair

open Module Real

noncomputable section
namespace Fluct

variable {X Y : Tower}

def fixedHeight (B : RealPair X.lattice Y.lattice) (n : ℕ) :
    RealPair (fixed X.F n) (fixed Y.F n) :=
  realPull B (fixed X.F n).subtype (fixed Y.F n).subtype

def arithmeticHeight (B : RealPair X.lattice Y.lattice) (n : ℕ) :
    RealPair (X.geom.recovered n) (Y.geom.recovered n) :=
  realPull (fixedHeight B n) (X.geom.inclusion n) (Y.geom.inclusion n)

/-- Regulator on free arithmetic bases in natural logarithmic units. -/
def Regulator (q : ℕ) (B : RealPair X.lattice Y.lattice) (Reg : ℕ → ℝ) : Prop :=
  ∀ n > 0, ∃ (u : Basis (Fin (X.arithmeticRank n)) ℤ (X.geom.recovered n))
    (v : Basis (Fin (X.arithmeticRank n)) ℤ (Y.geom.recovered n)),
      Reg n = |((n * log q) • realGram (arithmeticHeight B n) u v).det|

def normalizedReg (q : ℕ) (X : Tower) (Reg : ℕ → ℝ) (n : ℕ) :=
  Reg n / (n * log q) ^ X.arithmeticRank n

theorem regulator_comparison {q n : ℕ} {T : Fibres X} {B : RealPair X.lattice Y.lattice}
    {Reg : ℕ → ℝ} {P : Pair T.identityLattice Y.lattice}
    (hq : 2 ≤ q) (hx : X.Lang) (hy : Y.Lang) (hp : GoodPair P T.action Y.F)
    (hi : Realizes T B P) (hr : Regulator q B Reg) (hn : 0 < n) :
    normalizedReg q X Reg n * idx (T.embed n) =
      (X.geom.coindex n:ℝ) * Y.geom.coindex n * fixDisc P T.action Y.F n := by
  obtain ⟨u,v,hu⟩ := hr n hn
  have hl := log_q_pos hq
  rw [normalizedReg,hu,volume_scaled _ _ _ (by positivity)]
  have hnd := fixed_nondeg hp.inv hp.first hp.second hp.nd n
  exact determinant_comparison (fixedHeight B n) (T.embed_full n) (X.full hx hn)
    (Y.full hy hn) hnd (fun x y => hi x y) u v

end Fluct
