import Fluct.Abelian

open Module

noncomputable section
namespace Fluct

lemma tight_ratio {q : ℕ} {R D i e W : ℝ} (hq : 2 ≤ q)
    (hd : 0 < D) (hi : 1 ≤ i) (he : 1 ≤ e) (hiw : i ≤ W) (hew : e ≤ W)
    (hr : R * e = i * D) :
    0 < R ∧ |logQ q R - logQ q D| ≤ logQ q W := by
  have hp := one_pos.trans_le he
  have hu := one_pos.trans_le hi
  have hx : 0 < R := pos_of_mul_pos_left (by rw [hr]; positivity) hp.le
  have ht := congrArg (logQ q) hr
  rw [logQ_mul _ hx hp, logQ_mul _ hu hd] at ht
  exact ⟨hx,abs_le.mpr ⟨by linarith [logQ_mono hq hp hew,logQ_nn hq hi],
    by linarith [logQ_mono hq hu hiw,logQ_nn hq he]⟩⟩

variable {X Y : Tower} {q b f n : ℕ} {z : Fin b → AC} {γ : Fin (2*f) → ℂ}
  {χ : ℝ} {T : Fibres X} {Q : RealPair X.lattice Y.lattice}
  {B : ℕ → ℕ} {Reg : ℕ → ℝ}

theorem regulator_log (s : BSDInputs q z γ χ T Q B Reg)
    {P : Pair T.identityLattice Y.lattice} (hi : Realizes T Q P) (hn : 0 < n) :
    0 < normalizedReg q X Reg n ∧
    |logQ q (normalizedReg q X Reg n) - logQ q (fixDisc P T.action Y.F n)| ≤
      logQ q (T.size * (torsionProduct X Y:ℝ)) := by
  have hp := s.heights.good hi s.period s.dualPeriod
  have he := regulator_comparison s.polynomial.1 s.lang s.dualLang hp hi s.bases hn
  have hx := X.coindex_bound s.lang hn
  have hy := Y.coindex_bound s.dualLang hn
  have hu := T.embed_index n
  apply tight_ratio s.polynomial.1 (Nat.cast_pos.mpr (hp.fixed_pos _)) _ _ _ _ he
  · exact_mod_cast Nat.mul_pos hx.1 hy.1
  · exact_mod_cast hu.1
  · have hd : (X.geom.coindex n:ℝ)*Y.geom.coindex n ≤ (torsionProduct X Y:ℝ) := by
      exact_mod_cast Nat.mul_le_mul (hx.2.trans (X.fixed_le _)) (hy.2.trans (Y.fixed_le _))
    exact hd.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast T.size_pos))
  · exact (Nat.cast_le.mpr hu.2).trans (le_mul_of_one_le_right (by positivity) (torsion_pos X Y))

theorem arithmetic_torsion (s : BSDInputs q z γ χ T Q B Reg) (hn : 0 < n) :
    ∀ x : fixed X.fp n,
      X.geom.down n x = 0 ↔ ∃ k : ℕ, 0 < k ∧ k • x = 0 := by
  have ht : 0 < X.tracePoints n := Nat.cast_pos (α := ℝ) |>.mp
    (by rw [s.traceCount n hn]; exact trace_positive s.polynomial.1 s.traceWeights hn)
  haveI := X.arithmetic_kernel_finite s.lang hn ht
  exact Equivariant.kernel_torsion (X.geom.down n)

end Fluct
