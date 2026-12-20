import Fluct.Flat
import Fluct.SingleLog
import Fluct.Elliptic

open Module

noncomputable section
namespace Fluct

variable {G M : Type*} [AddCommGroup G] [AddCommGroup M]
  {F : End ℤ G} {H : End ℤ M} {b q : ℕ} {z : Fin b → AC}
  {d : Equivariant F H} {P : Pair M M} {B : ℕ → ℕ}

variable [IsAddTorsionFree M] [Module.Finite ℤ M] [Finite (LinearMap.ker d.π)]

theorem surface_exponent {a : ℝ} (s : SurfaceInputs q z a d P B) : 0 ≤ a := by
  exact exponent_nonnegative s.polynomial (by exact_mod_cast (Nat.card_pos
    (α := LinearMap.ker d.π) : 1 ≤ d.kernelSize))
    (fun n _ => by exact_mod_cast s.good.fixed_pos n) s.law

theorem surface_zero (s : SurfaceInputs q z 0 d P B) :
    ZeroResults q z d.kernelSize (complexity q b 0 d.kernelSize)
      (surfaceError q 0 B (surfaceDisc d P)) := by
  apply zero_results s.polynomial
    (by exact_mod_cast (Nat.card_pos (α := LinearMap.ker d.π) : 1 ≤ d.kernelSize))
  intro n hn
  have hb : 1 ≤ (B n:ℝ) := by exact_mod_cast s.size n hn
  have hd : 1 ≤ (surfaceDisc d P n:ℝ) := by exact_mod_cast s.disc_pos n
  refine ⟨_,one_le_mul_of_one_le_of_one_le hb hd,?_,?_⟩
  · rw [surfaceError,mul_zero,sub_zero,abs_of_nonneg (logQ_nn s.polynomial.1 hb),
      logQ_mul _ (one_pos.trans_le hb) (one_pos.trans_le hd)]
  rw [s.formula n hn,mul_zero,Real.rpow_zero,one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (d.torsion_le n)) 2) (special_pos _ _).le

omit [Finite (LinearMap.ker d.π)] in
theorem degree_one_point [Subsingleton (LinearMap.ker d.π)]
    (s : SurfaceInputs q z (artinExponent 1 0) d P B) (he : b = 10) :
    ∀ n > 0, surfaceError q 0 B (surfaceDisc d P) n ≤ 10*logQ q 2 := by
  norm_num [artinExponent] at s
  have hh := (surface_zero s).sharp
  have hu : d.kernelSize = 1 := Nat.card_unique
  simpa [he,hu,logQ] using hh

lemma combined_upper {B J P T Z : ℝ} (hp : 1 ≤ P) (ht : 1 ≤ T)
    (hj : 0 < J) (hz : 0 ≤ Z) (hr : 1 ≤ J * P) (hu : B*J ≤ Z*T) :
    combined B J ≤ Z*(P*T)^2 := by
  have he : T ≤ (P*T)^2 :=
    (le_mul_of_one_le_left (zero_le_one.trans ht) hp).trans
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hp ht) (by decide))
  apply max_le (hu.trans (mul_le_mul_of_nonneg_left he hz))
  rw [div_le_iff₀ hj]
  apply le_of_mul_le_mul_right _ hj
  calc
    B * J ≤ Z*T := hu
    _ ≤ Z*T * ((J*P)^2*T) := le_mul_of_one_le_right
      (mul_nonneg hz (zero_le_one.trans ht)) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) ht)
    _ = Z * (P*T)^2 * J * J := by ring

variable {X Y : Tower} {f n : ℕ} {γ : Fin (2*f) → ℂ} {T : Fibres X}
  {Q : RealPair X.lattice Y.lattice} {Reg : ℕ → ℝ} {χ : ℝ}

theorem abelian_exponent (s : BSDInputs q z γ χ T Q B Reg) : 0 ≤ bsdExponent χ f := by
  obtain ⟨p,hi⟩ := s.heights.lift
  have hp := s.heights.good hi s.period s.dualPeriod
  exact exponent_nonnegative s.polynomial
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast T.size_pos) (torsion_pos X Y))
    (fun n _ => by exact_mod_cast hp.fixed_pos n) (fun _ hn => abelian_special s hi hn)

theorem regulator_lower (s : BSDInputs q z γ χ T Q B Reg) (hn : 0 < n) :
    1 ≤ normalizedReg q X Reg n * T.size := by
  obtain ⟨p,hi⟩ := s.heights.lift
  have hp := s.heights.good hi s.period s.dualPeriod
  have he := regulator_comparison s.polynomial.1 s.lang s.dualLang hp hi s.bases hn
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (T.embed_index n).2)
    (regulator_log s hi hn).1.le)
  rw [he]
  exact_mod_cast Nat.mul_pos (Nat.mul_pos (X.coindex_bound s.lang hn).1
    (Y.coindex_bound s.dualLang hn).1) (hp.fixed_pos n)

theorem abelian_zero (s : BSDInputs q z γ χ T Q B Reg) (ha : bsdExponent χ f = 0) :
    ZeroResults q z (T.size * (torsionProduct X Y:ℝ)) (abelianComplexity q b 0 T Y)
      (abelianError q 0 X B Reg) := by
  have hp : 1 ≤ (T.size:ℝ) := by exact_mod_cast T.size_pos
  have ht := torsion_pos X Y
  apply zero_results s.polynomial (one_le_mul_of_one_le_of_one_le hp ht)
  intro n hn
  obtain ⟨p,hi⟩ := s.heights.lift
  have hb : 1 ≤ (B n:ℝ) := by exact_mod_cast s.size n hn
  have hj := (regulator_log s hi hn).1
  refine ⟨_,combined_ge hb hj,combined_log s.polynomial.1 hb hj,
    combined_upper hp ht hj (special_pos z n).le (regulator_lower s hn) ?_⟩
  rw [bsd_cancellation s hn,ha,mul_zero,Real.rpow_zero,one_mul]
  have hh : (X.fixedTorsion n:ℝ)*Y.fixedTorsion n ≤ torsionProduct X Y := by
    exact_mod_cast Nat.mul_le_mul (X.fixed_le n) (Y.fixed_le n)
  exact (div_le_self (mul_nonneg (special_pos _ _).le (by positivity))
    (by exact_mod_cast (T.tamagawa_bounds n).1)).trans (mul_le_mul_of_nonneg_left hh
      (special_pos _ _).le)

end Fluct
