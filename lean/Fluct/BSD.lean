import Fluct.Regulator
import Fluct.Denominator

open Real Filter Topology Module

noncomputable section
namespace Fluct

def bsdExponent (χ : ℝ) (f : ℕ) := -χ + f
def lieEuler (dimension genus : ℕ) (degree : ℤ) : ℝ :=
  dimension * (1 - (genus:ℝ)) - degree

lemma bsd_degree (dimension genus : ℕ) (degree : ℤ) (f : ℕ) :
    bsdExponent (lieEuler dimension genus degree) f =
      degree + dimension * ((genus:ℝ)-1) + f := by unfold bsdExponent lieEuler; ring

variable {X Y : Tower} {f b q n : ℕ} {z : Fin b → AC} {γ : Fin (2*f) → ℂ}

/-- Absolute value of the full BSD leading coefficient, before trace and period cancellation. -/
def LeadingBSD (q : ℕ) {b f : ℕ} (z : Fin b → AC) (γ : Fin (2*f) → ℂ)
    (χ : ℝ) (T : Fibres X) (Y : Tower) (B : ℕ → ℕ) (Reg : ℕ → ℝ) : Prop :=
  ∀ n > 0, Tendsto (fun s => absL q z γ n s / |s-1|^X.arithmeticRank n)
    (𝓝[≠] (1:ℝ))
    (𝓝 (((B n:ℝ) * Reg n / ((X.arithmeticTorsion n:ℝ)*Y.arithmeticTorsion n)) *
      (q:ℝ)^((n:ℝ)*χ) * T.tamagawa n))

structure BSDInputs (q : ℕ) {b f : ℕ} (z : Fin b → AC) (γ : Fin (2*f) → ℂ)
    (χ : ℝ) (T : Fibres X) (Q : RealPair X.lattice Y.lattice)
    (B : ℕ → ℕ) (Reg : ℕ → ℝ) : Prop where
  polynomial : Weil q z
  traceWeights : TraceWeights q γ
  traceCount : ∀ n > 0, (X.tracePoints n:ℝ) = tracePoly γ n 1
  dualCount : ∀ n > 0, Y.tracePoints n = X.tracePoints n
  lang : X.Lang
  dualLang : Y.Lang
  period : Periodic X.F
  dualPeriod : Periodic Y.F
  heights : HeightInputs T Q
  bases : Regulator q Q Reg
  rank : ∀ n > 0, X.arithmeticRank n = multiplicity z n
  size : ∀ n > 0, 0 < B n
  leading : LeadingBSD q z γ χ T Y B Reg

lemma bsd_shift {χ : ℝ} (hq : 2 ≤ q) (n f : ℕ) :
    (q:ℝ)^((n:ℝ)*bsdExponent χ f) = (q:ℝ)^(n*f) / (q:ℝ)^((n:ℝ)*χ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_sub (qpos hq)]
  congr 1
  unfold bsdExponent
  push_cast
  ring

lemma cancel_factors {A t u s R r τ J B Z : ℝ}
    (ha : 0 < A) (ht : 0 < t) (hu : 0 < u) (hs : 0 < s)
    (hr : 0 < r) (hτ : 0 < τ)
    (h : s * Z / (A^2 / R) = B*J / ((A*t)*(A*u)) * r * τ) :
    B * (J / s) = R/r * Z * (t*u) / τ := by
  field_simp at h ⊢
  linarith

variable {χ : ℝ} {T : Fibres X} {Q : RealPair X.lattice Y.lattice} {B : ℕ → ℕ}
  {Reg : ℕ → ℝ}

theorem bsd_cancellation (s : BSDInputs q z γ χ T Q B Reg) (hn : 0 < n) :
    (B n:ℝ) * normalizedReg q X Reg n =
      (q:ℝ)^((n:ℝ)*bsdExponent χ f) * special z n *
      ((X.fixedTorsion n:ℝ) * Y.fixedTorsion n) / T.tamagawa n := by
  have hq := s.polynomial.1
  have ht := trace_positive hq s.traceWeights hn
  have h := tendsto_nhds_unique (leading_limit hq s.traceWeights hn ht (s.rank _ hn))
    (s.leading n hn)
  rw [X.arithmetic_count s.lang hn,Y.arithmetic_count s.dualLang hn,
    s.dualCount n hn,Nat.cast_mul,Nat.cast_mul,s.traceCount n hn] at h
  have hp := qpos hq
  have hl := log_q_pos hq
  rw [normalizedReg,bsd_shift hq]
  exact cancel_factors ht (Nat.cast_pos.mpr (X.fixed_pos _)) (Nat.cast_pos.mpr (Y.fixed_pos _))
    (by positivity) (by positivity) (Nat.cast_pos.mpr (T.tamagawa_bounds n).1) h

end Fluct
