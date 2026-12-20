import Fluct.BSD

open Real Finset Filter Topology

noncomputable section
namespace Fluct.Standard

variable {b f n q : ℕ} {z : Fin b → AC} {γ : Fin (2*f) → ℂ}

def eulerPoly {r : ℕ} (α : Fin r → ℂ) (n : ℕ) (t : ℝ) :=
  ∏ i, (1 - (α i)^n * (t:ℂ))

def eulerL (q : ℕ) (z : Fin b → AC) (γ : Fin (2*f) → ℂ) (n : ℕ) (s : ℝ) : ℂ :=
  let t := (q:ℝ)^(-(n:ℝ)*s)
  eulerPoly (fun i => (q:ℂ)*incl (z i)) n t /
    (eulerPoly γ n t * eulerPoly γ n ((q:ℝ)^n*t))

lemma shift_eq (hq : 2 ≤ q) (n : ℕ) (s : ℝ) :
    central q n s = (q:ℝ)^n * (q:ℝ)^(-(n:ℝ)*s) := by
  rw [central,← Real.rpow_natCast,← Real.rpow_add (qpos hq)]
  congr 1
  ring

lemma euler_numerator (hq : 2 ≤ q) (z : Fin b → AC) (n : ℕ) (s : ℝ) :
    ‖eulerPoly (fun i => (q:ℂ)*incl (z i)) n ((q:ℝ)^(-(n:ℝ)*s))‖ = numerator q z n s := by
  rw [eulerPoly,norm_prod,numerator,shift_eq hq]
  apply prod_congr rfl
  intro i _
  rw [localNorm,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    mul_pow,mul_comm ((q:ℂ)^n),mul_assoc]

lemma euler_trace (γ : Fin (2*f) → ℂ) (n : ℕ) (t : ℝ) :
    ‖eulerPoly γ n t‖ = tracePoly γ n t := by
  rw [eulerPoly,norm_prod]
  rfl

theorem absL_eq (hq : 2 ≤ q) (z : Fin b → AC) (γ : Fin (2*f) → ℂ) (n : ℕ) (s : ℝ) :
    absL q z γ n s = ‖eulerL q z γ n s‖ := by
  have hp := qpos hq
  unfold eulerL
  dsimp only
  rw [norm_div,norm_mul,euler_numerator hq,euler_trace,euler_trace,
    absL,traceDenom,shift_eq hq, mul_div_cancel_left₀ _ (by positivity), mul_comm (tracePoly ..)]

variable {X Y : Tower} {χ : ℝ} {T : Fibres X} {Reg : ℕ → ℝ} {B : ℕ → ℕ}

def fullValue (q : ℕ) (z : Fin b → AC) (γ : Fin (2*f) → ℂ)
    (χ : ℝ) (T : Fibres X) (Y : Tower) (B : ℕ → ℕ) (Reg : ℕ → ℝ) : Prop :=
  ∀ n > 0, Tendsto
    (fun s => ‖eulerL q z γ n s / (↑(s-1):ℂ)^X.arithmeticRank n‖)
    (𝓝[≠] (1:ℝ))
    (𝓝 (((B n:ℝ) * Reg n / ((X.arithmeticTorsion n:ℝ) * Y.arithmeticTorsion n)) *
      (q:ℝ)^((n:ℝ)*χ) * T.tamagawa n))

theorem fullValue_iff (hq : 2 ≤ q) :
    fullValue q z γ χ T Y B Reg ↔ LeadingBSD q z γ χ T Y B Reg := by
  unfold fullValue LeadingBSD
  simp only [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,absL_eq hq]

end Fluct.Standard
