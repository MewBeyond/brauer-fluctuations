import Fluct.KernelSum
import Mathlib.Analysis.PSeries

open Finset Real

noncomputable section
namespace Fluct

def zetaTwo : ℝ := ∑' n : ℕ, 1 / (n : ℝ)^2

lemma zetaTwo_sum : HasSum (fun n : ℕ => 1 / (n:ℝ)^2) zetaTwo :=
  (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).hasSum

lemma zetaTwo_nn : 0 ≤ zetaTwo := tsum_nonneg (fun _ => by positivity)

def kernel (w : ℕ → ℝ) (h k : ℕ) : ℝ := w h * w k / (Nat.lcm h k:ℝ)^2

def gcdPair (h k : ℕ) : ℝ := (Nat.gcd h k:ℝ)^2 / (h * (k:ℝ))

lemma kernel_ordinary {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    kernel ordinary h k = gcdPair h k := by
  have hl := Nat.lcm_pos hh hk
  have he : (Nat.gcd h k : ℝ) * Nat.lcm h k = (h:ℝ)*k := by exact_mod_cast Nat.gcd_mul_lcm h k
  unfold kernel ordinary gcdPair
  rw [div_eq_div_iff (by positivity) (by positivity), ← sq, ← mul_pow, he]

lemma sum_lcm {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (w : ℕ → ℝ) :
    HasSum (fun n : ℕ =>
      ((if h ∣ n then w h else 0) * (if k ∣ n then w k else 0)) / (n:ℝ)^2)
      (zetaTwo * kernel w h k) := by
  have hl := Nat.lcm_pos hh hk
  have hi : Function.Injective (fun n => n * Nat.lcm h k) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_right hl e
  apply (hi.hasSum_iff ?_).mp
  · convert zetaTwo_sum.mul_right (kernel w h k) using 1
    funext n
    have hd := Nat.lcm_dvd_iff.mp (dvd_mul_left (Nat.lcm h k) n)
    simp only [Function.comp_apply, if_pos hd.1, if_pos hd.2, Nat.cast_mul, mul_pow, kernel]
    rw [div_mul_div_comm, one_mul]
  · intro n hn
    have he : ¬ (h ∣ n ∧ k ∣ n) := by
      intro he
      obtain ⟨i,hi⟩ := Nat.lcm_dvd_iff.mpr he
      exact hn ⟨i, (mul_comm _ _).trans hi.symm⟩
    by_cases hv : h ∣ n
    · simp [show ¬ k ∣ n from fun d => he ⟨hv,d⟩]
    · simp [hv]

theorem square_identity {H : Finset ℕ} (hp : Positive H) (w : ℕ → ℝ) :
    HasSum (fun n : ℕ => divSum H w n ^ 2)
      (zetaTwo * ∑ h ∈ H, ∑ k ∈ H, kernel w h k) := by
  have ht := hasSum_sum (s := H) (fun h hh =>
    hasSum_sum (s := H) (fun k hk => sum_lcm (hp h hh) (hp k hk) w))
  simp only [← Finset.mul_sum] at ht
  convert ht using 1
  funext n
  rw [divSum, mass, div_pow, sq, sum_mul_sum]
  simp only [div_eq_mul_inv, sum_mul]

theorem gcd_identity {H : Finset ℕ} (hp : Positive H) :
    ∑' n : ℕ, (divSum H ordinary n)^2 =
      zetaTwo * ∑ h ∈ H, ∑ k ∈ H, (Nat.gcd h k:ℝ)^2 / (h * (k:ℝ)) := by
  rw [(square_identity hp ordinary).tsum_eq]
  congr 1
  exact sum_congr rfl fun h hh => sum_congr rfl fun k hk => kernel_ordinary (hp h hh) (hp k hk)

lemma finite_square {H : Finset ℕ} (hp : Positive H) (w : ℕ → ℝ) (s : Finset ℕ) :
    ∑ n ∈ s, (divSum H w n)^2 ≤ zetaTwo * ∑ h ∈ H, ∑ k ∈ H, kernel w h k := by
  have e := square_identity hp w
  exact (e.summable.sum_le_tsum s (fun n _ => sq_nonneg _)).trans e.tsum_eq.le

end Fluct
