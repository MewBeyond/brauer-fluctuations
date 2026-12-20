import Fluct.Leading

open Finset Real Filter Topology

noncomputable section
namespace Fluct

def tracePoly {f : ℕ} (γ : Fin (2*f) → ℂ) (n : ℕ) (t : ℝ) :=
  ∏ i, localNorm (γ i ^ n) t

def traceDenom {f : ℕ} (q : ℕ) (γ : Fin (2*f) → ℂ) (n : ℕ) (s : ℝ) :=
  tracePoly γ n (central q n s) * tracePoly γ n (central q n s / (q:ℝ)^n)

def absL {b f : ℕ} (q : ℕ) (z : Fin b → AC) (γ : Fin (2*f) → ℂ) (n : ℕ) (s : ℝ) :=
  numerator q z n s / traceDenom q γ n s

variable {q f b n : ℕ} {γ : Fin (2*f) → ℂ} {z : Fin b → AC}

lemma inverse_local (w : ℂ) (hw : w ≠ 0) :
    localNorm w (1 / ‖w‖^2) = localNorm w 1 / ‖w‖ := by
  have hc : (starRingEnd ℂ) w ≠ 0 := by simpa using hw
  have he : w * ((↑((1:ℝ) / ‖w‖^2)):ℂ) = 1 / (starRingEnd ℂ) w := by
    rw [Complex.ofReal_div,Complex.ofReal_one,Complex.sq_norm,← Complex.mul_conj]
    field_simp
  have hk : 1 - 1 / (starRingEnd ℂ) w =
      (starRingEnd ℂ) ((w-1)/w) := by
    rw [map_div₀,map_sub,map_one,sub_div,div_self hc]
  rw [localNorm,he,hk,Complex.norm_conj,norm_div,norm_sub_rev,localNorm,Complex.ofReal_one,mul_one]

def TraceWeights (q : ℕ) (γ : Fin (2*f) → ℂ) : Prop := ∀ i, ‖γ i‖^2 = q

lemma norm_trace_prod (hγ : TraceWeights q γ) (n : ℕ) :
    ∏ i, ‖γ i ^ n‖ = (q:ℝ)^(n*f) := by
  have he : (∏ i, ‖γ i ^ n‖)^2 = ((q:ℝ)^(n*f))^2 := by
    rw [← Finset.prod_pow]
    have ht (i : Fin (2*f)) : ‖γ i ^ n‖^2 = (q:ℝ)^n := by
      rw [norm_pow,← pow_mul,mul_comm n,pow_mul,hγ i]
    simp only [ht, prod_const, card_univ,Fintype.card_fin,← pow_mul]
    ring_nf
  exact (sq_eq_sq₀ (prod_nonneg (fun i _ => norm_nonneg _)) (by positivity)).mp he

theorem trace_dual (hq : 2 ≤ q) (hγ : TraceWeights q γ) (n : ℕ) :
    tracePoly γ n (1 / (q:ℝ)^n) = tracePoly γ n 1 / (q:ℝ)^(n*f) := by
  rw [← norm_trace_prod hγ n, tracePoly, tracePoly, ← Finset.prod_div_distrib]
  apply prod_congr rfl
  intro i _
  have he : ‖γ i ^ n‖^2 = (q:ℝ)^n := by
    rw [norm_pow,← pow_mul,mul_comm n,pow_mul,hγ i]
  rw [← he]
  apply inverse_local
  intro hi
  have hp := pow_pos (qpos hq) n
  rw [← he,hi,norm_zero] at hp
  norm_num at hp

lemma trace_positive (hq : 2 ≤ q) (hγ : TraceWeights q γ) (hn : 0 < n) :
    0 < tracePoly γ n 1 := by
  apply prod_pos
  intro i _
  apply norm_pos_iff.mpr
  rw [Complex.ofReal_one,mul_one,sub_ne_zero]
  intro he
  have ht : 1 < (q:ℝ)^n :=
    one_lt_pow₀ (by exact_mod_cast (show 1 < q by omega)) hn.ne'
  rw [← hγ i,← pow_mul,mul_comm 2,pow_mul,← norm_pow,← he,norm_one,one_pow] at ht
  exact lt_irrefl _ ht

lemma trace_limit (γ : Fin (2*f) → ℂ) (n : ℕ) {g : ℝ → ℝ} {t : ℝ}
    (hg : Tendsto g (𝓝[≠] (1:ℝ)) (𝓝 t)) :
    Tendsto (fun s => tracePoly γ n (g s)) (𝓝[≠] (1:ℝ)) (𝓝 (tracePoly γ n t)) :=
  tendsto_finset_prod univ fun i _ => local_limit (γ i ^ n) hg

theorem denominator_limit (hq : 2 ≤ q) (hγ : TraceWeights q γ) (n : ℕ) :
    Tendsto (traceDenom q γ n) (𝓝[≠] (1:ℝ))
      (𝓝 (tracePoly γ n 1 ^ 2 / (q:ℝ)^(n*f))) := by
  have he := (trace_limit γ n (central_limit hq n)).mul
    (trace_limit γ n ((central_limit hq n).div_const ((q:ℝ)^n)))
  rw [trace_dual hq hγ n, ← mul_div_assoc, ← sq] at he
  exact he

theorem leading_limit (hq : 2 ≤ q) (hγ : TraceWeights q γ) (hn : 0 < n)
    (ht : 0 < tracePoly γ n 1) {r : ℕ} (hr : r = multiplicity z n) :
    Tendsto (fun s => absL q z γ n s / |s-1|^r)
      (𝓝[≠] (1:ℝ))
      (𝓝 ((n*log q)^r * special z n / (tracePoly γ n 1 ^ 2 / (q:ℝ)^(n*f)))) := by
  subst r
  have hp := qpos hq
  have he := (numerator_limit hq hn z).div (denominator_limit hq hγ n) (by positivity)
  convert he using 1
  funext s
  rw [absL, div_right_comm]
  rfl

end Fluct
