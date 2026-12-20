import Fluct.SpecialValue

noncomputable section
namespace Fluct

variable {W B D J t i j e τ P : ℝ} {q b n : ℕ} {a : ℝ} {z : Fin b → AC}

lemma within_sq (hx : 1 ≤ i) (hw : i ≤ W) : within W (i^2) := by
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) (one_le_pow₀ (hx.trans hw)),?_⟩
  exact pow_le_pow_left₀ (zero_le_one.trans hx) hw _

lemma surface_law (hb : 1 ≤ B) (hd : 0 < D) (hi : 1 ≤ i) (hit : i ≤ t) (ht : t ≤ W)
    (he : J = i^2 * D) (hval : B * J = (q:ℝ)^((n:ℝ)*a) * t^2 * special z n) :
    Law q z a W n B D J := by
  have hip := one_pos.trans_le hi
  have htp := hip.trans_le hit
  refine ⟨hb,?_,(t/i)^2,?_,?_⟩
  · rw [he,mul_div_cancel_right₀ _ hd.ne']
    exact within_sq hi (hit.trans ht)
  · exact within_sq ((one_le_div hip).mpr hit) ((div_le_self htp.le hi).trans ht)
  · rw [he] at hval
    rw [div_pow, ← mul_div_assoc, eq_div_iff (by positivity)]
    linear_combination hval

lemma within_of_one (hw : 1 ≤ W) (hl : 1 ≤ i*W) (hu : i ≤ W) : within W i := by
  constructor
  · rw [sq, ← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hl hw
  · exact hu.trans (le_self_pow₀ hw (by decide))

lemma within_ratio (hw : 1 ≤ W) (hi : 1 ≤ i) (hiw : i ≤ W) (he : 1 ≤ e) (hew : e ≤ W) :
    within W (i/e) := by
  apply within_of_one hw
  · rw [div_mul_eq_mul_div, one_le_div (one_pos.trans_le he)]
    exact hew.trans (le_mul_of_one_le_left (zero_le_one.trans hw) hi)
  · exact (div_le_self (zero_le_one.trans hi) he).trans hiw

lemma within_correction (ht : 1 ≤ t) (htw : t ≤ W) (hi : 1 ≤ i) (hit : i ≤ t)
    (he : 1 ≤ e) (hp : e ≤ P) (hτ : 1 ≤ τ) (hτp : τ ≤ P) :
    within (P*W) (t*e/(τ*i)) := by
  have hv := ht.trans htw
  have hu := he.trans hp
  have hi' := zero_le_one.trans hi
  have he' := zero_le_one.trans he
  have hp' := zero_le_one.trans hu
  have hd := one_pos.trans_le (one_le_mul_of_one_le_of_one_le hτ hi)
  apply within_of_one (one_le_mul_of_one_le_of_one_le hu hv)
  · rw [div_mul_eq_mul_div, one_le_div hd]
    have hw := one_le_mul_of_one_le_of_one_le he hv
    calc
      τ*i ≤ P*t := mul_le_mul hτp hit hi' hp'
      _ ≤ P*t*(e*W) := le_mul_of_one_le_right (mul_nonneg hp' (zero_le_one.trans ht)) hw
      _ = t*e*(P*W) := by ring
  · apply le_trans (div_le_self (mul_nonneg (zero_le_one.trans ht) he')
      (one_le_mul_of_one_le_of_one_le hτ hi))
    rw [mul_comm t]
    exact mul_le_mul hp htw (zero_le_one.trans ht) hp'

lemma abelian_law (hb : 1 ≤ B) (hd : 0 < D) (ht : 1 ≤ t) (htw : t ≤ W)
    (hi : 1 ≤ i) (hit : i ≤ t) (he : 1 ≤ e) (hp : e ≤ P) (hτ : 1 ≤ τ) (hτp : τ ≤ P)
    (hreg : J * e = i * D) (hval : B*J = (q:ℝ)^((n:ℝ)*a) * special z n * t/τ) :
    Law q z a (P*W) n B D J := by
  have hv := ht.trans htw
  have hu := he.trans hp
  have hip := one_pos.trans_le hi
  have ht' := one_pos.trans_le hτ
  refine ⟨hb,?_,_,within_correction ht htw hi hit he hp hτ hτp,?_⟩
  · rw [(div_eq_div_iff hd.ne' (one_pos.trans_le he).ne').mpr hreg]
    exact within_ratio (one_le_mul_of_one_le_of_one_le hu hv) hi
      ((hit.trans htw).trans (le_mul_of_one_le_left (zero_le_one.trans hv) hu))
      he (hp.trans (le_mul_of_one_le_right (zero_le_one.trans hu) hv))
  · rw [eq_div_iff ht'.ne'] at hval
    rw [← mul_div_assoc, eq_div_iff (by positivity)]
    linear_combination e*hval - B*τ*hreg

end Fluct
