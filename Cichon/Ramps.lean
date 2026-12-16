import Mathlib
namespace CichonR45
noncomputable def ramp (a b t : ℝ) : ℝ := max 0 (min 1 ((t-a)/(b-a)))
theorem ramp_mem (a b t : ℝ) : 0 ≤ ramp a b t ∧ ramp a b t ≤ 1 := by
  unfold ramp
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)
theorem ramp_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : ramp a b t = 0 := by
  have h : (t-a)/(b-a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold ramp
  apply max_eq_left
  exact le_trans (min_le_right _ _) h
theorem ramp_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : ramp a b t = 1 := by
  have hden : 0 < b-a := by linarith
  have h : 1 ≤ (t-a)/(b-a) := by
    apply (le_div_iff₀ hden).2
    linarith
  unfold ramp
  rw [min_eq_left h]
  norm_num
theorem continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  exact continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))
theorem strip_error {L U x y : ℝ} (hx₁ : L ≤ x) (hx₂ : x ≤ U)
    (hy₁ : L ≤ y) (hy₂ : y ≤ U) : |x-y| ≤ U-L := by
  apply abs_le.mpr
  constructor <;> linarith
end CichonR45
