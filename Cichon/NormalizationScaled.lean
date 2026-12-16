import Cichon.Normalization
namespace CichonR45
open Set

theorem ramp_eq_ratio {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    ramp a b t = (t-a)/(b-a) := by
  have hd : 0 < b-a := sub_pos.mpr hab
  have h₀ : 0 ≤ (t-a)/(b-a) := div_nonneg (sub_nonneg.mpr ht.1) hd.le
  have h₁ : (t-a)/(b-a) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith [ht.2])
  unfold ramp
  rw [min_eq_right h₁, max_eq_right h₀]

theorem ramp_strictMonoOn {a b : ℝ} (hab : a < b) :
    StrictMonoOn (ramp a b) (Icc a b) := by
  intro x hx y hy hxy
  rw [ramp_eq_ratio hab hx, ramp_eq_ratio hab hy]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hxy a) (sub_pos.mpr hab)

/-- Normalization with a genuinely strictly increasing branch.
The extra affine ramp contributes at most one unit to the error. -/
theorem exists_strict_normalization (r : ℝ → ℝ) (hr : Continuous r)
    {a b : ℝ} (hab : a < b)
    (hpos : ∀ x ∈ Ioc a b, r a < r x) {η : ℝ} (hη : 0 < η) :
    ∃ H L : ℝ → ℝ, Continuous H ∧ Continuous L ∧
      (∀ x, H x ∈ Icc (0:ℝ) 1) ∧ (∀ x, L x ∈ Icc (0:ℝ) 1) ∧
      H (r a) = 0 ∧ H (r b) = 1 ∧ L a = 0 ∧ L b = 1 ∧
      StrictMonoOn L (Icc a b) ∧
      (∀ x ∈ Icc a b, |H (r x)-L x| < η) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/η)
  let n : ℕ := k+1
  have hn : 0 < (n:ℝ) := by dsimp [n]; positivity
  have hn1 : 0 < (n:ℝ)+1 := by linarith
  have hbig : 2 < η * ((n:ℝ)+1) := by
    have hh := (div_lt_iff₀ hη).mp hk
    dsimp [n]
    push_cast
    nlinarith
  obtain ⟨H,L,hH,hL,hmH,hmL,hbH,hbL,hHa,hLa,hs,he⟩ :=
    exists_ramp_sum r hr hpos n b hab le_rfl
  let H' : ℝ → ℝ := fun z => H z / (n:ℝ)
  let L' : ℝ → ℝ := fun z => (L z + ramp a b z) / ((n:ℝ)+1)
  have hH' (x : ℝ) : H' x ∈ Icc (0:ℝ) 1 := by
    change 0 ≤ H x / (n:ℝ) ∧ H x / (n:ℝ) ≤ 1
    exact ⟨div_nonneg (hbH x).1 hn.le, (div_le_iff₀ hn).mpr (by linarith [(hbH x).2])⟩
  have hL' (x : ℝ) : L' x ∈ Icc (0:ℝ) 1 := by
    change 0 ≤ (L x + ramp a b x) / ((n:ℝ)+1) ∧
      (L x + ramp a b x) / ((n:ℝ)+1) ≤ 1
    have hl := hbL x
    have hr := ramp_mem a b x
    exact ⟨div_nonneg (by linarith [hl.1,hr.1]) hn1.le,
      (div_le_iff₀ hn1).mpr (by linarith [hl.2,hr.2])⟩
  obtain ⟨hHb,hLb⟩ := hs b ⟨le_rfl,le_rfl⟩
  refine ⟨H', L', hH.div_const _, (hL.add (continuous_ramp a b)).div_const _,
    hH', hL', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [H']; rw [hHa,zero_div]
  · dsimp [H']; rw [hHb, div_self (ne_of_gt hn)]
  · dsimp [L']; rw [hLa,ramp_zero hab le_rfl,add_zero,zero_div]
  · dsimp [L']; rw [hLb,ramp_one hab le_rfl,div_self (ne_of_gt hn1)]
  · intro x hx y hy hxy
    exact div_lt_div_of_pos_right
      (add_lt_add_of_le_of_lt (hmL hxy.le) (ramp_strictMonoOn hab hx hy hxy)) hn1
  · intro x hx
    have h₁ := abs_le.mp (he x hx)
    have h₂ := hH' (r x)
    have h₃ := ramp_mem a b x
    have hid : (H' (r x)-L' x)*((n:ℝ)+1) =
        (H (r x)-L x)+(H' (r x)-ramp a b x) := by
      dsimp [H',L']
      field_simp [ne_of_gt hn,ne_of_gt hn1]
      <;> ring
    have hsmall : |H' (r x)-L' x| * ((n:ℝ)+1) ≤ 2 := by
      rw [← abs_of_pos hn1, ← abs_mul, hid]
      apply abs_le.mpr
      constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
    by_contra hnlt
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt hnlt) hn1.le
    linarith

/-- Pick the last minimizer of a continuous function before a larger value. -/
theorem exists_last_min (r : ℝ → ℝ) (hr : Continuous r)
    {u v : ℝ} (huv : u < v) (hrise : r u < r v) :
    ∃ a ∈ Icc u v, a < v ∧ ∀ x ∈ Ioc a v, r a < r x := by
  obtain ⟨z,hz,hmin⟩ := (isCompact_Icc : IsCompact (Icc u v)).exists_isMinOn
    ⟨u,le_rfl,huv.le⟩ hr.continuousOn
  let K : Set ℝ := {x | x ∈ Icc u v ∧ r x = r z}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_eq hr continuous_const)
  obtain ⟨a,ha,hgreat⟩ := hK.exists_isGreatest ⟨z,hz,rfl⟩
  have hamin : r a ≤ r u := by rw [ha.2]; exact hmin ⟨le_rfl,huv.le⟩
  have hav : a < v := by
    apply lt_of_le_of_ne ha.1.2
    intro heq
    rw [heq] at hamin
    linarith
  refine ⟨a,ha.1,hav,?_⟩
  intro x hx
  have hxu : x ∈ Icc u v := ⟨ha.1.1.trans hx.1.le,hx.2⟩
  have hle : r a ≤ r x := by rw [ha.2]; exact hmin hxu
  apply lt_of_le_of_ne hle
  intro heq
  have hxK : x ∈ K := ⟨hxu,heq.symm.trans ha.2⟩
  exact (not_le_of_gt hx.1) (hgreat hxK)

/-- Every nonconstant continuous interval function has a normalized
strict branch, including the decreasing orientation. -/
theorem normalize_nonconstant (r : ℝ → ℝ) (hr : Continuous r)
    (hnc : ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, r x ≠ r y)
    {η : ℝ} (hη : 0 < η) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ∃ H L : ℝ → ℝ, Continuous H ∧ Continuous L ∧
        (∀ x, H x ∈ Icc (0:ℝ) 1) ∧ (∀ x, L x ∈ Icc (0:ℝ) 1) ∧
        H (r a) = 0 ∧ H (r b) = 1 ∧ L a = 0 ∧ L b = 1 ∧
        StrictMonoOn L (Icc a b) ∧
        (∀ x ∈ Icc a b, |H (r x)-L x| < η) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hnc
  have hne : x ≠ y := by intro h; exact hxy (congrArg r h)
  let u := min x y
  let v := max x y
  have huv : u < v := min_lt_max.mpr hne
  have hu : 0 ≤ u := le_min hx.1 hy.1
  have hv : v ≤ 1 := max_le hx.2 hy.2
  have hrv : r u ≠ r v := by
    dsimp [u,v]
    rcases le_total x y with h|h
    · rwa [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h]; exact hxy.symm
  rcases lt_or_gt_of_ne hrv with h|h
  · obtain ⟨a,ha,hab,hpos⟩ := exists_last_min r hr huv h
    obtain ⟨H,L,hh,hl,hbH,hbL,hHa,hHb,hLa,hLb,hm,he⟩ :=
      exists_strict_normalization r hr hab hpos hη
    exact ⟨a,v,hu.trans ha.1,hab,hv,H,L,hh,hl,hbH,hbL,hHa,hHb,hLa,hLb,hm,he⟩
  · let r' := fun t => -r t
    have hr' : Continuous r' := hr.neg
    have h' : r' u < r' v := neg_lt_neg h
    obtain ⟨a,ha,hab,hpos⟩ := exists_last_min r' hr' huv h'
    obtain ⟨H,L,hh,hl,hbH,hbL,hHa,hHb,hLa,hLb,hm,he⟩ :=
      exists_strict_normalization r' hr' hab hpos hη
    exact ⟨a,v,hu.trans ha.1,hab,hv,fun z => H (-z),L,hh.comp continuous_neg,
      hl,fun z => hbH (-z),hbL,hHa,hHb,hLa,hLb,hm,he⟩

#print axioms normalize_nonconstant
end CichonR45
