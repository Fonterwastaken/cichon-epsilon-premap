import Cichon.Ramps

/-! R46: replace the finite strip certificate by an induction adding one
ramp at a time. This proves an analytic existence result, not just a
bound conditional on prechosen strips. CI verification is pending. -/
namespace CichonR45

theorem ramp_monotone {a b : ℝ} (hab : a < b) : Monotone (ramp a b) := by
  intro x y hxy
  unfold ramp
  apply max_le_max le_rfl
  apply min_le_min le_rfl
  exact div_le_div_of_nonneg_right (sub_le_sub_right hxy a) (by linarith)

/-- A positive tail has a uniform positive lower bound, while the
initial segment is small by continuity at the last minimum. -/
theorem exists_ramp_cut (r : ℝ → ℝ) (hr : Continuous r)
    {a b c : ℝ} (hac : a < c) (hcb : c ≤ b)
    (hpos : ∀ x ∈ Set.Ioc a b, r a < r x) :
    ∃ u α β : ℝ, a < u ∧ u < c ∧ r a < α ∧ α < β ∧
      (∀ x ∈ Set.Icc a u, r x ≤ α) ∧
      (∀ x ∈ Set.Icc c b, β ≤ r x) := by
  obtain ⟨μ, hμ, htail⟩ :=
    isCompact_Icc.exists_forall_le' (f := r) hr.continuousOn
      (fun x (hx : x ∈ Set.Icc c b) => hpos x ⟨lt_of_lt_of_le hac hx.1, hx.2⟩)
  let α := (2*r a + μ)/3
  let β := (r a + 2*μ)/3
  have haα : r a < α := by dsimp [α]; linarith
  have hαβ : α < β := by dsimp [α, β]; linarith
  have hβμ : β ≤ μ := by dsimp [β]; linarith
  obtain ⟨d, hd, hnear⟩ :=
    Metric.continuousAt_iff.mp (hr.continuousAt (x := a)) (α-r a) (by linarith)
  let u := a + min ((c-a)/2) (d/2)
  have hau : a < u := by
    dsimp [u]
    have : 0 < min ((c-a)/2) (d/2) := lt_min (by linarith) (by linarith)
    linarith
  have huc : u < c := by
    dsimp [u]
    linarith [min_le_left ((c-a)/2) (d/2)]
  refine ⟨u, α, β, hau, huc, haα, hαβ, ?_, ?_⟩
  · intro x hx
    have hxa : dist x a < d := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have h := hx.2
      dsimp [u] at h
      linarith [min_le_right ((c-a)/2) (d/2)]
    have h := hnear hxa
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  · intro x hx
    exact hβμ.trans (htail x hx)

/-- Unscaled normalization. Each new pair of ramps has an interval of
possible discrepancy disjoint from all earlier pairs. The error stays
at most one, regardless of n. -/
theorem exists_ramp_sum (r : ℝ → ℝ) (hr : Continuous r)
    {a b : ℝ} (hpos : ∀ x ∈ Set.Ioc a b, r a < r x) (n : ℕ) :
    ∀ c : ℝ, a < c → c ≤ b →
    ∃ H L : ℝ → ℝ, Continuous H ∧ Continuous L ∧ Monotone H ∧ Monotone L ∧
      (∀ x, 0 ≤ H x ∧ H x ≤ (n : ℝ)) ∧
      (∀ x, 0 ≤ L x ∧ L x ≤ (n : ℝ)) ∧
      H (r a) = 0 ∧ L a = 0 ∧
      (∀ x ∈ Set.Icc c b, H (r x) = (n : ℝ) ∧ L x = (n : ℝ)) ∧
      (∀ x ∈ Set.Icc a b, |H (r x) - L x| ≤ 1) := by
  induction n with
  | zero =>
    intro c hac hcb
    refine ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const,
      fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩
    all_goals simp
  | succ n ih =>
    intro c hac hcb
    obtain ⟨u, α, β, hau, huc, haα, hαβ, hinitial, htail⟩ :=
      exists_ramp_cut r hr hac hcb hpos
    obtain ⟨H, L, hH, hL, hmH, hmL, hbH, hbL, hHa, hLa, hs, he⟩ :=
      ih u hau (le_trans huc.le hcb)
    refine ⟨fun z => H z + ramp α β z, fun x => L x + ramp u c x,
      hH.add (continuous_ramp α β), hL.add (continuous_ramp u c),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      exact add_le_add (hmH hxy) (ramp_monotone hαβ hxy)
    · intro x y hxy
      exact add_le_add (hmL hxy) (ramp_monotone huc hxy)
    · intro x
      have hh := hbH x
      have hh' := ramp_mem α β x
      push_cast
      constructor <;> linarith [hh.1, hh.2, hh'.1, hh'.2]
    · intro x
      have hh := hbL x
      have hh' := ramp_mem u c x
      push_cast
      constructor <;> linarith [hh.1, hh.2, hh'.1, hh'.2]
    · change H (r a) + ramp α β (r a) = 0
      rw [hHa, ramp_zero hαβ haα.le, add_zero]
    · change L a + ramp u c a = 0
      rw [hLa, ramp_zero huc hau.le, add_zero]
    · intro x hx
      obtain ⟨hh, hl⟩ := hs x ⟨huc.le.trans hx.1, hx.2⟩
      change H (r x) + ramp α β (r x) = (↑(n+1) : ℝ) ∧
        L x + ramp u c x = (↑(n+1) : ℝ)
      rw [hh, hl, ramp_one hαβ (htail x hx), ramp_one huc hx.1]
      simp
    · intro x hx
      change |H (r x) + ramp α β (r x) - (L x + ramp u c x)| ≤ 1
      by_cases hxu : x ≤ u
      · rw [ramp_zero hαβ (hinitial x ⟨hx.1, hxu⟩),
          ramp_zero huc hxu, add_zero, add_zero]
        exact he x hx
      · obtain ⟨hh, hl⟩ := hs x ⟨le_of_not_ge hxu, hx.2⟩
        rw [hh, hl]
        have h₁ := ramp_mem α β (r x)
        have h₂ := ramp_mem u c x
        apply abs_le.mpr
        constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

#print axioms exists_ramp_sum
end CichonR45
