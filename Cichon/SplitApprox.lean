import Cichon.NormalizationScaled
import Cichon.IntervalAmalgamation
namespace CichonR45
open Set

noncomputable def clampI (z : ℝ) : I :=
  ⟨max 0 (min 1 z), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
theorem continuous_clampI : Continuous clampI := by
  apply Continuous.subtype_mk
  change Continuous (fun z : ℝ => max 0 (min 1 z))
  fun_prop
theorem clampI_of_mem (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    (clampI z : ℝ) = z := by
  change max 0 (min 1 z) = z
  rw [min_eq_right hz.2,max_eq_right hz.1]
theorem clampI_coe (z : I) : clampI (z:ℝ) = z :=
  Subtype.ext (clampI_of_mem z z.property)
theorem clampI_error (z : ℝ) (x : I) :
    |(clampI z:ℝ)-(x:ℝ)| ≤ |z-(x:ℝ)| := by
  change |max 0 (min 1 z)-(x:ℝ)| ≤ |z-(x:ℝ)|
  have hx := x.property
  by_cases hz : z < 0
  · rw [min_eq_right (by linarith : z ≤ 1),max_eq_left hz.le,
      abs_of_nonpos (by linarith [hx.1]),abs_of_nonpos (by linarith [hx.1])]
    linarith
  · by_cases h1 : 1 < z
    · rw [min_eq_left h1.le,max_eq_right zero_le_one,
        abs_of_nonneg (by linarith [hx.2]),abs_of_nonneg (by linarith [hx.2])]
      linarith
    · rw [min_eq_right (le_of_not_gt h1),max_eq_right (le_of_not_gt hz)]

/-- The nonconstant scalar restricted to a parametrized subarc is nearly
the identity after normalization. No monotone subinterval of r is assumed. -/
theorem normalize_arc (r : C(I,ℝ)) (hnc : ∃ x y, r x ≠ r y)
    {η : ℝ} (hη : 0 < η) :
    ∃ (H : C(ℝ,ℝ)) (e : C(I,I)), Function.Injective e ∧
      (∀ z, H z ∈ Icc (0:ℝ) 1) ∧ ∀ t : I, |H (r (e t))-(t:ℝ)| < η := by
  let R : ℝ → ℝ := fun z => r (clampI z)
  have hR : Continuous R := r.continuous.comp continuous_clampI
  obtain ⟨x,y,hxy⟩ := hnc
  have hnR : ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, R x ≠ R y := by
    refine ⟨x,x.property,y,y.property,?_⟩
    dsimp [R]
    rwa [clampI_coe,clampI_coe]
  obtain ⟨a,b,ha,hab,hb,H,L,hH,hL,hbH,hbL,hHa,hHb,hLa,hLb,hmono,herr⟩ :=
    normalize_nonconstant R hR hnR hη
  let J := Icc a b
  let f : J → I := fun t => ⟨L t,hbL t⟩
  have hf : Continuous f := (hL.comp continuous_subtype_val).subtype_mk _
  have hfi : Function.Injective f := by
    intro t u he
    apply Subtype.ext
    apply hmono.injOn t.property u.property
    exact congrArg Subtype.val he
  have hfs : Function.Surjective f := by
    intro t
    have ht : (t:ℝ) ∈ Icc (L a) (L b) := by rw [hLa,hLb]; exact t.property
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hab.le hL.continuousOn ht
    exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  let E := (Equiv.ofBijective f ⟨hfi,hfs⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap
  let incl : J → I := fun t => ⟨t,⟨ha.trans t.property.1,t.property.2.trans hb⟩⟩
  have hi : Continuous incl := continuous_subtype_val.subtype_mk _
  have hii : Function.Injective incl := by
    intro t u he
    apply Subtype.ext
    exact congrArg (fun z : I => (z : ℝ)) he
  let e : C(I,I) := ⟨incl ∘ E.symm,hi.comp E.symm.continuous⟩
  refine ⟨⟨H,hH⟩,e,hii.comp E.symm.injective,hbH,?_⟩
  intro t
  let u := E.symm t
  have heq : L (u:ℝ) = (t:ℝ) := congrArg Subtype.val (E.apply_symm_apply t)
  have hr : R (u:ℝ) = r (e t) := by
    change r (clampI (u:ℝ)) = r (incl u)
    congr 1
    apply Subtype.ext
    exact clampI_of_mem _ (incl u).property
  have h := herr (u:ℝ) u.property
  rwa [hr,heq] at h

/-- Bounded Tietze extension repairs a nearly split map to an exactly
split map. This replaces orientation-dependent piecewise patching. -/
theorem split_repair (c j : C(I,I)) (hj : Function.Injective j)
    {η : ℝ} (hη : 0 < η) (hnear : ∀ t : I, |(c (j t):ℝ)-(t:ℝ)| ≤ η) :
    ∃ p : SplitMap I, (∀ t, p.val (j t) = t) ∧
      ∀ t, |(p.val t:ℝ)-(c t:ℝ)| ≤ η := by
  let d : C(I,ℝ) := ⟨fun t => (t:ℝ)-(c (j t):ℝ),
    continuous_subtype_val.sub (continuous_subtype_val.comp (c.continuous.comp j.continuous))⟩
  have hd : ∀ t, d t ∈ Icc (-η) η := by
    intro t
    have hh := abs_le.mp (hnear t)
    change -η ≤ (t:ℝ)-(c (j t):ℝ) ∧ (t:ℝ)-(c (j t):ℝ) ≤ η
    constructor <;> linarith [hh.1,hh.2]
  obtain ⟨D,hD,hDj⟩ := d.exists_extension_forall_mem_of_isClosedEmbedding hd
    ⟨0,by constructor <;> linarith⟩ (j.continuous.isClosedEmbedding hj)
  let p : C(I,I) := ⟨fun t => clampI ((c t:ℝ)+D t),
    continuous_clampI.comp ((continuous_subtype_val.comp c.continuous).add D.continuous)⟩
  have hp (t : I) : p (j t) = t := by
    have h := congrFun hDj t
    change D (j t) = (t:ℝ)-(c (j t):ℝ) at h
    change clampI ((c (j t):ℝ)+D (j t)) = t
    rw [h]
    have he : (c (j t):ℝ)+((t:ℝ)-(c (j t):ℝ)) = (t:ℝ) := by ring
    rw [he,clampI_coe]
  refine ⟨⟨p,⟨j,hp⟩⟩,hp,?_⟩
  intro t
  change |(clampI ((c t:ℝ)+D t):ℝ)-(c t:ℝ)| ≤ η
  apply (clampI_error _ (c t)).trans
  have he : (c t:ℝ)+D t-(c t:ℝ) = D t := by ring
  rw [he]
  exact abs_le.mpr (hD t)
#print axioms normalize_arc
#print axioms split_repair
end CichonR45
