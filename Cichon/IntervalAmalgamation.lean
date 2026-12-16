import Cichon.Split
import Cichon.Target

/-! R46: explicit continuous common refinement in the fibre product.
Both projections have a right inverse supplied by the first/last quarter
of a four-piece path. -/
namespace CichonR45
noncomputable def zeroI : I := ⟨0, by norm_num⟩
noncomputable def oneI : I := ⟨1, by norm_num⟩

noncomputable def interpI (x y t : I) : I :=
  ⟨(1-(t:ℝ))*(x:ℝ)+(t:ℝ)*(y:ℝ), by
    have hx := x.property
    have hy := y.property
    have ht := t.property
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.1)
        (mul_nonneg ht.1 hy.1)
    · have h1 := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2)
      have h2 := mul_le_mul_of_nonneg_left hy.2 ht.1
      linarith⟩

theorem continuous_interpI (x y : I) : Continuous (interpI x y) := by
  apply Continuous.subtype_mk
  change Continuous (fun t : I => (1-(t:ℝ))*(x:ℝ)+(t:ℝ)*(y:ℝ))
  fun_prop

theorem interpI_zero (x y : I) : interpI x y zeroI = x := by
  apply Subtype.ext
  change (1-0)*(x:ℝ)+0*(y:ℝ) = (x:ℝ)
  ring
theorem interpI_one (x y : I) : interpI x y oneI = y := by
  apply Subtype.ext
  change (1-1)*(x:ℝ)+1*(y:ℝ) = (y:ℝ)
  ring

noncomputable def along {Z : Type*} [TopologicalSpace Z] (A : C(I,Z))
    (x y : I) : Path (A x) (A y) where
  toFun := fun t => A (interpI x y t)
  continuous_toFun := A.continuous.comp (continuous_interpI x y)
  source' := by change A (interpI x y zeroI) = A x; rw [interpI_zero]
  target' := by change A (interpI x y oneI) = A y; rw [interpI_one]

noncomputable def entire {Z : Type*} [TopologicalSpace Z] (A : C(I,Z)) :
    Path (A zeroI) (A oneI) where
  toFun := A
  continuous_toFun := A.continuous
  source' := rfl
  target' := rfl

noncomputable def firstQuarter (t : I) : I :=
  ⟨(t:ℝ)/4, by constructor <;> linarith [t.property.1,t.property.2]⟩
noncomputable def lastQuarter (t : I) : I :=
  ⟨((t:ℝ)+3)/4, by constructor <;> linarith [t.property.1,t.property.2]⟩
theorem continuous_firstQuarter : Continuous firstQuarter := by
  apply Continuous.subtype_mk
  change Continuous (fun t : I => (t:ℝ)/4)
  fun_prop
theorem continuous_lastQuarter : Continuous lastQuarter := by
  apply Continuous.subtype_mk
  change Continuous (fun t : I => ((t:ℝ)+3)/4)
  fun_prop

theorem interval_amalgamation : Amalgamation (SplitMap I) := by
  intro f g
  obtain ⟨sf,hf⟩ := f.property
  obtain ⟨sg,hg⟩ := g.property
  let Z := {xy : I × I // f.val xy.1 = g.val xy.2}
  let A : C(I,Z) := ⟨fun t => ⟨(t,sg (f.val t)),(hg _).symm⟩,
    (continuous_id.prodMk (sg.continuous.comp f.val.continuous)).subtype_mk _⟩
  let B : C(I,Z) := ⟨fun t => ⟨(sf (g.val t),t),hf _⟩,
    ((sf.continuous.comp g.val.continuous).prodMk continuous_id).subtype_mk _⟩
  have meet : A (sf zeroI) = B (sg zeroI) := by
    apply Subtype.ext
    change (sf zeroI,sg (f.val (sf zeroI))) = (sf (g.val (sg zeroI)),sg zeroI)
    rw [hf,hg]
  let p := entire A
  let q := along A oneI (sf zeroI)
  let r : Path (A (sf zeroI)) (B zeroI) :=
    { toFun := fun t => B (interpI (sg zeroI) zeroI t)
      continuous_toFun := B.continuous.comp (continuous_interpI _ _)
      source' := by
        change B (interpI (sg zeroI) zeroI zeroI) = A (sf zeroI)
        rw [interpI_zero,meet]
      target' := by
        change B (interpI (sg zeroI) zeroI oneI) = B zeroI
        rw [interpI_one] }
  let s := entire B
  let γ := (p.trans q).trans (r.trans s)
  have hleft (t : I) : γ (firstQuarter t) = A t := by
    rw [← Path.extend_extends' γ (firstQuarter t)]
    change ((p.trans q).trans (r.trans s)).extend ((t:ℝ)/4) = A t
    rw [Path.extend_trans_of_le_half _ _ (by linarith [t.property.2]),
      Path.extend_trans_of_le_half _ _ (by linarith [t.property.2])]
    have ht : 2*(2*((t:ℝ)/4)) = (t:ℝ) := by ring
    rw [ht,Path.extend_extends']
    rfl
  have hright (t : I) : γ (lastQuarter t) = B t := by
    rw [← Path.extend_extends' γ (lastQuarter t)]
    change ((p.trans q).trans (r.trans s)).extend (((t:ℝ)+3)/4) = B t
    rw [Path.extend_trans_of_half_le _ _ (by linarith [t.property.1]),
      Path.extend_trans_of_half_le _ _ (by linarith [t.property.1])]
    have ht : 2*(2*(((t:ℝ)+3)/4)-1)-1 = (t:ℝ) := by ring
    rw [ht,Path.extend_extends']
    rfl
  let u : SplitMap I := ⟨⟨fun t => (γ t).val.1,
    (continuous_subtype_val.fst).comp γ.continuous⟩,
    ⟨⟨firstQuarter,continuous_firstQuarter⟩,fun t =>
      congrArg (fun z : Z => z.val.1) (hleft t)⟩⟩
  let v : SplitMap I := ⟨⟨fun t => (γ t).val.2,
    (continuous_subtype_val.snd).comp γ.continuous⟩,
    ⟨⟨lastQuarter,continuous_lastQuarter⟩,fun t =>
      congrArg (fun z : Z => z.val.2) (hright t)⟩⟩
  refine ⟨u,v,?_⟩
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact (γ t).property

theorem exists_interval_family :
    ∃ C : Submonoid (SplitMap I), (C : Set (SplitMap I)).Countable ∧
      Dense (C : Set (SplitMap I)) ∧ Amalgamation C := by
  obtain ⟨D,hD,hd⟩ := splitMap_dense_seed I
  exact exists_countable_dense_submonoid interval_amalgamation D hD hd

theorem exists_interval_system :
    ∃ (C : Submonoid (SplitMap I)) (B : ℕ → ℕ → C),
      Dense (C : Set (SplitMap I)) ∧
      (∀ i, B i i = 1) ∧
      (∀ i j k, i ≤ j → j ≤ k → B i k = B i j * B j k) ∧
      (∀ i f, ∃ j, i < j ∧ ∃ v, B i j = f*v) := by
  obtain ⟨C,hC,hd,hA⟩ := exists_interval_family
  letI : Countable C := hC
  obtain ⟨e,he⟩ := exists_surjective_nat C
  obtain ⟨B,hdiag,hcomp,hE⟩ := exists_universal_system hA e he
  exact ⟨C,B,hd,hdiag,hcomp,hE⟩

#print axioms interval_amalgamation
#print axioms exists_interval_system
end CichonR45
