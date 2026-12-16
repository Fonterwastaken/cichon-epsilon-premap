import Cichon.Closure
namespace CichonR45
universe u
abbrev SplitMap (I : Type u) [TopologicalSpace I] :=
  {f : C(I,I) // ∃ s : C(I,I), ∀ t, f (s t) = t}
instance splitMapMonoid (I : Type u) [TopologicalSpace I] : Monoid (SplitMap I) where
  one := ⟨ContinuousMap.id I, ⟨ContinuousMap.id I, fun _ => rfl⟩⟩
  mul f g := ⟨f.val.comp g.val, by
    obtain ⟨sf, hf⟩ := f.property
    obtain ⟨sg, hg⟩ := g.property
    refine ⟨sg.comp sf, ?_⟩
    intro t
    change f.val (g.val (sg (sf t))) = t
    rw [hg, hf]⟩
  one_mul f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    rfl
  mul_one f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    rfl
  mul_assoc f g h := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    rfl
theorem splitMap_surjective {I : Type u} [TopologicalSpace I]
    (f : SplitMap I) : Function.Surjective f.val := by
  obtain ⟨s, hs⟩ := f.property
  intro t
  exact ⟨s t, hs t⟩
theorem splitMap_dense_seed (I : Type u) [TopologicalSpace I]
    [SecondCountableTopology I] [LocallyCompactSpace I] :
    ∃ D : Set (SplitMap I), D.Countable ∧ Dense D := by
  letI : SecondCountableTopology C(I,I) := ContinuousMap.instSecondCountableTopology
  letI : SecondCountableTopology (SplitMap I) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.exists_countable_dense (SplitMap I)
noncomputable def familySubmonoid {M : Type u} [Monoid M]
    (A : Amalgamation M) (D : Set M) : Submonoid M where
  carrier := closedFamily A D
  one_mem' := closedFamily_one A D
  mul_mem' := fun hx hy => closedFamily_mul A D hx hy
theorem familySubmonoid_amalgamation {M : Type u} [Monoid M]
    (A : Amalgamation M) (D : Set M) : Amalgamation (familySubmonoid A D) := by
  intro a b
  obtain ⟨u, v, hu, hv, heq⟩ := closedFamily_amalgamation A D a.property b.property
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩, Subtype.ext heq⟩
theorem exists_countable_dense_submonoid {M : Type u} [Monoid M]
    [TopologicalSpace M] (A : Amalgamation M)
    (D : Set M) (hD : D.Countable) (hd : Dense D) :
    ∃ C : Submonoid M, (C : Set M).Countable ∧ Dense (C : Set M) ∧ Amalgamation C := by
  refine ⟨familySubmonoid A D, closedFamily_countable A hD, ?_, familySubmonoid_amalgamation A D⟩
  exact hd.mono (closedFamily_contains A D)
end CichonR45
