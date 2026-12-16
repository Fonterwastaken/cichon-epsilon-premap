import Cichon.Consequences

/-! R50: explicit target-topology and diameter bridges. These declarations
are not a substitute for checking the complete existence proof. -/
namespace CichonR45
open Set TopologicalSpace

/-- The target in Lewis's question is metrizable, without a metric chosen. -/
def MetricContinuum (X : Type) [TopologicalSpace X] : Prop :=
  (Nontrivial X ∧ CompactSpace X ∧ ConnectedSpace X ∧ T2Space X) ∧ MetrizableSpace X

def TopologicalPremap (X : Type) [MetricSpace X] : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (q : X → Z), MetricContinuum Z →
    Continuous q → Function.Surjective q → ∀ ε : ℝ, 0 < ε →
      ∃ h : X ≃ₜ X, ∀ z : Z, ∀ x y : X,
        q (h x) = z → q (h y) = z → dist x y < ε

theorem topologicalPremap_of_metric {X : Type} [MetricSpace X]
    (hp : CichonR44.EpsilonPremapProperty.{0,0} X) : TopologicalPremap X := by
  intro Z _ q hZ hq hs ε hε
  letI : Nontrivial Z := hZ.1.1
  letI : MetrizableSpace Z := hZ.2
  letI : MetricSpace Z := metrizableSpaceMetric Z
  obtain ⟨h,hh⟩ := hp Z (exists_pair_ne Z) q hq hs ε hε
  refine ⟨h,?_⟩
  intro z x y hx hy
  exact hh x y (hx.trans hy.symm)

/-- Uniform strict diameter bound, obtained by applying the theorem at
half the requested tolerance. This also handles empty fibers. -/
theorem diameters_of_smallFibres {X Z : Type} [MetricSpace X]
    {f : X → Z} {ε : ℝ} (hε : 0 < ε)
    (hf : CichonR44.SmallFibres (ε/2) f) :
    ∀ z : Z, Metric.diam (f ⁻¹' {z}) ≤ ε/2 := by
  intro z
  apply Metric.diam_le_of_forall_dist_le (half_pos hε).le
  intro x hx y hy
  simp only [mem_preimage,mem_singleton_iff] at hx hy
  exact (hf x y (hx.trans hy.symm)).le

theorem likeness_uniform_diameter {X : Type} [MetricSpace X]
    (hp : CichonR44.EpsilonPremapProperty.{0,0} X)
    (Z : Type) [MetricSpace Z] (hZ : ∃ a b : Z, a ≠ b)
    (q : X → Z) (hq : Continuous q) (hs : Function.Surjective q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : X → Z, Continuous f ∧ Function.Surjective f ∧
      ∀ z : Z, Metric.diam (f ⁻¹' {z}) ≤ ε/2 := by
  obtain ⟨h,hh⟩ := hp Z hZ q hq hs (ε/2) (half_pos hε)
  exact ⟨q ∘ h,hq.comp h.continuous,hs.comp h.surjective,
    diameters_of_smallFibres hε hh⟩

/-- A direct copy of the logical shape of Lewis's question, with an
arbitrary comparison continuum P instead of a particular pseudo-arc model. -/
def LewisCharacterization (P : Type) [TopologicalSpace P] : Prop :=
  ∀ (X : Type) [MetricSpace X], MetricContinuum X →
    TopologicalPremap X → Nonempty (X ≃ₜ P)

theorem lewis_characterization_false {P : Type} [TopologicalSpace P]
    (hP : HereditaryNesting P) : ¬ LewisCharacterization P := by
  intro hLewis
  obtain ⟨X,m,hc,hconn,hnt,⟨e,he,hi⟩,hp⟩ := counterexample
  letI : MetricSpace X := m
  have hX : MetricContinuum X :=
    ⟨⟨hnt,hc,hconn,inferInstance⟩,inferInstance⟩
  obtain ⟨h⟩ := hLewis X hX (topologicalPremap_of_metric hp)
  exact arc_not_hereditaryNesting (h ∘ e) (h.continuous.comp he)
    (h.injective.comp hi) hP

/-- Literal small-diameter formulation of Problem 16, restricted to
nondegenerate metrizable continuous images, as in Fact 15. -/
def UniformLikeness (X : Type) [MetricSpace X] : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (q : X → Z), MetricContinuum Z →
    Continuous q → Function.Surjective q → ∀ ε : ℝ, 0 < ε →
      ∃ f : X → Z, Continuous f ∧ Function.Surjective f ∧
        ∀ z : Z, Metric.diam (f ⁻¹' {z}) < ε

theorem uniformLikeness_of_premap {X : Type} [MetricSpace X]
    (hp : CichonR44.EpsilonPremapProperty.{0,0} X) : UniformLikeness X := by
  intro Z _ q hZ hq hs ε hε
  letI : Nontrivial Z := hZ.1.1
  letI : MetrizableSpace Z := hZ.2
  letI : MetricSpace Z := metrizableSpaceMetric Z
  obtain ⟨f,hf,hfs,hd⟩ := likeness_uniform_diameter hp Z
    (exists_pair_ne Z) q hq hs ε hε
  exact ⟨f,hf,hfs,fun z => lt_of_le_of_lt (hd z) (by linarith)⟩

def CichonCharacterization (P : Type) [TopologicalSpace P] : Prop :=
  ∀ (X : Type) [MetricSpace X], MetricContinuum X →
    UniformLikeness X → Nonempty (X ≃ₜ P)

theorem cichon_characterization_false {P : Type} [TopologicalSpace P]
    (hP : HereditaryNesting P) : ¬ CichonCharacterization P := by
  intro hCichon
  obtain ⟨X,m,hc,hconn,hnt,⟨e,he,hi⟩,hp⟩ := counterexample
  letI : MetricSpace X := m
  have hX : MetricContinuum X :=
    ⟨⟨hnt,hc,hconn,inferInstance⟩,inferInstance⟩
  obtain ⟨h⟩ := hCichon X hX (uniformLikeness_of_premap hp)
  exact arc_not_hereditaryNesting (h ∘ e) (h.continuous.comp he)
    (h.injective.comp hi) hP

#print axioms uniformLikeness_of_premap
#print axioms cichon_characterization_false
#print axioms topologicalPremap_of_metric
#print axioms likeness_uniform_diameter
#print axioms lewis_characterization_false
end CichonR45
