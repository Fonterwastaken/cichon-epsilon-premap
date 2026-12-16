import Mathlib

/-! R44: partial, uncompiled formalization. No global existence theorem is asserted.
The analytic and PL existence lemmas are explicitly hypotheses of the reduction. -/

namespace CichonR44

universe u v w

/-- Pairwise fibre diameter bound. Use a smaller tolerance for strict diameters. -/
def SmallFibres {X : Type u} {Z : Type v} [PseudoMetricSpace X]
    (ε : ℝ) (f : X → Z) : Prop :=
  ∀ x y, f x = f y → dist x y < ε

/-- Elementary estimate used in the final proof. -/
theorem smallFibres_of_approx {X : Type u} {Z : Type v} [PseudoMetricSpace X]
    (ε δ : ℝ) (π : X → ℝ) (f : X → Z) (r : Z → ℝ)
    (hδ : 0 < δ)
    (hcoord : ∀ x y, |π x - π y| < δ → dist x y < ε)
    (happrox : ∀ x, |r (f x) - π x| < δ / 3) :
    SmallFibres ε f := by
  intro x y heq
  apply hcoord
  have hx := abs_lt.mp (happrox x)
  have hy := abs_lt.mp (happrox y)
  rw [heq] at hx
  apply abs_lt.mpr
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Abstraction of a system with coordinate control and scalar approximation. -/
def CoordinateControl {X : Type u} [MetricSpace X]
    (π : ℕ → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ x y, |π N x - π N y| < δ → dist x y < ε

def ScalarApproximation {X : Type u} [TopologicalSpace X]
    (π : ℕ → X → ℝ) (C : Set (ℝ → ℝ)) : Prop :=
  ∀ F : X → ℝ, Continuous F → (∃ x y, F x ≠ F y) →
    ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (p H : ℝ → ℝ), p ∈ C ∧
      ∀ x, |H (F x) - p (π m x)| < η

def ExactTransport {X : Type u} [TopologicalSpace X]
    (π : ℕ → X → ℝ) (C : Set (ℝ → ℝ)) : Prop :=
  ∀ (N m : ℕ) (p : ℝ → ℝ), p ∈ C →
    ∃ h : X ≃ₜ X, ∀ x, p (π m (h x)) = π N x

/-- This is the strong property in Lewis's question, for metric target spaces. -/
def EpsilonPremapProperty (X : Type u) [MetricSpace X] : Prop :=
  ∀ (Z : Type v) [MetricSpace Z], (∃ a b : Z, a ≠ b) →
    ∀ q : X → Z, Continuous q → Function.Surjective q →
      ∀ ε : ℝ, 0 < ε → ∃ h : X ≃ₜ X, SmallFibres ε (q ∘ h)

/-- Logical assembly of the main result from the three stated obligations. -/
theorem premap_of_transport {X : Type u} [MetricSpace X]
    (π : ℕ → X → ℝ) (C : Set (ℝ → ℝ))
    (hcontrol : CoordinateControl π)
    (hscalar : ScalarApproximation π C)
    (htransport : ExactTransport π C) :
    EpsilonPremapProperty.{u,v} X := by
  intro Z _ hnontriv q hq hsurj ε hε
  obtain ⟨a, b, hab⟩ := hnontriv
  obtain ⟨xa, hxa⟩ := hsurj a
  obtain ⟨xb, hxb⟩ := hsurj b
  let F : X → ℝ := fun x => dist (q x) a
  have hF : Continuous F := hq.dist continuous_const
  have hnc : ∃ x y, F x ≠ F y := by
    refine ⟨xa, xb, ?_⟩
    change dist (q xa) a ≠ dist (q xb) a
    rw [hxa, hxb, dist_self]
    exact ne_of_lt (dist_pos.mpr hab.symm)
  obtain ⟨N, δ, hδ, hN⟩ := hcontrol ε hε
  have hη : 0 < δ / 3 := by linarith
  obtain ⟨m, p, H, hp, hA⟩ := hscalar F hF hnc (δ / 3) hη
  obtain ⟨h, hh⟩ := htransport N m p hp
  refine ⟨h, smallFibres_of_approx ε δ (π N) (q ∘ h)
    (fun z => H (dist z a)) hδ hN ?_⟩
  intro x
  have hx := hA (h x)
  rw [hh x] at hx
  exact hx

/-- Coordinate data of an inverse presentation; no topological existence is assumed. -/
structure Presentation (X : Type u) (I : Type v) where
  π : ℕ → X → I
  B : ℕ → ℕ → I → I
  compat : ∀ i j, i ≤ j → ∀ x, π i x = B i j (π j x)
  separates : ∀ x y, (∀ i, π i x = π i y) → x = y

theorem cofinal_ext {X : Type u} {I : Type v} (P : Presentation X I)
    (a : ℕ → ℕ) (ha : ∀ i, i ≤ a i) (x y : X)
    (heq : ∀ i, P.π (a i) x = P.π (a i) y) : x = y := by
  apply P.separates
  intro i
  calc
    P.π i x = P.B i (a i) (P.π (a i) x) := P.compat i (a i) (ha i) x
    _ = P.B i (a i) (P.π (a i) y) := congrArg (P.B i (a i)) (heq i)
    _ = P.π i y := (P.compat i (a i) (ha i) y).symm

/-- Exact back-and-forth identities, once the compatible maps have been constructed. -/
theorem zigzag_inverse {X : Type u} {I : Type v} (P : Presentation X I)
    (a b : ℕ → ℕ) (v w : ℕ → I → I) (h k : X → X)
    (ha : ∀ i, i ≤ a i) (hb : ∀ i, i ≤ b i)
    (hainc : ∀ i, a i ≤ a (i+1)) (hbinc : ∀ i, b i ≤ b (i+1))
    (hsource : ∀ i t, w i (v (i+1) t) = P.B (a i) (a (i+1)) t)
    (htarget : ∀ i t, v i (w i t) = P.B (b i) (b (i+1)) t)
    (hh : ∀ i x, P.π (b i) (h x) = v i (P.π (a i) x))
    (hk : ∀ i x, P.π (a i) (k x) = w i (P.π (b (i+1)) x)) :
    Function.LeftInverse k h ∧ Function.RightInverse k h := by
  constructor
  · intro x
    apply cofinal_ext P a ha
    intro i
    calc
      P.π (a i) (k (h x)) = w i (P.π (b (i+1)) (h x)) := hk i (h x)
      _ = w i (v (i+1) (P.π (a (i+1)) x)) := congrArg (w i) (hh (i+1) x)
      _ = P.B (a i) (a (i+1)) (P.π (a (i+1)) x) := hsource i _
      _ = P.π (a i) x := (P.compat (a i) (a (i+1)) (hainc i) x).symm
  · intro x
    apply cofinal_ext P b hb
    intro i
    calc
      P.π (b i) (h (k x)) = v i (P.π (a i) (k x)) := hh i (k x)
      _ = v i (w i (P.π (b (i+1)) x)) := congrArg (v i) (hk i x)
      _ = P.B (b i) (b (i+1)) (P.π (b (i+1)) x) := htarget i _
      _ = P.π (b i) x := (P.compat (b i) (b (i+1)) (hbinc i) x).symm

/-- A continuous injection of an arc cannot be transported into an arc-free target. -/
theorem no_homeomorph_of_injection {A : Type u} {X : Type v} {P : Type w}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace P]
    (e : A → X) (he : Continuous e) (hei : Function.Injective e)
    (hfree : ∀ f : A → P, Continuous f → ¬ Function.Injective f) :
    ¬ Nonempty (X ≃ₜ P) := by
  rintro ⟨h⟩
  exact hfree (h ∘ e) (h.continuous.comp he) (h.injective.comp hei)

#print axioms smallFibres_of_approx
#print axioms premap_of_transport
#print axioms zigzag_inverse
#print axioms no_homeomorph_of_injection

end CichonR44
