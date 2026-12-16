import Cichon.Final

namespace CichonR45
open Set

/-- The subcontinuum nesting characterization of hereditary indecomposability. -/
def HereditaryNesting (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ A B : Set Y, IsCompact A → IsConnected A → IsCompact B → IsConnected B →
    (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A

/-- An embedded interval contradicts hereditary nesting, by its two halves. -/
theorem arc_not_hereditaryNesting {Y : Type} [TopologicalSpace Y]
    (e : I → Y) (he : Continuous e) (hi : Function.Injective e) :
    ¬ HereditaryNesting Y := by
  intro hn
  let f : ℝ → Y := e ∘ clampI
  have hf : Continuous f := he.comp continuous_clampI
  let A := f '' Icc (0:ℝ) (1/2)
  let B := f '' Icc (1/2:ℝ) 1
  have hA : IsCompact A := isCompact_Icc.image hf
  have hB : IsCompact B := isCompact_Icc.image hf
  have hAc : IsConnected A := (isConnected_Icc (by norm_num : (0:ℝ) ≤ 1/2)).image f hf.continuousOn
  have hBc : IsConnected B := (isConnected_Icc (by norm_num : (1/2:ℝ) ≤ 1)).image f hf.continuousOn
  have hm : (A ∩ B).Nonempty := ⟨f (1/2),⟨⟨1/2,by constructor <;> norm_num,rfl⟩,
    ⟨1/2,by constructor <;> norm_num,rfl⟩⟩⟩
  have hinj (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
      (h : f x = f y) : x = y := by
    have hh := congrArg Subtype.val (hi h)
    rw [clampI_of_mem x hx,clampI_of_mem y hy] at hh
    exact hh
  rcases hn A B hA hAc hB hBc hm with h|h
  · have h0 : f 0 ∈ A := ⟨0,by constructor <;> norm_num,rfl⟩
    obtain ⟨t,ht,hte⟩ := h h0
    have hh := hinj t 0 ⟨by linarith [ht.1],ht.2⟩ (by constructor <;> norm_num) hte
    linarith [ht.1]
  · have h1 : f 1 ∈ B := ⟨1,by constructor <;> norm_num,rfl⟩
    obtain ⟨t,ht,hte⟩ := h h1
    have hh := hinj t 1 ⟨ht.1,by linarith [ht.2]⟩ (by constructor <;> norm_num) hte
    linarith [ht.2]

/-- Every nontrivial continuous image admits arbitrarily small surjections. -/
def LikenessProperty (Y : Type) [MetricSpace Y] : Prop :=
  ∀ (Z : Type) [MetricSpace Z], (∃ a b : Z, a ≠ b) →
    ∀ q : Y → Z, Continuous q → Function.Surjective q →
      ∀ ε : ℝ, 0 < ε → ∃ g : Y → Z, Continuous g ∧ Function.Surjective g ∧
        CichonR44.SmallFibres ε g

theorem likeness_of_premap {Y : Type} [MetricSpace Y]
    (h : CichonR44.EpsilonPremapProperty.{0,0} Y) : LikenessProperty Y := by
  intro Z _ hZ q hq hsurj ε hε
  obtain ⟨k,hk⟩ := h Z hZ q hq hsurj ε hε
  exact ⟨q ∘ k,hq.comp k.continuous,hsurj.comp k.surjective,hk⟩

/-- Form of Problem 16 using hereditary nesting to exclude the pseudo-arc. -/
theorem cichon_counterexample :
    ∃ (Y : Type) (m : MetricSpace Y),
      letI : MetricSpace Y := m
      CompactSpace Y ∧ ConnectedSpace Y ∧ Nontrivial Y ∧
      ¬ HereditaryNesting Y ∧ LikenessProperty Y := by
  obtain ⟨Y,m,hc,hconn,hnt,⟨e,he,hi⟩,hp⟩ := counterexample
  letI : MetricSpace Y := m
  exact ⟨Y,m,hc,hconn,hnt,arc_not_hereditaryNesting e he hi,likeness_of_premap hp⟩

#print axioms cichon_counterexample
end CichonR45
