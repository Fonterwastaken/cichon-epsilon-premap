import Cichon.Universal
namespace CichonR45
universe u
variable {M : Type u} [Monoid M]
noncomputable def layer (A : Amalgamation M) (D : Set M) : ℕ → Set M
  | 0 => insert 1 D
  | n+1 =>
    let L := layer A D n
    ((L ∪ Set.image2 (· * ·) L L) ∪ Set.image2 (leftFactor A) L L) ∪
      Set.image2 (rightFactor A) L L
noncomputable def closedFamily (A : Amalgamation M) (D : Set M) : Set M :=
  ⋃ n : ℕ, layer A D n
theorem layer_countable (A : Amalgamation M) {D : Set M} (hD : D.Countable)
    (n : ℕ) : (layer A D n).Countable := by
  induction n with
  | zero => simpa [layer] using hD.insert (1 : M)
  | succ n ih =>
    change (((layer A D n ∪ Set.image2 (· * ·) (layer A D n) (layer A D n)) ∪
      Set.image2 (leftFactor A) (layer A D n) (layer A D n)) ∪
      Set.image2 (rightFactor A) (layer A D n) (layer A D n)).Countable
    exact ((ih.union (ih.image2 ih (· * ·))).union
      (ih.image2 ih (leftFactor A))).union (ih.image2 ih (rightFactor A))
theorem closedFamily_countable (A : Amalgamation M) {D : Set M} (hD : D.Countable) :
    (closedFamily A D).Countable :=
  Set.countable_iUnion (layer_countable A hD)
theorem layer_step (A : Amalgamation M) (D : Set M) (n : ℕ) :
    layer A D n ⊆ layer A D (n+1) := by
  intro x hx
  change x ∈ (((layer A D n ∪ Set.image2 (· * ·) (layer A D n) (layer A D n)) ∪
    Set.image2 (leftFactor A) (layer A D n) (layer A D n)) ∪
    Set.image2 (rightFactor A) (layer A D n) (layer A D n))
  exact Or.inl (Or.inl (Or.inl hx))
theorem layer_mono (A : Amalgamation M) (D : Set M) : Monotone (layer A D) := by
  intro i j hij
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact Set.Subset.rfl
  | succ j ih =>
    by_cases h : i ≤ j
    · exact (ih h).trans (layer_step A D j)
    · have hi : i = j+1 := by omega
      subst i
      exact Set.Subset.rfl
theorem common_layer (A : Amalgamation M) (D : Set M) {x y : M}
    (hx : x ∈ closedFamily A D) (hy : y ∈ closedFamily A D) :
    ∃ n, x ∈ layer A D n ∧ y ∈ layer A D n := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  exact ⟨max i j, layer_mono A D (le_max_left _ _) hi,
    layer_mono A D (le_max_right _ _) hj⟩
theorem closedFamily_contains (A : Amalgamation M) (D : Set M) :
    D ⊆ closedFamily A D := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨0, by simp [layer, hx]⟩
theorem closedFamily_one (A : Amalgamation M) (D : Set M) :
    (1 : M) ∈ closedFamily A D := by
  exact Set.mem_iUnion.mpr ⟨0, by simp [layer]⟩
theorem closedFamily_mul (A : Amalgamation M) (D : Set M) {x y : M}
    (hx : x ∈ closedFamily A D) (hy : y ∈ closedFamily A D) :
    x*y ∈ closedFamily A D := by
  obtain ⟨n, hn, hm⟩ := common_layer A D hx hy
  refine Set.mem_iUnion.mpr ⟨n+1, ?_⟩
  change x*y ∈ (((layer A D n ∪ Set.image2 (· * ·) (layer A D n) (layer A D n)) ∪
    Set.image2 (leftFactor A) (layer A D n) (layer A D n)) ∪
    Set.image2 (rightFactor A) (layer A D n) (layer A D n))
  exact Or.inl (Or.inl (Or.inr ⟨x, hn, y, hm, rfl⟩))
theorem closedFamily_amalgamation (A : Amalgamation M) (D : Set M) {x y : M}
    (hx : x ∈ closedFamily A D) (hy : y ∈ closedFamily A D) :
    ∃ u v : M, u ∈ closedFamily A D ∧ v ∈ closedFamily A D ∧ x*u = y*v := by
  obtain ⟨n, hn, hm⟩ := common_layer A D hx hy
  refine ⟨leftFactor A x y, rightFactor A x y, ?_, ?_, factor_eq A x y⟩
  · refine Set.mem_iUnion.mpr ⟨n+1, ?_⟩
    change leftFactor A x y ∈ (((layer A D n ∪ Set.image2 (· * ·) (layer A D n) (layer A D n)) ∪
      Set.image2 (leftFactor A) (layer A D n) (layer A D n)) ∪
      Set.image2 (rightFactor A) (layer A D n) (layer A D n))
    exact Or.inl (Or.inr ⟨x, hn, y, hm, rfl⟩)
  · refine Set.mem_iUnion.mpr ⟨n+1, ?_⟩
    change rightFactor A x y ∈ (((layer A D n ∪ Set.image2 (· * ·) (layer A D n) (layer A D n)) ∪
      Set.image2 (leftFactor A) (layer A D n) (layer A D n)) ∪
      Set.image2 (rightFactor A) (layer A D n) (layer A D n))
    exact Or.inr ⟨x, hn, y, hm, rfl⟩
end CichonR45
