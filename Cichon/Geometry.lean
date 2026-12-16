import Cichon.Sections
import Cichon.Core
namespace CichonR45
open Set Filter
open scoped Topology
universe u
variable {J : Type u}
theorem System.section_tendsto [TopologicalSpace J] (S : System J)
    (s : ℕ → J → J) (hs : ∀ n t, S.B n (n+1) (s n t) = t) (x : S.Limit) :
    Tendsto (fun m : ℕ => S.section s hs m (x.val m)) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop i] with m hm
  change x.val i = S.sectionCoord s m (x.val m) i
  rw [S.sectionCoord_le s m (x.val m) i hm]
  exact x.property i m hm
theorem System.connected_limit [TopologicalSpace J] [ConnectedSpace J]
    (S : System J) (s : ℕ → J → J)
    (hs : ∀ n t, S.B n (n+1) (s n t) = t)
    (hc : ∀ i j, Continuous (S.B i j)) (hsc : ∀ n, Continuous (s n)) :
    ConnectedSpace S.Limit := by
  let A : ℕ → Set S.Limit := fun m => range (S.section s hs m)
  obtain ⟨t⟩ := (inferInstance : Nonempty J)
  have hcommon : (⋂ m, A m).Nonempty := by
    refine ⟨S.section s hs 0 t, mem_iInter.mpr ?_⟩
    intro m
    exact ⟨(S.section s hs 0 t).val m, S.section_coherent s hs (Nat.zero_le m) t⟩
  have hp : IsPreconnected (⋃ m, A m) :=
    isPreconnected_iUnion hcommon (fun m => isPreconnected_range (S.continuous_section s hs hc hsc m))
  have hd : closure (⋃ m, A m) = univ := by
    apply eq_univ_of_forall
    intro x
    apply mem_closure_of_tendsto (S.section_tendsto s hs x)
    exact Eventually.of_forall (fun m => mem_iUnion.mpr ⟨m, ⟨x.val m, rfl⟩⟩)
  have hconn := hp.closure
  rw [hd] at hconn
  apply connectedSpace_iff_univ.mpr
  exact ⟨⟨S.section s hs 0 t, Set.mem_univ _⟩, hconn⟩

/-- Compactness eliminates the need to calculate a particular product metric. -/
theorem coordinate_control_of_compact {X : Type u} [MetricSpace X] [CompactSpace X]
    (π : ℕ → X → ℝ) (hc : ∀ n, Continuous (π n))
    (hsep : ∀ x y, (∀ n, π n x = π n y) → x = y)
    (hcompat : ∀ i j, i ≤ j → ∀ x y, π j x = π j y → π i x = π i y) :
    CichonR44.CoordinateControl π := by
  intro ε hε
  let K : Set (X × X) := {z | ε ≤ dist z.1 z.2}
  have hK : IsCompact K :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  let U : ℕ → Set (X × X) := fun n => {z | π n z.1 ≠ π n z.2}
  have hU (n : ℕ) : IsOpen (U n) :=
    (isClosed_eq ((hc n).comp continuous_fst) ((hc n).comp continuous_snd)).isOpen_compl
  have hcover : K ⊆ ⋃ n, U n := by
    intro z hz
    by_contra hn
    have he : ∀ n, π n z.1 = π n z.2 := by
      intro n
      by_contra hne
      exact hn (mem_iUnion.mpr ⟨n,hne⟩)
    have hxy := hsep z.1 z.2 he
    change ε ≤ dist z.1 z.2 at hz
    rw [hxy, dist_self] at hz
    exact (not_le_of_gt hε) hz
  have hdir : Directed (· ⊆ ·) U := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · intro z hz he
      exact hz (hcompat i (max i j) (le_max_left _ _) z.1 z.2 he)
    · intro z hz he
      exact hz (hcompat j (max i j) (le_max_right _ _) z.1 z.2 he)
  obtain ⟨N,hN⟩ := hK.elim_directed_cover U hU hcover hdir
  let f : X × X → ℝ := fun z => |π N z.1 - π N z.2|
  have hf : Continuous f := (((hc N).comp continuous_fst).sub ((hc N).comp continuous_snd)).abs
  have hp : ∀ z ∈ K, 0 < f z := by
    intro z hz
    exact abs_pos.mpr (sub_ne_zero.mpr (hN hz))
  obtain ⟨δ,hδ,hb⟩ := hK.exists_forall_le' hf.continuousOn hp
  refine ⟨N,δ,hδ,?_⟩
  intro x y hxy
  by_contra hh
  have hz : (x,y) ∈ K := le_of_not_gt hh
  exact (not_le_of_gt hxy) (hb (x,y) hz)
#print axioms System.connected_limit
#print axioms coordinate_control_of_compact
end CichonR45
