import Cichon.SplitApprox
import Cichon.Transport

namespace CichonR45
open Set TopologicalSpace

noncomputable instance (S : System I) : MetricSpace S.Limit := by
  letI : MetricSpace (ℕ → I) := PiCountable.metricSpace
  change MetricSpace {x : ℕ → I // ∀ i j, i ≤ j → x i = S.B i j (x j)}
  infer_instance

def System.realCoord (S : System I) (n : ℕ) (x : S.Limit) : ℝ := x.val n

theorem System.control (S : System I) [CompactSpace S.Limit] :
    CichonR44.CoordinateControl S.realCoord := by
  apply coordinate_control_of_compact
  · intro n
    exact continuous_subtype_val.comp (S.continuous_coord n)
  · intro x y he
    apply Subtype.ext
    funext n
    exact Subtype.ext (he n)
  · intro i j hij x y h
    change (x.val i : ℝ) = (y.val i : ℝ)
    rw [x.property i j hij,y.property i j hij, (Subtype.ext h : x.val j = y.val j)]

theorem System.uniform_section (S : System I) [CompactSpace S.Limit]
    (s : ℕ → I → I) (hs : ∀ n t, S.B n (n+1) (s n t) = t)
    (F : C(S.Limit,ℝ)) (η : ℝ) (hη : 0 < η) (l : ℕ) :
    ∃ m ≥ l, ∀ x : S.Limit, |F (S.section s hs m (x.val m)) - F x| < η := by
  obtain ⟨δ,hδ,hU⟩ := F.uniform_continuity η hη
  obtain ⟨N,r,hr,hN⟩ := S.control δ hδ
  let m := max l N
  refine ⟨m,le_max_left _ _,?_⟩
  intro x
  have he : S.realCoord N (S.section s hs m (x.val m)) = S.realCoord N x := by
    change ((S.sectionCoord s m (x.val m) N : I) : ℝ) = (x.val N : ℝ)
    rw [S.sectionCoord_le s m (x.val m) N (le_max_right _ _), ← x.property N m (le_max_right _ _)]
  have hd := hN (S.section s hs m (x.val m)) x (by rw [he,sub_self,abs_zero]; exact hr)
  simpa only [Real.dist_eq] using hU hd

noncomputable def realFamily (C : Submonoid (SplitMap I)) : Set (ℝ → ℝ) :=
  range (fun p : C => fun t : ℝ => (evalMap C p (clampI t) : ℝ))

theorem scalar_approximation (S : System I) [CompactSpace S.Limit]
    (s : ℕ → I → I) (hs : ∀ n t, S.B n (n+1) (s n t) = t)
    (hc : ∀ i j, Continuous (S.B i j)) (hsc : ∀ n, Continuous (s n))
    (C : Submonoid (SplitMap I)) (hdense : Dense (C : Set (SplitMap I))) :
    CichonR44.ScalarApproximation S.realCoord (realFamily C) := by
  intro F hF hnc η hη
  let f : C(S.Limit,ℝ) := ⟨F,hF⟩
  obtain ⟨x,y,hxy⟩ := hnc
  have hpos : 0 < |F x-F y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨l,_,hl⟩ := S.uniform_section s hs f (|F x-F y|/3) (by linarith) 0
  let r : C(I,ℝ) := ⟨fun t => F (S.section s hs l t),
    hF.comp (S.continuous_section s hs hc hsc l)⟩
  have hrnc : ∃ t u, r t ≠ r u := by
    refine ⟨x.val l,y.val l,?_⟩
    intro he
    have hx := abs_lt.mp (hl x)
    have hy := abs_lt.mp (hl y)
    change F (S.section s hs l (x.val l)) = F (S.section s hs l (y.val l)) at he
    change -(|F x-F y|/3) < F (S.section s hs l (x.val l))-F x ∧
      F (S.section s hs l (x.val l))-F x < |F x-F y|/3 at hx
    change -(|F x-F y|/3) < F (S.section s hs l (y.val l))-F y ∧
      F (S.section s hs l (y.val l))-F y < |F x-F y|/3 at hy
    rw [he] at hx
    have hh : |F x-F y| < |F x-F y| := by
      apply abs_lt.mpr
      constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    exact (lt_irrefl _ hh)
  have hη4 : 0 < η/4 := by linarith
  obtain ⟨H,e,hei,hH,he⟩ := normalize_arc r hrnc hη4
  let G : C(S.Limit,ℝ) := H.comp f
  obtain ⟨m,hlm,hm⟩ := S.uniform_section s hs G (η/4) hη4 l
  let j : C(I,I) := ⟨fun t => (S.section s hs l (e t)).val m,
    (S.continuous_coord m).comp ((S.continuous_section s hs hc hsc l).comp e.continuous)⟩
  have hjleft (t : I) : S.B l m (j t) = e t := by
    have h := (S.section s hs l (e t)).property l m hlm
    rw [S.section_at] at h
    exact h.symm
  have hji : Function.Injective j := by
    intro t u h
    apply hei
    rw [←hjleft t,←hjleft u,h]
  let c : C(I,I) := ⟨fun t => clampI (H (F (S.section s hs m t))),
    continuous_clampI.comp (H.continuous.comp (hF.comp (S.continuous_section s hs hc hsc m)))⟩
  have hnear (t : I) : |(c (j t) : ℝ)-(t:ℝ)| ≤ η/4 := by
    change |(clampI (H (F (S.section s hs m ((S.section s hs l (e t)).val m)))) : ℝ) - (t:ℝ)| ≤ η/4
    rw [S.section_coherent s hs hlm (e t), clampI_of_mem _ (hH _)]
    exact (he t).le
  obtain ⟨p,_,hp⟩ := split_repair c j hji hη4 hnear
  obtain ⟨p',hp'C,hp'd⟩ := Metric.mem_closure_iff.mp (hdense p) (η/4) hη4
  let pC : C := ⟨p',hp'C⟩
  refine ⟨m,fun t => (evalMap C pC (clampI t):ℝ),H,⟨pC,rfl⟩,?_⟩
  intro z
  change |H (F z) - (evalMap C pC (clampI (z.val m : ℝ)):ℝ)| < η
  rw [clampI_coe]
  have h1 : |H (F (S.section s hs m (z.val m)))-H (F z)| < η/4 := hm z
  have h2 := hp (z.val m)
  change |(p.val (z.val m):ℝ) - (clampI (H (F (S.section s hs m (z.val m)))):ℝ)| ≤ η/4 at h2
  rw [clampI_of_mem _ (hH _)] at h2
  have h3 : |(p.val (z.val m):ℝ) - (p'.val (z.val m):ℝ)| < η/4 := by
    change dist (p.val (z.val m)) (p'.val (z.val m)) < η/4
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (z.val m)) hp'd
  change |H (F z) - (p'.val (z.val m):ℝ)| < η
  obtain ⟨ha,hb⟩ := abs_lt.mp h1
  obtain ⟨hd,hf⟩ := abs_le.mp h2
  obtain ⟨hg,hh⟩ := abs_lt.mp h3
  apply abs_lt.mpr
  constructor <;> linarith

#print axioms scalar_approximation
end CichonR45
