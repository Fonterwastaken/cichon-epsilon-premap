import Cichon.Scalar
namespace CichonR45

/-- All existence hypotheses are discharged by the split interval construction. -/
theorem counterexample : Counterexample := by
  obtain ⟨C,B,hdense,hd,hc,E⟩ := exists_interval_system
  let S := intervalSystem C B hd hc
  have hcont := intervalSystem_continuous C B hd hc
  obtain ⟨s,hs⟩ := interval_sections C B hd hc
  letI : CompactSpace S.Limit := S.compact_limit hcont
  letI : ConnectedSpace S.Limit := S.connected_limit (fun n => s n) hs hcont (fun n => (s n).continuous)
  let e := S.section (fun n => s n) hs 0
  have hei := S.section_injective (fun n => s n) hs 0
  have hec := S.continuous_section (fun n => s n) hs hcont (fun n => (s n).continuous) 0
  have hnt : Nontrivial S.Limit := hei.nontrivial
  have htransport : CichonR44.ExactTransport S.realCoord (realFamily C) := by
    intro N m p hp
    obtain ⟨pC,rfl⟩ := hp
    obtain ⟨h,hh⟩ := exact_interval_transport C B hd hc E N m pC
    refine ⟨h,?_⟩
    intro x
    change (evalMap C pC (clampI ((h x).val m : ℝ)):ℝ) = (x.val N:ℝ)
    rw [clampI_coe,hh x]
  have hscalar := scalar_approximation S (fun n => s n) hs hcont (fun n => (s n).continuous) C hdense
  refine ⟨S.Limit,inferInstance,inferInstance,inferInstance,hnt,⟨e,hec,hei⟩,?_⟩
  exact CichonR44.premap_of_transport S.realCoord (realFamily C) S.control hscalar htransport

#print axioms counterexample
end CichonR45
