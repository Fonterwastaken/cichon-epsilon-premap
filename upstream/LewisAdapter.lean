import TopologyByExample.OpenProblems.Opit2Ch18To37
import Cichon.PublicationBridge

/-!
Integration draft for Topology by Example, whose current Lean toolchain differs
from the core repository. This module is not imported by the core build.
Copy the Cichon modules into the compatible upstream Lake package, then check
this file against the actual upstream problem and audit its dependencies.
-/
open TopologyByExample
open TopologyByExample.OpenProblems

theorem lewis_epsilon_premap_counterexample :
    ¬ Opit2Ch18To37.LewisEpsilonPremapCharacterizesPseudoArc := by
  have hP : CichonR45.HereditaryNesting PseudoArcConstruction.Space := by
    intro A B hAc hA hBc hB hAB
    exact PseudoArcConstruction.hasNestedSubcontinua A B hAc hA.isPreconnected
      hBc hB.isPreconnected hAB
  have h := CichonR45.lewis_characterization_false hP
  simpa only [CichonR45.LewisCharacterization,CichonR45.MetricContinuum,
    CichonR45.TopologicalPremap,Opit2Ch18To37.LewisEpsilonPremapCharacterizesPseudoArc,
    IsMetricContinuum,IsContinuum] using h

#print axioms lewis_epsilon_premap_counterexample
