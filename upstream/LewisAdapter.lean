module

public import TopologyByExample.OpenProblems.Opit2Ch18To37
public import Cichon.PublicationBridge

/-!
Direct bridge to the actual upstream problem, pinned by upstream/UPSTREAM.md.
This is checked separately from the Lean 4.34.1 core.
-/
@[expose] public section

open TopologyByExample
open TopologyByExample.OpenProblems

theorem pseudoArc_hereditaryNesting :
    CichonR45.HereditaryNesting PseudoArcConstruction.Space := by
  intro A B hAc hA hBc hB hAB
  exact PseudoArcConstruction.hasNestedSubcontinua A B hAc hA.isPreconnected
    hBc hB.isPreconnected hAB

theorem lewis_epsilon_premap_counterexample :
    ¬ Opit2Ch18To37.LewisEpsilonPremapCharacterizesPseudoArc := by
  change ¬ CichonR45.LewisCharacterization PseudoArcConstruction.Space
  exact CichonR45.lewis_characterization_false pseudoArc_hereditaryNesting

theorem cichon_exact_diameter_counterexample :
    ¬ CichonR45.CichonCharacterization PseudoArcConstruction.Space :=
  CichonR45.cichon_characterization_false pseudoArc_hereditaryNesting

#print axioms lewis_epsilon_premap_counterexample
#print axioms cichon_exact_diameter_counterexample
