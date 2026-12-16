import Cichon.Core
namespace CichonR45
abbrev I := Set.Icc (0 : ℝ) 1
/-- This is the intended theorem's type, not a proof of the theorem. -/
def Counterexample : Prop :=
  ∃ (Y : Type) (m : MetricSpace Y),
    letI : MetricSpace Y := m
    CompactSpace Y ∧ ConnectedSpace Y ∧ Nontrivial Y ∧
    (∃ e : I → Y, Continuous e ∧ Function.Injective e) ∧
    CichonR44.EpsilonPremapProperty.{0,0} Y
end CichonR45
