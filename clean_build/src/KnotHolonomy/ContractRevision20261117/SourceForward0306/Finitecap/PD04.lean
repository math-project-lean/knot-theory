import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04ChartPacket
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalEightCubePrimitive
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalFourCubeStarGenerator
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace PD04
def AtDimension (n : ℕ) (μ : integralLocalHomology n (0:V n)) : Prop :=
    ∀ {X : Type} [TopologicalSpace X] [T2Space X] (e : OpenPartialHomeomorph X (V n)) (K : Set X),
      IsCompact K → K ⊆ e.source → StarConvex ℝ 0 (e '' K) → K.Nonempty → PositiveSupportResult n μ e K
def EmptyCase : Prop := ∀ (X : Type) [TopologicalSpace X] (k : ℕ),
    Subsingleton (integralRelativeHomology k ((∅ : Set X)ᶜ)) ∧ Subsingleton (HQ k (∅ : Set X))
end PD04
/-- Original bounded PD04: chart top/above groups, original oriented local point readbacks and rationalization, and a strong radial witness. The three classes are fixed native signed cube chains; none is a chosen generator input. -/
structure PD04Data : Prop where
  positive4 : PD04.AtDimension 4 PD04.literalFourClass
  positive8 : PD04.AtDimension 8 PD04.literalEightClass
  positive2 : PD04.AtDimension 2 PD04.literalPlaneTwo
  emptySupport : PD04.EmptyCase
namespace PD04
theorem actual : PD04Data := by
  constructor
  · intro X top t2 e K kc src st ne
    obtain ⟨c,h,_⟩ := four_true_local_calibration
    exact calibrated_chart_packet 2 (by simp [V]) _ c h e kc src st ne
  · intro X top t2 e K kc src st ne
    obtain ⟨c,h,_⟩ := eight_true_local_calibration
    exact calibrated_chart_packet 6 (by simp [V]) _ c h e kc src st ne
  · intro X top t2 e K kc src st ne
    exact calibrated_chart_packet 0 (by simp [V]) _ orientedPlaneClock literal_plane_cube_positive e kc src st ne
  · intro X top k
    simpa [HQ] using And.intro (empty_integral_homology X k) (empty_rational_homology X k)
#print axioms actual
end PD04
end KnotHolonomy.ContractRevision20261117.SourceForward0306
