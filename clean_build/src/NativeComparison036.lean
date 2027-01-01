import ProjectedHomotopy036
import K036IncomingMassChart
import CylinderTargetInverse
import RightBackEnergy
import RetainedClosedOutside
import CapClosedSquare
import PrismAffine036
import LiftCycle036
import NativeHomotopy036
import TangentEvaluation036
import PureTerms036
import OpenComparison036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Chains
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {n : ℕ}

theorem relative_fill [T2Space M] [CompactSpace M] (B : NativeAtlasLaws N)
    (L : isLinearAtlas N) (n : ℕ) (W : Set M) (hW : IsOpen W) : capOk N W n := by
  refine open_comparison N ?_ n W hW
  intro V hv p hp
  obtain ⟨i,a,ha,rfl⟩ := N.covers p
  obtain ⟨r, hr, hB, hV, T, H, h⟩ := projected_homotopy L i a ha V hv hp
  have hm := radial_prism B i a hB H h
  exact ⟨N.projection i '' Metric.ball a r,
    N.projection_open i _ Metric.isOpen_ball hB,⟨a,Metric.mem_ball_self hr,rfl⟩,hV,
    move_cap H hm⟩

theorem native_four [T2Space M] [CompactSpace M] (B : NativeAtlasLaws N)
    (L : isLinearAtlas N)
    (u : ((OX07.ordinarySSet (M:=M)).chainComplex rationalCoeff).homology 4) :
    ∃ z : ((SC24.nativeSSet N).chainComplex rationalCoeff).cycles 4,
      (((OX07.ordinarySSet (M:=M)).chainComplex rationalCoeff).homologyπ 4).hom
        (OX07.nativeCycleImage N 4 z) = u :=
  cycle_surj N (relative_fill B L 4 univ isOpen_univ) u

#print axioms relative_fill
#print axioms native_four
end Knot036.Chains
end
