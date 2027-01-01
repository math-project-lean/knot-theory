import K036IncomingMassChart
import CylinderTargetInverse
import RightBackEnergy
import RetainedClosedOutside
import CapClosedSquare
import TangentEvaluation036
import PureTerms036
import NativeCube036
import OpenComparison036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff BigOperators
namespace Knot036.Box
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {n : ℕ}

variable (N : NativeAtlasData M) (i : N.Chart) (b : N.Model)
    (L : IF01.Coordinates 4 →L[ℝ] N.Model)
    (hm : MapsTo (fun y => b + L y) (Icc 0 1) (N.domain i))

private theorem box_q_generator (k : ℕ) (s : integralSingularSimplex k M) :
    originalQChain k (integralSimplexChain k s) = cell s (ULift.up 1) := by
  rw [SC20946.originalQChain_eq_current]
  exact SC20Actual.originalIntegerQDegree_on_simplex k s

theorem integer_box :
    boxChain N i b L hm =
      originalQChain 4 (((integralSingularChainMap (boxMap N i b L hm)).f 4).hom PD06.fourActual) := by
  unfold boxChain PD06.fourActual ExceptionalPairing.cubeChain
  simp only [map_sum, map_zsmul, integralSimplexChain_map, box_q_generator]
  rfl

theorem basis_box :
    boxChain N i b L hm =
      ((DG01.RationalCap.basisCoefficientChain M).f 4).hom (((integralSingularChainMap (boxMap N i b L hm)).f 4).hom PD06.fourActual) := by
  unfold boxChain PD06.fourActual ExceptionalPairing.cubeChain
  simp only [map_sum, map_zsmul, integralSimplexChain_map, DG01.RationalCap.basisCoefficientChain_generators]
  rfl

#print axioms basis_box
#print axioms integer_box

end Knot036.Box

end
