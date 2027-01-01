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
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits MeasureTheory
open scoped Topology Simplicial ContDiff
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

private def nativeChamber (π : Equiv.Perm (Fin 4)) :
    (nativeSSet N).obj (Opposite.op ⦋4⦌) :=
  ⟨chamber N i b L hm π, smooth_chamber N i b L hm π⟩

private theorem nativeChamber_integral (I : OX04Input N) (a : InvariantForm N 4)
    (π : Equiv.Perm (Fin 4)) :
    OX07.simplexIntegral N I 4 (nativeChamber N i b L hm π) a =
      coefficientIntegral 4 (originalChamberPullback π (formOnBox N i b L a)) := by
  let s := nativeChamber N i b L hm π
  let D := L.comp (originalChamberDerivative π)
  let F (y : IF01.Coordinates 4) : N.Model := b + D y
  let U := F ⁻¹' N.domain i
  have hF : ContDiff ℝ ∞ F := contDiff_const.add D.contDiff
  have hU : IsOpen U := (N.domain_open i).preimage hF.continuous
  have hMem (y : IF01.Coordinates 4) (hy : y ∈ IF01.coordinateSimplex 4) : y ∈ U :=
    hm (originalChamber_mem_cube π y hy)
  have hLift (y : IF01.Coordinates 4) (hy : y ∈ IF01.coordinateSimplex 4)
      (_ : y ∈ U) :
      N.projection i (F y) =
        (TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op ⦋4⦌) s.val)
          (affineSimplexPoint 4 y hy) := by
    change N.projection i (F y) =
      spl (chamber N i b L hm π) (affineSimplexPoint 4 y hy)
    have hTail := barycentricTail_affineSimplexPoint 4 y hy
    exact ((chamber_read N i b L hm π (affineSimplexPoint 4 y hy)).trans
      (congrArg (fun z => N.projection i (b + L (originalChamberDerivative π z))) hTail)).symm
  have hRead := pullbackCoefficient_readback N I 4 4 s a
  have hDerivative (y : IF01.Coordinates 4) : fderiv ℝ F y = D :=
    (D.hasFDerivAt.const_add b).fderiv
  change coefficientIntegral 4 (pullbackCoefficient N I 4 4 s a) = _
  apply coefficientIntegral_congr 4 _ _
  intro y hy
  have h := hRead i U hU F hF.contDiffOn (fun _ hz => hz) hLift y hy (hMem y hy)
  rw [hDerivative y] at h
  exact h

theorem box_evaluation (I : OX04Input N) (a : InvariantForm N 4)
    (c : SC20Actual.Cochain (OX07.ordinarySSet (M := M)) 4)
    (hc : cochainPullback (nativeInclusion N) 4 c = OX07.integration N I 4 a) :
    c.hom (boxChain N i b L hm) =
      ∫ y in Icc (0 : IF01.Coordinates 4) 1,
        formOnBox N i b L a y (Pi.basisFun ℝ (Fin 4)) := by
  have hContinuous : ContinuousOn
      (fun y => formOnBox N i b L a y (Pi.basisFun ℝ (Fin 4))) (Icc 0 1) := by
    change ContinuousOn
      (fun y => a.coefficient i (b + L y) (fun j => L ((Pi.basisFun ℝ (Fin 4)) j))) (Icc 0 1)
    exact (((a.smooth i).continuousOn).comp
      (continuous_const.add L.continuous).continuousOn hm).eval_const _
  have hChamber (π : Equiv.Perm (Fin 4)) :
      c.hom (cell (chamber N i b L hm π) (ULift.up 1)) =
        coefficientIntegral 4 (originalChamberPullback π (formOnBox N i b L a)) := by
    let s := nativeChamber N i b L hm π
    calc
      _ = simplexValue (nativeSSet N) 4 (cochainPullback (nativeInclusion N) 4 c) s := by
        rw [simplexValue_pullback] <;> rfl
      _ = OX07.simplexIntegral N I 4 s a := by
        rw [hc]
        exact OX07.integration_generator N I 4 a s
      _ = _ := nativeChamber_integral N i b L hm I a π
  unfold boxChain
  rw [map_sum]
  calc
    _ = ∑ π : Equiv.Perm (Fin 4), (π.sign : ℤ) •
        coefficientIntegral 4 (originalChamberPullback π (formOnBox N i b L a)) := by
      refine Finset.sum_congr rfl (fun π _ => ?_)
      rw [map_zsmul, hChamber π]
    _ = _ := original_cube_integral_on _ hContinuous

#print axioms box_evaluation

end Knot036.Box
end
