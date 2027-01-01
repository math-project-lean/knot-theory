import PatchIndex036
import TopTest036
import NativeHomotopy036
import GridTests036
import TraceTerms036
import JoinedCells036
import SmoothPrimitive036
import VerticalAxis036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Knot036.Membrane
open CategoryTheory CategoryTheory.Limits Topology Set Function
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ProofContracts20261013.Classical
open DifferentialGeometry.Topology
open SourceCapBranchedCarrier SourceActualCapNormalCharts
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapSmallConePair SourceCapSignedGaussPairing001 SourcePinchedMayerNaturality001
open SourceOriginalCircleTorus001 SourceOriginalRationalTorus001
open SourceIntegralChainQInterface001 SourceOriginalClockProduct001
open SourceOriginalCubeFourClass001 SourceOriginalCubeMayerEvaluation001
open SourceOriginalCubeComplexEvaluation001 SourceAmbientLocalToSphereIso001
open SourceOriginalCubeSphereNormalization001 SourceSquarePositiveClockBoundary001
open SourceCapRawChartPair SourceSphereMembraneCycle001

open KnotHolonomy.Dots.SharedGeometry P040MP07 P040DG11 P040DG11.Coefficient DG01 DG01.RationalCap PD05 PD06 P040DG03 P040DG06 DG07 Metric

variable (Y : TopCat) (e : Y → OpenPartialHomeomorph Y E4) {T : Set (Y × Y)}
    (G : NormalFiberGeometry Y e T) (p : Y)

def secondNormal : C(E4,Y) :=
  let f : C(E4,↥T) := normalFiber Y e G p
  ⟨fun w => (f w).val.2, continuous_snd.comp (continuous_subtype_val.comp f.continuous)⟩

theorem normal_avoid : MapsTo (secondNormal Y e G p) {(0:E4)}ᶜ {p}ᶜ := by
  intro w hw h
  exact normalFiber_off_zero Y e G p hw (Eq.symm (show secondNormal Y e G p w = p from h))

theorem normal_positive [T2Space Y] (hp : ∀ q, q ∈ (e q).source) :
    supportMap coeff 4 {0} {p} (secondNormal Y e G p) (normal_avoid Y e G p) unitFour =
    chartPointClass (E:=E4) 4 (e p) p (hp p) PD04.literalFourClass := by
  let f := secondNormal Y e G p
  let g : OpenPartialHomeomorph Y E4 := e p
  let r := G.radius p
  have hr : 0 < r := G.radius_pos p
  have hz : f 0 = p := congrArg Prod.snd (normalFiber_zero Y e hp G p)
  refine positive_local f p (normal_avoid Y e G p) hz g (hp p)
    (r • ContinuousLinearMap.id ℝ E4) ?_ ?_
  · change 0 < LinearMap.det (r • (LinearMap.id : E4 →ₗ[ℝ] E4))
    rw [LinearMap.det_smul,LinearMap.det_id]
    positivity
  have hd : HasFDerivAt (fun v : E4 => g p + r • v) (r • ContinuousLinearMap.id ℝ E4) 0 :=
    ((ContinuousLinearMap.hasFDerivAt (r • ContinuousLinearMap.id ℝ E4))).const_add _
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [clamp_near] with w hw
  change g (f w) = g p + r • w
  exact (show g (f w) = g p + r • (show C(E4,E4) from clamped4) w from
    normalFiber_coordinate Y e G p w).trans (congrArg (fun u => g p + r • u) hw)

#print axioms secondNormal
#print axioms normal_avoid
#print axioms normal_positive
end Knot036.Membrane
end
