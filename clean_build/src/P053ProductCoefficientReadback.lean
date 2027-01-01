import P053E28E27Calls
import P053RawNativeAdjoint

/-! Exact native weighted adjoint readback for both original cylinders.
The previously checked E28 coefficient formula is reused with its original
clock, physical frames, inverse density, and genuine target. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff BigOperators Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets P038Geometry P038.SignedFourier

namespace P053.ProductCoefficientReadback
universe u v
theorem physicalSource_inverse
    {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : NativeMetricData A) (B : NativeAdjointData A (fun _ => V))
    (b : Module.Basis (Fin 4) ℝ A.Model) (i : A.Chart) (z : A.Model)
    (hz : z ∈ A.domain i) (v : NativeOrdered A.dimension 1 V) :
    P053E28MetricFrames.physicalSourceInverse g B b i z
      (P053E28MetricFrames.physicalSource g B b i z v) = v := by
  simp only [P053E28MetricFrames.physicalSourceInverse,
    P053E28MetricFrames.physicalSource, ContinuousLinearMap.smul_apply,
    ContinuousLinearEquiv.coe_coe, map_smul,
    ContinuousLinearEquiv.symm_apply_apply, smul_smul,
    inverse_mul_halfDensity g i z hz, halfDensity_mul_inverse g i z hz, one_smul]
end P053.ProductCoefficientReadback

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053ProductNativeGraph
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product P037ActualNative P037OrientedCharts
open P037OriginalProduct P053E28ProductFrames P053E28Weighted P053E28ActualWeights
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (D : GG41OriginalSelection x d n S hn anchor)
local notation "inA" => P037ProductOriented.incomingCylinderAtlas
local notation "outA" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "inG" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "outG" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor D
local notation "V" => P037OriginalFlat.InitialFibre x d S hS hAb anchor

theorem incoming_actual_coefficient_readback (δ : ℝ)
    (ia : IncomingChartIndex × Bool) (a : ℝ) (f : P046.SignedTests.Test 4 12)
    (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) :
    incomingPhysicalSource x d n hn S hS hAb anchor ia a z
      ((incomingOutwardBaseWeight δ).val ((inA).projection ((ia.1,a),ia.2) z) •
        nativeNormalizedAdjoint inG
          (P053.DeckConnection.actualConnection inA (fun _ => V) inG
            (P037OriginalFlat.flatCoefficients x d S hS hAb anchor inA)) ((ia.1,a),ia.2)
          (fun y => ((incomingOutwardBaseWeight δ).val
            ((inA).projection ((ia.1,a),ia.2) y))⁻¹ •
              incomingPhysicalTargetInverse x d n hn S hS hAb anchor ia a y (f y)) z) =
      P046.Composition.realDifferential
        (incomingRealLeading x d n hn S hS hAb anchor ia a)
        (incomingWeightedZero x d n hn S hS hAb anchor δ ia a) f z := by
  have h := incoming_outward_adjoint_coefficients x d n hn S hS hAb anchor
    δ ia a f z hz (f.smooth'.contDiffAt.differentiableAt (by simp))
  simpa only [incomingOutwardAdjoint, P053E28MetricFrames.localizedAdjoint,
    incomingPhysicalSource, incomingPhysicalTargetInverse, incomingRho,
    incomingOutwardBaseWeight, incomingConnection, P053.DeckConnection.actualConnection,
    map_smul] using h

theorem outgoing_actual_coefficient_readback (δ : ℝ)
    (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (f : P046.SignedTests.Test 4 12)
    (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) :
    outgoingPhysicalSource x d n hn S hS hAb anchor D ia a z
      ((outgoingOutwardBaseWeight x d n hn δ).val ((outA).projection ((ia.1,a),ia.2) z) •
        nativeNormalizedAdjoint outG
          (P053.DeckConnection.actualConnection outA (fun _ => V) outG
            (P037OriginalFlat.flatCoefficients x d S hS hAb anchor outA)) ((ia.1,a),ia.2)
          (fun y => ((outgoingOutwardBaseWeight x d n hn δ).val
            ((outA).projection ((ia.1,a),ia.2) y))⁻¹ •
              outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D ia a y (f y)) z) =
      P046.Composition.realDifferential
        (outgoingRealLeading x d n hn S hS hAb anchor D ia a)
        (outgoingWeightedZero x d n hn S hS hAb anchor D δ ia a) f z := by
  have h := outgoing_outward_adjoint_coefficients x d n hn S hS hAb anchor D
    δ ia a f z hz (f.smooth'.contDiffAt.differentiableAt (by simp))
  simpa only [outgoingOutwardAdjoint, P053E28MetricFrames.localizedAdjoint,
    outgoingPhysicalSource, outgoingPhysicalTargetInverse, outgoingRho,
    outgoingOutwardBaseWeight, outgoingConnection, P053.DeckConnection.actualConnection,
    map_smul] using h

#print axioms incoming_actual_coefficient_readback
#print axioms outgoing_actual_coefficient_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053ProductNativeGraph
