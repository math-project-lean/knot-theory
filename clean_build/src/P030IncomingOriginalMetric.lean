import P030ExactIncomingPhysicalRay
import P030ExactSelectedHodgeLaws

/-! The actual incoming full native source is the original smooth incoming
ball, with its original averaged global metric. Its genuine chart inverse
differential is used in both D8 tensor slots, including on the source axis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext P026Hodge GG28Construction
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceOpenInclusionSmooth001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open ASDNormalConventions ASDCharacteristicNumbers

abbrev incomingOriginalChart (center : incomingCapBall) :=
  (openInclusionPartialDiffeomorph (𝓡 4) incomingCapBall center).symm

def incomingOriginalTangent (center : incomingCapBall) (z : E4)
    (hz : z ∈ (incomingOriginalChart center).source) :
    E4 ≃L[ℝ] TangentSpace (𝓡 4) (incomingOriginalChart center z) :=
  ((incomingOriginalChart center).isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hz).mfderivToContinuousLinearEquiv (by simp)

theorem incomingOriginalTangent_coe (center : incomingCapBall) (z : E4)
    (hz : z ∈ (incomingOriginalChart center).source) :
    (incomingOriginalTangent center z hz).toContinuousLinearMap =
      mfderiv (𝓡 4) (𝓡 4) (incomingOriginalChart center) z :=
  ((incomingOriginalChart center).isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hz).mfderivToContinuousLinearEquiv_coe (by simp)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0 < n) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)

theorem incomingOriginalChart_source (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    z ∈ (incomingOriginalChart center).source := by
  rw [GG07Data.literal_domain] at hz
  change z ∈ (normalized809Family x d n S hn Q.D7.charts.beta
    (Q.D7.charts.finite.index i)).domain at hz
  rwa [hi] at hz

/-- Literal original full native incoming metric in both true inverse-chart
tangent slots. No deletion of the source axis occurs in this equality. -/
theorem incomingOriginalFullMetric (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center)) (z v w : E4) :
    Q.D8.metric.tensor i z v w =
      (incomingGlobalMetric x d S hS hn).tensor (incomingOriginalChart center z)
        (mfderiv (𝓡 4) (𝓡 4) (incomingOriginalChart center) z v)
        (mfderiv (𝓡 4) (𝓡 4) (incomingOriginalChart center) z w) := by
  rw [Q.D8.actualTensor]
  simp only [GG08Reentry1034.selected1034Tensor, hi]
  rw [incomingGlobalMetric_tensor]
  rfl

theorem incomingOriginalFullMetric_equiv (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) (v w : E4) :
    let hz' := incomingOriginalChart_source x d n S hn anchor Q i center hi z hz
    Q.D8.metric.tensor i z v w =
      (incomingGlobalMetric x d S hS hn).tensor (incomingOriginalChart center z)
        (incomingOriginalTangent center z hz' v)
        (incomingOriginalTangent center z hz' w) := by
  dsimp only
  rw [← ContinuousLinearEquiv.coe_coe, incomingOriginalTangent_coe]
  exact incomingOriginalFullMetric x d n S hS hn anchor Q i center hi z v w

#print axioms incomingOriginalTangent
#print axioms incomingOriginalTangent_coe
#print axioms incomingOriginalChart_source
#print axioms incomingOriginalFullMetric
#print axioms incomingOriginalFullMetric_equiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
