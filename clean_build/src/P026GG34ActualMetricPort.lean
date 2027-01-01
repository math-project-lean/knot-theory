import P026HodgeTensorPort
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG08

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (gcap : ∀ _z : CapFilledCarrier x d n, Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (V : D7.native.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData D7.native V)
  (R : NativeAlternatingTensorData D7.native V B 2)

/-- Literal Euclidean coordinate basis on the UNCHANGED GG07 four-model. -/
def selectedBasis : Module.Basis (Fin 4) ℝ D7.native.Model :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

/-- Material GG34 call: every actual GG07 arrow, actual GG08 metric and
orientation, and the actual new GG29 all-slot tensor/fibre transport. -/
theorem actual_GG34_arrow (a : D7.native.Arrow) (z : D7.native.Model)
    (hz : z ∈ D7.native.arrowDomain a)
    (T : NativeAlternating D7.native.dimension 2 (V (D7.native.sourceChart a))) :
    actualTwoFormCoefficientPullback (baseMatrix (selectedBasis x d n S hn D7) (D7.native.derivative a z))
      (tensorHodgeCoefficients (selectedBasis x d n S hn D7)
        (D8.metric.tensor (D7.native.targetChart a) (D7.native.arrow a z))
        (R.toNativeLinearTransport.overlap a z T)) =
      fun k => B.transition a z
        (tensorHodgeCoefficients (selectedBasis x d n S hn D7)
          (D8.metric.tensor (D7.native.sourceChart a) z) T k) :=
  native_inverseGram_arrow D7.native D7.laws D8.metric V B R
    (selectedBasis x d n S hn D7) a z hz T

theorem actual_GG34_deck (i : D7.native.Chart) (k : ZMod (D7.native.order i))
    (z : D7.native.Model) (hz : z ∈ D7.native.domain i)
    (T : NativeAlternating D7.native.dimension 2 (V i)) :
    actualTwoFormCoefficientPullback (baseMatrix (selectedBasis x d n S hn D7) (D7.native.deckDerivative i k z))
      (tensorHodgeCoefficients (selectedBasis x d n S hn D7)
        (D8.metric.tensor i (D7.native.deck i k z))
        (R.toNativeLinearTransport.deck i k z T)) =
      fun j => B.deck i k
        (tensorHodgeCoefficients (selectedBasis x d n S hn D7) (D8.metric.tensor i z) T j) :=
  native_inverseGram_deck D7.native D7.laws D8.metric V B R
    (selectedBasis x d n S hn D7) i k z hz T

/-- This invocation uses the prescribed physical metric tensor exactly. -/
theorem actual_GG34_metric_readback :
    D8.metric.tensor = _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GG08Reentry1034.selected1034Tensor x d n S hn gcap D7 :=
  D8.actualTensor

#print axioms actual_GG34_arrow
#print axioms actual_GG34_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
end
