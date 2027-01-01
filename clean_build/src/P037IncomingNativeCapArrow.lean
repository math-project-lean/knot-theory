import P026FullArrow
import P026FullCapsLaws

/-! A change of center in the actual incoming full-native cap uses the
same ambient coordinate on the genuine intersection of the original chart
domains. Its original finite deck index is derived to be zero; arbitrary
incoming deck arrows remain nontrivial. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037NativeCapArrows
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.Reentry1004 Geometry.GG02.NormalizedFamily809
open Incoming809 P026GG28IncomingDeck
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def incomingArrow (β : ℝ) (a b : incomingCapBall) :
    P026FullBundle.Arrow x d n S hn β (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b)) where
  base := OpenPartialHomeomorph.ofSet
    ((incoming949Chart x d n S hn a).domain ∩ (incoming949Chart x d n S hn b).domain)
    ((incoming949Chart x d n S hn a).domain_open.inter (incoming949Chart x d n S hn b).domain_open)
  smooth := contDiffOn_id
  smooth_inverse := contDiffOn_id
  source := inter_subset_left
  target := inter_subset_right
  projection := fun z hz => incoming1004_projection_agrees x d n S hn a b z hz.1 hz.2

theorem incomingArrow_value (β : ℝ) (a b : incomingCapBall) (z : E4) :
    (incomingArrow x d n hn S β a b).base z=z := rfl

theorem incomingArrow_derivative (β : ℝ) (a b : incomingCapBall) (z : E4) :
    fderiv ℝ (incomingArrow x d n hn S β a b).base z=ContinuousLinearMap.id ℝ E4 :=
  fderiv_id

theorem incomingArrow_index_zero (β : ℝ) (a b : incomingCapBall)
    (z : E4) (hz : z∈(incomingArrow x d n hn S β a b).base.source) :
    (incomingArrow x d n hn S β a b).incoming.index z=0 := by
  apply (incomingArrow x d n hn S β a b).incoming.index_unique z hz 0
  exact Filter.Eventually.of_forall (fun v => (actual958_zero_apply n v).symm)

theorem incomingArrow_model_identity (anchor : Circle) (β : ℝ)
    (a b : incomingCapBall) (z : E4)
    (hz : z∈(incomingArrow x d n hn S β a b).base.source) :
    P026FullModelPieces.incoming anchor (incomingArrow x d n hn S β a b) z=
      LinearIsometryEquiv.refl ℝ AdjointModel := by
  rw [P026FullModelPieces.incoming,incomingArrow_index_zero x d n hn S β a b z hz,
    P026FullModelPieces.capAction_zero]

#print axioms incomingArrow
#print axioms incomingArrow_derivative
#print axioms incomingArrow_index_zero
#print axioms incomingArrow_model_identity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037NativeCapArrows
