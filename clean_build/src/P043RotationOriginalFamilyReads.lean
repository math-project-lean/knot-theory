import P026FullFamily

/-! Literal retained/ordinary branches of the preserved original full
coefficient family, exposed without unfolding the entire six-output packet. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalFamilyReads
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open P026FullBundle
universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ} [NeZero n]
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (g : CapFilledCarrier x d n→ E4→L[ℝ]E4→L[ℝ]ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D20 : GG20Data x d S anchor)

theorem noncap {i j : P026NoncapBundle.Index x d n S}
    (A : Arrow x d n S hn β (.inr (.inr i)) (.inr (.inr j))) (z : E4) :
    (P026FullTransition.family g D5 hS hAb pos anchor hR D20).E A z=A.noncap.transition z := by
  rcases i with ⟨p,a⟩ | ⟨p,a⟩ <;> rcases j with ⟨q,b⟩ | ⟨q,b⟩ <;> rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalFamilyReads
