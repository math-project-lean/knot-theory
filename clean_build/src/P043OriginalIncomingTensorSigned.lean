import P043OriginalIncomingActiveDeck
import P043OriginalIncomingSignedGauge
import P043RotationPhysicalCylinderCutoff

/-! Every slot of the actual original incoming tensor obeys the finite
signed law.  Its support cutoff descends to the unchanged physical
cylinder quotient, and the original point is fixed by that same action. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingTensorSigned
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck P043RotationPhysicalCutoff
open P043OriginalIncomingCylinderTensor P043OriginalIncomingActiveDeck
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (pos : PositiveNormalConvention S) (D26 : GG26Data x d S hS hAb anchor)
  (tau : capAttachmentTimeOpen x d)
local notation "J" => SphereTimeModel
local notation "VT" => Model 3×ℝ
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "rho" => signedTransport x d S hS hAb anchor D26

include pos in
theorem inverseColour_signed (k : ZMod n) (p : active) (A : AdjointModel) :
    inverseColour x d n S hS hAb anchor hR tau (move n k p) A=
      rho k (inverseColour x d n S hS hAb anchor hR tau p A) := by
  change initialFrame S hS hAb anchor
    (Geometry.P012IncomingFrame.inverseOperator x d S hS anchor hR hAb
      (reference x d tau (move n k p))
      (P026Ordinary.actualGlobalToEndFrame S.bundle false
        (point x d n S (move n k p)) A))=_
  rw [reference_move,point_move]
  exact P043OriginalIncomingSignedGauge.inverse_finite_signed
    x d S hS hAb anchor hR pos D26 (reference x d tau p) k _

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

include pos in
theorem regularTensor_signed (k : ZMod n) (p : active) (v : Fin r→VT) :
    regularTensor x d n S hS hAb anchor hR tau R s (move n k p)
      (fun a=>mfderiv J J (F k) p.val (v a))=
      rho k (regularTensor x d n S hS hAb anchor hR tau R s p v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hd := point_derivative n x d S k p
  let w : Fin r→Model 4 := fun a=>mfderiv J (𝓡 4) (point x d n S) p (v a)
  let w' : Fin r→Model 4 := fun a=>mfderiv J (𝓡 4) (point x d n S) (move n k p)
    (mfderiv J J (F k) p.val (v a))
  have hv : w'=w := by
    funext a
    exact congrArg (fun L : VT→L[ℝ]Model 4=>L (v a)) hd
  let readModel : Complement S.completion→(Fin r→Model 4)→AdjointModel := fun q slots=>
    (P026Ordinary.actualOriginalFrame S.bundle q).symm (physicalTensor S R s q slots)
  have hslots := congrArg
    (fun slots : Fin r→Model 4=>readModel (point x d n S (move n k p)) slots) hv
  have hpoint := congrArg (fun q : Complement S.completion=>readModel q w)
    (point_move n x d S k p)
  have hmodel := hslots.trans hpoint
  have hleft := regularTensor_apply x d n S hS hAb anchor hR tau R s
    (move n k p) (fun a=>mfderiv J J (F k) p.val (v a))
  have hright := regularTensor_apply x d n S hS hAb anchor hR tau R s p v
  have hcolour := congrArg (inverseColour x d n S hS hAb anchor hR tau (move n k p)) hmodel
  have hsign := inverseColour_signed
    x d n S hS hAb anchor hR pos D26 tau k p (readModel (point x d n S p) w)
  have hfinish := hleft.trans (hcolour.trans (hsign.trans (congrArg (rho k) hright).symm))
  exact hfinish

variable (hn : 0<n) (B : GG41OriginalSelection x d n S hn anchor)

theorem g_signed (k : ZMod n) (p : UnitS3×ℝ) :
    gIncoming x d n S hn anchor B (F k p)=gIncoming x d n S hn anchor B p := by
  rw [incoming_g_physical,incoming_g_physical,
    P043PhysicalCylinderProjection.Incoming.projection_deck]

include pos in
theorem tensor_signed (k : ZMod n) (p : UnitS3×ℝ) (v : Fin r→VT) :
    tensor x d n S hS hAb anchor hR tau R s hn B (F k p)
      (fun a=>mfderiv J J (F k) p (v a))=
      rho k (tensor x d n S hS hAb anchor hR tau R s hn B p v) := by
  classical
  by_cases hp : p∈active
  · let p' : active := ⟨p,hp⟩
    have hleft := tensor_active x d n S hS hAb anchor hR tau R s hn B (move n k p')
    have hright := tensor_active x d n S hS hAb anchor hR tau R s hn B p'
    have hl := congrArg
      (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin r=>VT) V0=>
        T (fun a=>mfderiv J J (F k) p (v a))) hleft
    have hr := congrArg
      (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin r=>VT) V0=>rho k (T v)) hright
    have hl' : tensor x d n S hS hAb anchor hR tau R s hn B (F k p)
        (fun a=>mfderiv J J (F k) p (v a)) =
        gIncoming x d n S hn anchor B (F k p) •
          regularTensor x d n S hS hAb anchor hR tau R s (move n k p')
            (fun a=>mfderiv J J (F k) p (v a)) := by
      simpa only [move_value n k p',ContinuousMultilinearMap.smul_apply] using hl
    calc
      tensor x d n S hS hAb anchor hR tau R s hn B (F k p)
          (fun a=>mfderiv J J (F k) p (v a)) =
          gIncoming x d n S hn anchor B (F k p) •
            regularTensor x d n S hS hAb anchor hR tau R s (move n k p')
              (fun a=>mfderiv J J (F k) p (v a)) := hl'
      _ = gIncoming x d n S hn anchor B p •
          rho k (regularTensor x d n S hS hAb anchor hR tau R s p' v) := by
        rw [g_signed x d n S anchor hn B,
          regularTensor_signed x d n S hS hAb anchor hR pos D26 tau R s k p' v]
      _ = rho k (gIncoming x d n S hn anchor B p •
          regularTensor x d n S hS hAb anchor hR tau R s p' v) := (map_smul (rho k) _ _).symm
      _ = rho k (tensor x d n S hS hAb anchor hR tau R s hn B p v) := hr.symm
  · have hq : F k p∉active := by
      intro hq
      have h := maps_active n (-k) hq
      rw [←P043PhysicalCylinderProjection.Incoming.action_add,
        neg_add_cancel,P043PhysicalCylinderProjection.Incoming.action_zero] at h
      exact hp h
    simp only [tensor,dif_neg hp,dif_neg hq,ContinuousMultilinearMap.zero_apply,map_zero]

#print axioms tensor_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingTensorSigned
