import P043OriginalOutgoingActiveDeck
import P043OriginalOutgoingSignedGauge
import P043RotationPhysicalCylinderCutoff


/-! Every ordered slot of the actual outgoing original tensor obeys the
same finite signed action used by the literal physical cylinder quotient.
The physical point, tangent slots and original cutoff have exact readings. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingTensorSigned
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapEndFrame
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck P043RotationPhysicalCutoff
open P043OriginalOutgoingCylinderTensor P043OriginalOutgoingActiveDeck
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P039FlatSignedSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (D26 : GG26Data x d S hS hAb anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "VT" => BoundaryCoord×ℝ
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "rho" => signedTransport x d S hS hAb anchor D26

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

include hPositive in
theorem regularTensor_signed (k : ZMod n) (p : active x d n) (v : Fin r→VT) :
    regularTensor x d n S hS hAb anchor R s (move x d n hn k p)
      (fun a=>mfderiv J J (F k) p.val (v a))=
      rho k (regularTensor x d n S hS hAb anchor R s p v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hd := point_derivative x d n hn S k p
  let w : Fin r→Model 4 := fun a=>mfderiv J (𝓡 4) (point x d n S) p (v a)
  let w' : Fin r→Model 4 := fun a=>mfderiv J (𝓡 4) (point x d n S) (move x d n hn k p)
    (mfderiv J J (F k) p.val (v a))
  have hv : w'=w := by
    funext a
    exact congrArg (fun L : VT→L[ℝ]Model 4=>L (v a)) hd
  let readModel : Complement S.completion→(Fin r→Model 4)→AdjointModel := fun q slots=>
    (P026Ordinary.actualOriginalFrame S.bundle q).symm (physicalTensor S R s q slots)
  have hslots := congrArg
    (fun slots : Fin r→Model 4=>readModel (point x d n S (move x d n hn k p)) slots) hv
  have hpoint := congrArg (fun q : Complement S.completion=>readModel q w)
    (point_move x d n hn S k p)
  have hmodel := hslots.trans hpoint
  have hleft := regularTensor_inverseColour x d n S hS hAb anchor R s
    (move x d n hn k p) (fun a=>mfderiv J J (F k) p.val (v a))
  have hright := regularTensor_inverseColour x d n S hS hAb anchor R s p v
  have hcolour := congrArg (inverseColour x d n S hS hAb anchor (move x d n hn k p)) hmodel
  have hsign := P043OriginalOutgoingSignedGauge.inverseColour_signed
    x d n S hS hAb hPositive anchor hn D26 k p (readModel (point x d n S p) w)
  have hfinish := hleft.trans (hcolour.trans (hsign.trans (congrArg (rho k) hright).symm))
  exact hfinish

variable (B : GG41OriginalSelection x d n S hn anchor)

theorem g_signed (k : ZMod n) (p : Y×ℝ) :
    gOutgoing x d n S hn anchor B (F k p)=gOutgoing x d n S hn anchor B p := by
  rw [outgoing_g_physical,outgoing_g_physical,
    P043PhysicalCylinderProjection.Outgoing.projection_deck]

include hPositive in
theorem tensor_signed (k : ZMod n) (p : Y×ℝ) (v : Fin r→VT) :
    tensor x d n S hS hAb anchor R s hn B (F k p)
      (fun a=>mfderiv J J (F k) p (v a))=
      rho k (tensor x d n S hS hAb anchor R s hn B p v) := by
  classical
  by_cases hp : p∈active x d n
  · let p' : active x d n := ⟨p,hp⟩
    have hleft := tensor_active x d n S hS hAb anchor R s hn B (move x d n hn k p')
    have hright := tensor_active x d n S hS hAb anchor R s hn B p'
    have hl := congrArg
      (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin r=>VT) V0=>
        T (fun a=>mfderiv J J (F k) p (v a))) hleft
    have hr := congrArg
      (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin r=>VT) V0=>rho k (T v)) hright
    calc
      tensor x d n S hS hAb anchor R s hn B (F k p)
          (fun a=>mfderiv J J (F k) p (v a)) =
          gOutgoing x d n S hn anchor B (F k p) •
            regularTensor x d n S hS hAb anchor R s (move x d n hn k p')
              (fun a=>mfderiv J J (F k) p (v a)) := hl
      _ = gOutgoing x d n S hn anchor B p •
          rho k (regularTensor x d n S hS hAb anchor R s p' v) := by
        rw [g_signed x d n S anchor hn B,
          regularTensor_signed x d n S hS hAb hPositive anchor hn D26 R s k p' v]
      _ = rho k (gOutgoing x d n S hn anchor B p •
          regularTensor x d n S hS hAb anchor R s p' v) := (map_smul (rho k) _ _).symm
      _ = rho k (tensor x d n S hS hAb anchor R s hn B p v) := hr.symm
  · have hq : F k p∉active x d n := by
      intro hq
      have h := maps_active x d n hn (-k) hq
      rw [←P043PhysicalCylinderProjection.Outgoing.action_add,
        neg_add_cancel,P043PhysicalCylinderProjection.Outgoing.action_zero] at h
      exact hp h
    simp only [tensor,dif_neg hp,dif_neg hq,ContinuousMultilinearMap.zero_apply,map_zero]

#print axioms tensor_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingTensorSigned
