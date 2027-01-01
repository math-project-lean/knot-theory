import P030OutgoingNativeHodgeContinuation
import P030OutgoingActualSignedHodge

/-! CP035 B: the physical regular identity of CP034 in a fixed native
Hausdorff target, for every authentic GG29 ordinary patch on the same
chart. This is source only and waits for CP034 A/B and the sign audit. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapDivisor001
open SourceActualCapOrdinaryMetric001 SourceActualCapProjectionMetric001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers P026GG29Ordinary GG28Construction P026Hodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
local instance p030OutgoingRegularNativeNormalizationInst1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p030OutgoingRegularNativeNormalizationInst2 : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p030OutgoingRegularNativeNormalizationInst3 : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

variable (Q : C0 x d n S hn anchor)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (P : Patch Q.D7) (q : actual962FullPiece x d n)
  (hq : Q.D7.charts.finite.index P.index = .inl q) (z : E4) (hzP : z ∈ P.map.source)

local notation "D29" => (P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hR).D29
local notation "Vsel" => selectedFibre x d n S hS hAb anchor hn Q.D7 P.index
local notation "Vord" => (D29).ordinaryBundle.Fiber (P.map z)
local notation "J" => outgoingPatchNativeJacobian x d n S hn anchor Q P q hq z hzP
local notation "post" => outgoingPostedTwoForm x d n S hn anchor Q hS hAb pos hR P q hq z hzP
local notation "Hstar" => (originalSelectedHodge x d n S hS hAb anchor hn Q).star P.index z
local notation "e" => selectedBasis x d n S hn Q.D7
local notation "L" => outgoingNativeInitialFrame x d n S hn anchor Q hS hAb P.index

/-- The actual GG29 ordinary colour is read back into the same original
GG26 cap fibre using the literal original patch coordinates and frame. -/
def outgoingOrdinaryInitialRead : Vord ≃ₗᵢ[ℝ] V S hS hAb anchor :=
  (P026GG29CapReadout.modelCoordinates D29 P (P.map z)).trans (initialFrame S hS hAb anchor)

include hzP in
theorem outgoingOrdinaryInitialRead_exact (a : Vsel) :
    outgoingOrdinaryInitialRead x d n S hn anchor Q hS hAb pos hR P z
      ((D29).ordinaryFibreReadout P (P.map z) a) = L a := by
  change initialFrame S hS hAb anchor
    (P026GG29CapReadout.modelCoordinates D29 P (P.map z)
      ((D29).ordinaryFibreReadout P (P.map z) a)) = _
  rw [P026GG29CapReadout.modelCoordinates_read,
    (D29).ordinaryFibreReadout_coordinates P (P.map z) (P.map.map_source hzP)]
  rfl

/-- Pull back the independently calibrated physical Hodge coefficients to
the original native tangent slots BEFORE taking any axis limit. Authentic
ordinary patches on one chart yield the same fixed-target coefficients.
The frame on the right is not a trivialization of the raw quotient. -/
theorem outgoingRegularGP01Pullback_agrees_nativeContinuation
    (U : NativeAlternating 4 2 Vsel) :
    ∃ (l : E4 → outgoingComplementOpen x d) (T : E4 ≃L[ℝ] E4),
      let b : ClosedBall4 := actualOutgoingClosedBallPoint x d (l z)
      let B : E4 →L[ℝ] E4 →L[ℝ] ℝ := capDownstairsMetric x d n hn Q.g b
      let M : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
        B.bilinearComp T.symm.toContinuousLinearMap T.symm.toContinuousLinearMap
      b = capBranchedProjection x d n (P026GG28CapGlobalOutgoing.physicalLift x d n S hn q z) ∧
      (fun k => outgoingOrdinaryInitialRead x d n S hn anchor Q hS hAb pos hR P z
        (actualTwoFormCoefficientPullback (baseMatrix e J)
          ((-1 : ℝ) • tensorHodgeCoefficients e M (post U)) k)) =
        actualTwoFormFrameCoefficient
          (outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb P.index z U) e := by
  obtain ⟨l, T, hb, _hDerivative, _hMetric, hSigned⟩ :=
    outgoingPostedHodgeCoefficients_exact x d n S hn anchor Q hS hAb pos hR P q hq z hzP U
  refine ⟨l, T, hb, ?_⟩
  have hpost (u v : E4) :
      post (Hstar U) ![J u,J v] = (D29).ordinaryFibreReadout P (P.map z) ((Hstar U) ![u,v]) := by
    have hp : (fun j : Fin 2 => J (![u,v] j)) = ![J u,J v] := by
      funext j
      fin_cases j <;> rfl
    have ht := outgoingPostedTwoForm_true_slots x d n S hn anchor Q hS hAb pos hR
      P q hq z hzP (Hstar U) ![u,v]
    exact (congrArg (fun w : Fin 2 → E4 => post (Hstar U) w) hp.symm).trans ht
  let A := ((D29).ordinaryFibreReadout P (P.map z)).toContinuousLinearEquiv.toContinuousLinearMap
  have hr := actualCoefficients_covariant e J A (Hstar U) (post (Hstar U)) hpost
  have hfinal : (fun k => outgoingOrdinaryInitialRead x d n S hn anchor Q hS hAb pos hR P z
      (actualTwoFormCoefficientPullback (baseMatrix e J)
        (actualTwoFormFrameCoefficient (post (Hstar U)) e) k)) =
      actualTwoFormFrameCoefficient
        (outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb P.index z U) e := by
    funext k
    exact (congrArg (fun w : Vord =>
      outgoingOrdinaryInitialRead x d n S hn anchor Q hS hAb pos hR P z w)
      (congrFun hr k)).trans
      (outgoingOrdinaryInitialRead_exact x d n S hn anchor Q hS hAb pos hR P z hzP
        (actualTwoFormFrameCoefficient (Hstar U) e k))
  exact (congrArg (fun c : Fin 6 → Vord => fun k =>
    outgoingOrdinaryInitialRead x d n S hn anchor Q hS hAb pos hR P z
      (actualTwoFormCoefficientPullback (baseMatrix e J) c k)) hSigned.symm).trans hfinal

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
