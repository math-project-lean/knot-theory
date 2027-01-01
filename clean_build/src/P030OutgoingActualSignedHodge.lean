import P030OutgoingActualTensorSlots
import P030ExactOutgoingGP01NormalizedMetricVolume
import P030ExactSelectedHodgeLaws
import P030InverseGramHodgeNegativePullback
import P030SignedHodgeCoefficientTransport

/-! CP034 B. Source only. Exact regular-outgoing proof tying actual original H
to the GP01-signed inverse Gram formula, on the same GG29 tensor and same
CP033 cap point. The negative algebra input requires prior independent
acceptance before B can be considered for a guarded native build. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff Matrix BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GP01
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
open P026GG29Ordinary GG28Construction P026Hodge
open ASDNormalConventions ASDCharacteristicNumbers

attribute [local instance]
  KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas.actualBallChartedSpace

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)

local instance p030OutgoingActualSignedHodgeInst1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p030OutgoingActualSignedHodgeInst2 : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p030OutgoingActualSignedHodgeInst3 : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

variable (Q : C0 x d n S hn anchor)
  (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (P : Patch Q.D7) (q : actual962FullPiece x d n)
  (hq : Q.D7.charts.finite.index P.index = .inl q)
  (z : E4) (hzP : z ∈ P.map.source)

local notation "D29" => (P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hR).D29
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "Vsel" => F P.index
local notation "Vord" => (D29).ordinaryBundle.Fiber (P.map z)
local notation "J" => outgoingPatchNativeJacobian x d n S hn anchor Q P q hq z hzP
local notation "post" => outgoingPostedTwoForm x d n S hn anchor Q hS hAb pos hR P q hq z hzP
local notation "Hstar" => (originalSelectedHodge x d n S hS hAb anchor hn Q).star P.index z
local notation "basis4" => selectedBasis x d n S hn Q.D7

private theorem outgoingPostedTwoForm_pair_slots (U : NativeAlternating 4 2 Vsel)
    (v w : E4) :
    post U ![J v, J w] = (D29).ordinaryFibreReadout P (P.map z) (U ![v,w]) := by
  have hv : (fun j : Fin 2 => J (![v,w] j)) = ![J v,J w] := by
    funext j
    fin_cases j <;> rfl
  have ht := outgoingPostedTwoForm_true_slots
    x d n S hn anchor Q hS hAb pos hR P q hq z hzP U ![v,w]
  exact (congrArg (fun w : Fin 2 → E4 => post U w) hv.symm).trans ht

/-- Actual GG29 transport of the same native Hodge output has precisely the
six coefficients of the GP01-oriented star at the original outgoing ball
point. The original GP01 sign is explicitly −1, not an extra sign on the
result. This is a regular point statement, not full GG36 at the axis. -/
theorem outgoingPostedHodgeCoefficients_exact (U : NativeAlternating 4 2 Vsel) :
    ∃ (l : E4 → outgoingComplementOpen x d) (T : E4 ≃L[ℝ] E4),
      let b : ClosedBall4 := actualOutgoingClosedBallPoint x d (l z)
      let B : E4 →L[ℝ] E4 →L[ℝ] ℝ := capDownstairsMetric x d n hn Q.g b
      let M : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
        B.bilinearComp T.symm.toContinuousLinearMap T.symm.toContinuousLinearMap
      b = capBranchedProjection x d n (P026GG28CapGlobalOutgoing.physicalLift x d n S hn q z) ∧
      T.toContinuousLinearMap =
        mfderiv (𝓡∂ 4) (𝓡 4) (fun c : ClosedBall4 => c.val) b ∧
      (∀ v w : E4, M (J v) (J w) = Q.D8.metric.tensor P.index z v w) ∧
      actualTwoFormFrameCoefficient (post (Hstar U)) basis4 =
        (-1 : ℝ) • tensorHodgeCoefficients basis4 M (post U) := by
  have hreg : Q.D7.native.projection P.index z ∉ actualTwoCapDivisor x d S.completion := by
    rw [← P.projection z hzP]
    exact (P.map z).property
  obtain ⟨l, T, hgerm, hT, _hJ, _hnJ, hslots, _hρ, _hvol, _hnorm, _hGram⟩ :=
    outgoingExactGP01NormalizedMetricVolume x d n S hn anchor Q P.index q hq z
      (P.source_subset hzP) hreg
  let b : ClosedBall4 := actualOutgoingClosedBallPoint x d (l z)
  let B : E4 →L[ℝ] E4 →L[ℝ] ℝ := capDownstairsMetric x d n hn Q.g b
  let M : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
    B.bilinearComp T.symm.toContinuousLinearMap T.symm.toContinuousLinearMap
  let g : E4 →L[ℝ] E4 →L[ℝ] ℝ := Q.D8.metric.tensor P.index z
  let e : Module.Basis (Fin 4) ℝ E4 := basis4
  let r : E4 ≃L[ℝ] E4 := J
  let R : Matrix (Fin 4) (Fin 4) ℝ := baseMatrix e r
  let f : Vsel →L[ℝ] Vord :=
    ((D29).ordinaryFibreReadout P (P.map z)).toContinuousLinearEquiv.toContinuousLinearMap
  have hb : b =
      capBranchedProjection x d n (P026GG28CapGlobalOutgoing.physicalLift x d n S hn q z) := by
    apply Subtype.ext
    exact hgerm.self_of_nhds
  have hr : r.toContinuousLinearMap = fderiv ℝ (outgoingCapAmbient x d n S hn q) z :=
    outgoingPatchNativeJacobian_coe x d n S hn anchor Q P q hq z hzP
  have hSlot (v w : E4) : M (r v) (r w) = g v w := by
    have hp (u : E4) : r u = (fderiv ℝ (outgoingCapAmbient x d n S hn q) z) u :=
      congrArg (fun L : E4 →L[ℝ] E4 => L u) hr
    rw [hp v, hp w]
    exact hslots v w
  have hder : r.toLinearMap.det < 0 := by
    change r.toContinuousLinearMap.toLinearMap.det < 0
    rw [hr]
    exact outgoingPatchNativeDetNeg x d n S hn anchor Q P q hq z hzP
  have hdet : R.det < 0 := by simpa only [R, baseMatrix, LinearMap.det_toMatrix] using hder
  have hmetric : R.transpose * metricGram e M * R = metricGram e g :=
    metricGram_covariant e g M r hSlot
  have hTensor (W : NativeAlternating 4 2 Vsel) :
      actualTwoFormCoefficientPullback R (actualTwoFormFrameCoefficient (post W) e) =
        fun k => f (actualTwoFormFrameCoefficient W e k) :=
    actualCoefficients_covariant e r f W (post W)
      (outgoingPostedTwoForm_pair_slots x d n S hn anchor Q hS hAb pos hR P q hq z hzP W)
  have hNative :
      actualTwoFormFrameCoefficient (Hstar U) e = tensorHodgeCoefficients e g U :=
    selectedStar_coefficients x d n S hn Q.g Q.D7 Q.D8 F P.index z U
  have hFirst :
      actualTwoFormCoefficientPullback R (actualTwoFormFrameCoefficient (post (Hstar U)) e) =
        fun k => f (tensorHodgeCoefficients e g U k) :=
    (hTensor (Hstar U)).trans
      (congrArg (fun c : Fin 6 → Vsel => fun k => f (c k)) hNative)
  refine ⟨l, T, hb, hT, hSlot, ?_⟩
  exact inverseGramHodge_transport_neg R (metricGram e g) (metricGram e M)
    hdet hmetric f (actualTwoFormFrameCoefficient U e)
    (actualTwoFormFrameCoefficient (post U) e)
    (actualTwoFormFrameCoefficient (post (Hstar U)) e) (hTensor U) hFirst

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
