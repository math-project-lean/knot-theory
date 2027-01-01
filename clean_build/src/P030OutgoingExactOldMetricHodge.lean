import P030OutgoingOldSamePointMetric
import P030OutgoingActualSignedHodge
import P030OriginalMetricHodgeCoefficients

/-! Literal old physical outgoing Hodge is exactly
the same CP034 posted alternating tensor operator at the same old point.
The orientation here is
the actual negative outgoing cap form, not the original SOURCE overlap
orientation unless a separate geometric overlap sign theorem applies. -/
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
open P026OriginalContext P026GG29Ordinary GG28Construction P026Hodge
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceActualEndHodgeTransport SourceMetricHodgeNaturality SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapDivisor001
open SourceActualCapOrdinaryMetric001 SourceActualCapProjectionMetric001
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMetricMeasure013 SourceActualCapSelectedOverlapHodge001
open SourceActualOrdinaryCapHodge001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open ASDNormalConventions ASDCharacteristicNumbers

attribute [local instance]
  KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas.actualBallChartedSpace

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)

local instance p030OutgoingExactOldMetricHodgeInst1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p030OutgoingExactOldMetricHodgeInst2 : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p030OutgoingExactOldMetricHodgeInst3 : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance p030OutgoingExactOldMetricHodgeInst4 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p030OutgoingExactOldMetricHodgeInst5 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

variable (Q : C0 x d n S hn anchor)
  (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (P : Patch Q.D7) (q : actual962FullPiece x d n)
  (hq : Q.D7.charts.finite.index P.index = .inl q)
  (z : E4) (hzP : z ∈ P.map.source)

local notation "D29" => (P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hR).D29
local notation "Vord" => (D29).ordinaryBundle.Fiber (P.map z)
local notation "Vsel" => selectedFibre x d n S hS hAb anchor hn Q.D7 P.index
local notation "post" => outgoingPostedTwoForm x d n S hn anchor Q hS hAb pos hR P q hq z hzP
local notation "Hstar" => (originalSelectedHodge x d n S hS hAb anchor hn Q).star P.index z
local notation "e" => selectedBasis x d n S hn Q.D7

private theorem outgoingPostedPhysicalFrameVolume :
    physicalFourVolume (e : Fin 4 → E4) = 1 := by
  have hBasis : e = PiLp.basisFun (2 : ENNReal) ℝ (Fin 4) :=
    EuclideanSpace.basisFun_toBasis (ι := Fin 4) (𝕜 := ℝ)
  have he (k : Fin 4) : e k = incoming909PhysicalBasis k := by
    calc
      e k = PiLp.basisFun (2 : ENNReal) ℝ (Fin 4) k :=
        congrArg (fun F : Module.Basis (Fin 4) ℝ E4 => F k) hBasis
      _ = PiLp.single (2 : ENNReal) k (1 : ℝ) :=
        PiLp.basisFun_apply (2 : ENNReal) ℝ (Fin 4) k
      _ = incoming909PhysicalBasis k := by
        change PiLp.single (2 : ENNReal) k (1 : ℝ) =
          WithLp.toLp (2 : ENNReal) (Pi.single (M := fun _ : Fin 4 => ℝ) k (1 : ℝ))
        exact (PiLp.toLp_single (p := (2 : ENNReal)) (β := fun _ : Fin 4 => ℝ) k (1 : ℝ)).symm
  have hId : physicalFourVolume
      (fun k => (ContinuousLinearMap.id ℝ E4) (incoming909PhysicalBasis k)) =
      (ContinuousLinearMap.id ℝ E4).toLinearMap.det := by
    rw [incoming909_frame_jacobian]
  rw [show (e : Fin 4 → E4) = (fun k => incoming909PhysicalBasis k) from funext he]
  simpa using hId

/-- Compare with the literal historical metricHodge, not another operator
given by the same shape formula. The same original colour field and both
true tangent slots appear on either side. The output includes the genuine
old point and native-to-old-slot derivative factorization. -/
theorem outgoingPosted_exact_old_metricHodge (U : NativeAlternating 4 2 Vsel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ (σ : Measure (CapFilledCarrier x d n))
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens ClosedBall4)
      (phys : ActualOutgoingPhysicalTuple x d n S hn anchor Q.g σ Q.nu W V)
      (l : E4 → outgoingComplementOpen x d),
      let p := l z
      let E := actualOutgoingOrdinaryAmbientDerivative x d p
      (P.map : E4 → ActualTwoCapComplement x d S.completion) =ᶠ[𝓝 z]
        outgoingComplementInclusion x d S.completion ∘ l ∧
      fderiv ℝ (outgoingCapAmbient x d n S hn q) z =
        E.toContinuousLinearMap.comp (mfderiv (𝓡 4) (𝓡 4) l z) ∧
      metricHodge (sameWitnessOutgoingMetric x d n S hn anchor Q.g σ Q.nu W V phys) p
        (actualOutgoingOrdinarySignedOrientation x d p)
        ((post U).compContinuousLinearMap E.toContinuousLinearMap) =
        (post (Hstar U)).compContinuousLinearMap E.toContinuousLinearMap := by
  have hPhysical := Q.physical
  let σ := hPhysical.choose
  let W := hPhysical.choose_spec.choose
  let V := hPhysical.choose_spec.choose_spec.choose
  have phys := hPhysical.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hNewPacket := outgoingPostedHodgeCoefficients_exact x d n S hn anchor Q hS hAb pos hR P q hq z hzP U
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hGermPacket := outgoingPostedOldSamePointGerm x d n S hn anchor Q P q hq z hzP
  let l := hGermPacket.choose
  have hPlot := hGermPacket.choose_spec.1
  have hGerm := hGermPacket.choose_spec.2.1
  have hDeriv := hGermPacket.choose_spec.2.2.2
  let l' := hNewPacket.choose
  let T := hNewPacket.choose_spec.choose
  have hPacket := hNewPacket.choose_spec.choose_spec
  have hb' := hPacket.1
  have hT' := hPacket.2.1
  have hNew := hPacket.2.2.2
  let p := l z
  let b := actualOutgoingClosedBallPoint x d p
  let b' := actualOutgoingClosedBallPoint x d (l' z)
  have hb : b = b' := by
    apply Subtype.ext
    have hv : b.val = outgoingCapAmbient x d n S hn q z := hGerm.self_of_nhds
    have hv' : b'.val = outgoingCapAmbient x d n S hn q z :=
      congrArg (fun c : ClosedBall4 => c.val) hb'
    exact hv.trans hv'.symm
  have hT : T.toContinuousLinearMap = mfderiv (𝓡∂ 4) (𝓡 4)
      (fun c : ClosedBall4 => c.val) b := by
    rw [hb]
    exact hT'
  let B := capDownstairsMetric x d n hn Q.g b
  let M := B.bilinearComp T.symm.toContinuousLinearMap T.symm.toContinuousLinearMap
  let E := actualOutgoingOrdinaryAmbientDerivative x d p
  let c := (e).map E.symm.toLinearEquiv
  let gOld := sameWitnessOutgoingMetric x d n S hn anchor Q.g σ Q.nu W V phys
  let o := actualOutgoingOrdinarySignedOrientation x d p
  let A := (post U).compContinuousLinearMap E.toContinuousLinearMap
  let Astar := (post (Hstar U)).compContinuousLinearMap E.toContinuousLinearMap
  have hEc (j : Fin 4) : E (c j) = e j := by
    change E (E.symm (e j)) = e j
    exact E.apply_symm_apply _
  have hG : (actualMetricBilinear gOld p).toMatrix c = P026Hodge.metricGram e M := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, P026Hodge.metricGram, LinearMap.BilinForm.toMatrix_apply]
    change gOld.tensor p (c i) (c j) = M (e i) (e j)
    calc
      _ = M (E (c i)) (E (c j)) :=
        outgoingOldSamePointMetric_ambient_slots x d n S hn anchor Q σ W V phys p T hT (c i) (c j)
      _ = _ := by rw [hEc i, hEc j]
  have hO : o (c : Fin 4 → TangentSpace (𝓡 4) p) = -1 := by
    change -physicalFourVolume (fun j => E (c j)) = -1
    rw [show (fun j => E (c j)) = (e : Fin 4 → E4) from funext hEc,
      outgoingPostedPhysicalFrameVolume x d n S hn anchor Q]
  have hSign : nativeScalarOrientationSign (o (c : Fin 4 → TangentSpace (𝓡 4) p)) = -1 := by
    rw [hO]
    norm_num [nativeScalarOrientationSign]
  have hCoeff (A' : ContinuousAlternatingMap ℝ E4 Vord (Fin 2)) :
      actualTwoFormFrameCoefficient (A'.compContinuousLinearMap E.toContinuousLinearMap) c =
        actualTwoFormFrameCoefficient A' e := by
    funext j
    change A' (fun a => E (![c (ASDGeometry.pairFirst j), c (ASDGeometry.pairSecond j)] a)) =
      A' ![e (ASDGeometry.pairFirst j), e (ASDGeometry.pairSecond j)]
    apply congrArg (fun a : Fin 2 → E4 => A' a)
    funext a
    fin_cases a
    · exact hEc _
    · exact hEc _
  have hOld : actualTwoFormFrameCoefficient (metricHodge gOld p o A) c =
      (-1 : ℝ) • tensorHodgeCoefficients e M (post U) :=
    originalMetricHodge_negative_coefficients gOld p o
      (actualOutgoingOrdinarySignedOrientation_nonzero x d p) E e M hG hSign (post U)
  have hNew' : actualTwoFormFrameCoefficient (post (Hstar U)) e =
      (-1 : ℝ) • tensorHodgeCoefficients e M (post U) := by
    change actualTwoFormFrameCoefficient (post (Hstar U)) e = (-1 : ℝ) •
      tensorHodgeCoefficients e
        ((capDownstairsMetric x d n hn Q.g b).bilinearComp
          T.symm.toContinuousLinearMap T.symm.toContinuousLinearMap) (post U)
    exact hNew.trans (congrArg (fun c : ClosedBall4 =>
      (-1 : ℝ) • tensorHodgeCoefficients e
        ((capDownstairsMetric x d n hn Q.g c).bilinearComp
          T.symm.toContinuousLinearMap T.symm.toContinuousLinearMap) (post U)) hb.symm)
  refine ⟨σ, W, V, phys, l, hPlot, hDeriv, ?_⟩
  change metricHodge gOld p o A = Astar
  apply actualTwoFormFrameCoefficient_injective c
  exact hOld.trans (hNew'.symm.trans (hCoeff (post (Hstar U))).symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
