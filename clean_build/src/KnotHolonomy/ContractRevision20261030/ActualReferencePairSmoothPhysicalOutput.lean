import KnotHolonomy.ContractRevision20261030.ActualReferencePairSmoothOrdinaryRows
import KnotHolonomy.ContractRevision20261030.ActualGenuineTargetSelfDualL2

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY.  Recover the SAME physical output of a closed pair that has
its original smooth value representative.  The only analytic step is
the ordinary compact-test comparison in the preceding module.  The
genuine lower target supplies an actual alternating self-dual
representative; its three ordinary rows determine the same two-form.

The logarithmic contribution is the already bounded original H0 map.
It is subtracted before the weak comparison and added back afterwards.
No global first-jet integrability, translated maximal-domain identity,
or new final-contract input is assumed.  The smooth representative is
the one already supplied by actual CanonicalSmooth in the eventual
genuine-forcing caller.  These are sources awaiting native validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairSmoothPhysicalOutput
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeMetricVolume NativeAdjointChartIsometry
open NativeTensorTraceLast NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion (originalPhysical_congr OriginalTensorSobolevModule)
open KnotHolonomy.ContractRevision20261021.TraceLinearMap
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualOrdinaryMaximalL2 ActualOrdinaryPhysicalFourRows
open ActualOrdinaryDualRowTests ActualOrdinaryRowSourcePairing ActualOrdinaryPhysicalTensorInverse
open ActualSelfDualTarget
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualReferencePairClosure ActualReferencePairUnweightedSource
open ActualReferenceFirstTensorSplit ActualAuxiliaryTargetH0Linear ActualH0SelfDualOutputMap
open ActualCanonicalH0PhysicalReadout ActualH0OrdinaryReadoutPhysical ActualReferencePairOrdinaryWeak
open ActualReferencePairLogTensor ActualGenuineTargetSelfDualL2 ActualReferencePairSmoothOrdinaryRows

private theorem zero_tensor_eq_of_value {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) V)
    (h : A Fin.elim0 = B Fin.elim0) : A=B := by
  apply ContinuousMultilinearMap.ext
  intro v
  simpa only [Subsingleton.elim v (Fin.elim0 : Fin 0 → E)] using h

private theorem two_smul_injective {V : Type*}
    [AddCommGroup V] [Module ℝ V] :
    Function.Injective (fun v : V => (2 : ℝ) • v) := by
  intro v w h
  have he := congrArg (fun a : V => (1/2 : ℝ) • a) h
  simpa only [smul_smul, show (1/2 : ℝ)*2=1 by norm_num, one_smul] using he

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

private theorem physicalH0_sub (p : ℕ)
    (v w : OriginalTensorSobolevModule S p 0) (A B : CovariantTensor S.bundle p)
    (hv : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v A)
    (hw : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) w B) :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) (v-w) (A-B) := by
  have hn := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) (-1 : ℝ) w B hw
  have ha := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1)
    v ((-1 : ℝ) • w) A ((-1 : ℝ) • B) hv hn
  change PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1)
    (v + (-1 : ℝ) • w) (fun q => A q + (-1 : ℝ) • B q) at ha
  have he : (fun q => A q + (-1 : ℝ) • B q) = A-B := by
    funext q
    exact (congrArg (fun T => A q+T) (neg_one_smul ℝ (B q))).trans
      (sub_eq_add_neg (A q) (B q)).symm
  rw [he] at ha
  simpa only [neg_one_smul,sub_eq_add_neg] using ha

private theorem physicalSelfDual_fixed (D : CovariantTensor S.bundle 2)
    (q : ASDGeometry.Complement S.completion) :
    ASDGeometry.hodgeAt S.completion S.metricData.metric q
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
        (nativeTensorExteriorOutput S.bundle D) q) =
      ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
        (nativeTensorExteriorOutput S.bundle D) q := by
  change ASDGeometry.hodgeAt S.completion S.metricData.metric q
    ((1/2 : ℝ) • (nativeTensorExteriorOutput S.bundle D q +
      ASDGeometry.hodgeAt S.completion S.metricData.metric q
        (nativeTensorExteriorOutput S.bundle D q))) =
    (1/2 : ℝ) • (nativeTensorExteriorOutput S.bundle D q +
      ASDGeometry.hodgeAt S.completion S.metricData.metric q
        (nativeTensorExteriorOutput S.bundle D q))
  rw [nativeHodgeAt_smul,nativeHodgeAt_add,actualHodgeAt_twice,add_comm]

private theorem physical_sources_eq_of_rows
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (A B : CovariantTensor S.bundle 0) (F G : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric
      ((extChartAt (𝓡 4) q).symm z) (F ((extChartAt (𝓡 4) q).symm z)) =
        F ((extChartAt (𝓡 4) q).symm z))
    (hG : ASDGeometry.hodgeAt S.completion S.metricData.metric
      ((extChartAt (𝓡 4) q).symm z) (G ((extChartAt (𝓡 4) q).symm z)) =
        G ((extChartAt (𝓡 4) q).symm z))
    (hrows : ∀ r out,
      actualOrdinaryScalarSourceRows S q z0 A (fun p => (F p).toContinuousMultilinearMap) r out z =
        actualOrdinaryScalarSourceRows S q z0 B (fun p => (G p).toContinuousMultilinearMap) r out z) :
    A ((extChartAt (𝓡 4) q).symm z) = B ((extChartAt (𝓡 4) q).symm z) ∧
      F ((extChartAt (𝓡 4) q).symm z) = G ((extChartAt (𝓡 4) q).symm z) := by
  let p := (extChartAt (𝓡 4) q).symm z
  let I := chartIsometry S.bundle S.adjoint q p hz.2
  have hr (r : Fin 4) :
      actualOrdinarySourceFourRows S q z0 z hz (A p Fin.elim0) (F p) r =
        actualOrdinarySourceFourRows S q z0 z hz (B p Fin.elim0) (G p) r := by
    apply coefficientBasis.repr.injective
    ext out
    have hAr := actualOrdinarySourceFourRows_repr S q z0 z hz A
      (fun p => (F p).toContinuousMultilinearMap) (F p) rfl r out
    have hBr := actualOrdinarySourceFourRows_repr S q z0 z hz B
      (fun p => (G p).toContinuousMultilinearMap) (G p) rfl r out
    exact hAr.trans ((hrows r out).trans hBr.symm)
  refine ⟨?_,?_⟩
  · have he := hr 0
    change -(I (A p Fin.elim0)) = -(I (B p Fin.elim0)) at he
    have he0 : I (A p Fin.elim0) = I (B p Fin.elim0) := neg_injective he
    have hp0 : A p Fin.elim0 = B p Fin.elim0 := I.injective he0
    apply ContinuousMultilinearMap.ext
    intro args
    have hargs : args = (Fin.elim0 : Fin 0 → TangentSpace (𝓡 4) p) :=
      Subsingleton.elim _ _
    exact (congrArg (A p) hargs).trans (hp0.trans (congrArg (B p) hargs).symm)
  · apply actualOrdinarySelfDual_eq_of_three_rows S q z0 hz0 z hz.1 (F p) (G p) hF hG
    intro r
    have he := hr r.succ
    change I ((2 : ℝ) • F p
      ![ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairFirst (fourRowLowIndex r)),
        ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairSecond (fourRowLowIndex r))]) =
      I ((2 : ℝ) • G p
        ![ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairFirst (fourRowLowIndex r)),
          ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairSecond (fourRowLowIndex r))]) at he
    have hfirst : ASDGeometry.pairFirst (fourRowLowIndex r) = 0 := by fin_cases r <;> rfl
    have hsecond : ASDGeometry.pairSecond (fourRowLowIndex r) = r.succ := by fin_cases r <;> rfl
    rw [hfirst,hsecond] at he
    exact two_smul_injective (I.injective he)

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hS hphi in
/-- The original unweighted source of a pair is the actual trace and
self-dual exterior derivative of its SAME smooth physical value. -/
theorem actualReferencePairSmooth_unweighted_output_physical
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (x : actualReferencePairSpace S D0)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (hphysical : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T) :
    let D := nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1)
      (actualReferencePairScalarSourceMap S hS hphi D0 x)
      (nativeTensorTraceLast S.metricData.metric D) ∧
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1)
      (actualReferencePairTwoSourceMap S hS hphi D0 x)
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric D) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let y := actualReferencePairOutput S D0 x
  let v0 := actualLowerTargetScalarH0Map S y
  let v2 := actualLowerTargetTwoH0Map S y
  let A : CovariantTensor S.bundle 0 := actualCanonicalTensor S hS 0 0 0 v0
  have hA := actualCanonicalH0_physical S hS 0 v0
  obtain ⟨F,hF,hFcoef⟩ := actualAuxiliaryTarget_exists_selfDual_representative S y
  have hFphys : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) v2
      (fun p => (F p).toContinuousMultilinearMap) := by
    filter_upwards [hFcoef] with p hp
    change KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
      S.bundle S.adjoint S.metricData.metric
      (fun p => (F p).toContinuousMultilinearMap) p = (1 : ℝ) • v2.val 0 p
    rw [(actualLowerTargetH0Map_zeroJets S y).2,one_smul]
    exact hp
  let W := nativeLogTensor S.bundle S.weight T
  let w := actualReferencePairLogTensorMap S hS hphi D0 x
  have hW : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) w W :=
    actualReferencePairLogTensor_physical S hS hphi D0 x T hphysical
  have hw0 := originalSobolevTraceMap_physical S hS 0 0 w W hW
  have hw2 := actualH0SelfDualOutputMap_physical S hS w W hW
  let A0 := A-nativeTensorTraceLast S.metricData.metric W
  let F0 : ASDClosedGraph.TwoForm S.bundle := fun p => F p -
    ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (nativeTensorExteriorOutput S.bundle W) p
  let D := nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
  let FD := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (nativeTensorExteriorOutput S.bundle D)
  have hF0 (p : ASDGeometry.Complement S.completion) :
      ASDGeometry.hodgeAt S.completion S.metricData.metric p (F0 p) = F0 p := by
    have he : F0 p = F p+(-1 : ℝ) •
        ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (nativeTensorExteriorOutput S.bundle W) p := by
      exact (sub_eq_add_neg (F p) _).trans
        (congrArg (fun a => F p+a)
          (neg_one_smul ℝ (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
            (nativeTensorExteriorOutput S.bundle W) p)).symm)
    rw [he,nativeHodgeAt_add,nativeHodgeAt_smul,hF p,physicalSelfDual_fixed S W p]
  have hsrc0 : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1)
      (actualReferencePairScalarSourceMap S hS hphi D0 x) A0 := by
    simpa only [actualReferencePairScalarSourceMap,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply] using
      physicalH0_sub S 0 v0 (originalSobolevTraceMap S hS 0 0 w) A
        (nativeTensorTraceLast S.metricData.metric W) hA hw0
  have hsrc2 : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1)
      (actualReferencePairTwoSourceMap S hS hphi D0 x)
      (fun p => (F0 p).toContinuousMultilinearMap) := by
    have he := physicalH0_sub S 2 v2 (actualH0SelfDualOutputMap S hS w)
      (fun p => (F p).toContinuousMultilinearMap)
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric W) hFphys hw2
    have hform : (fun p => (F p).toContinuousMultilinearMap) -
        nativeTensorSelfDualOutput S.bundle S.metricData.metric W =
          (fun p => (F0 p).toContinuousMultilinearMap) := by
      funext p
      apply ContinuousMultilinearMap.ext
      intro v
      rfl
    rw [hform] at he
    simpa only [actualReferencePairTwoSourceMap,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply] using he
  have he : ∀ᵐ p ∂S.measure,
      A0 p = nativeTensorTraceLast S.metricData.metric D p ∧ F0 p = FD p := by
    apply (actual_ae_iff_nativeWeakChart_ae S.completion S.metricData.metric S.measure
      AdjointModel (V := Fiber S.bundle) hS.volume _).mpr
    intro q
    let z0 := (extChartAt (𝓡 4) q) q
    have hz0 : z0 ∈ (extChartAt (𝓡 4) q).target := mem_extChartAt_target q
    have hp := actualH0OrdinarySourceRows_physical_ae S hS q z0
      (actualReferencePairScalarSourceMap S hS hphi D0 x)
      (actualReferencePairTwoSourceMap S hS hphi D0 x) A0
      (fun p => (F0 p).toContinuousMultilinearMap) hsrc0 hsrc2
    have hs := actualReferencePairSmooth_ordinary_source_rows_ae S hS hphi
      D0 hD0 x T hT hphysical q z0 hz0
    filter_upwards [hp,hs] with z hzp hzs
    intro hz
    apply physical_sources_eq_of_rows S q z0 hz0 z hz A0
      (nativeTensorTraceLast S.metricData.metric D) F0 FD (hF0 _)
      (physicalSelfDual_fixed S D _)
    intro r out
    exact (hzp hz r out).symm.trans (hzs hz r out)
  refine ⟨originalPhysical_congr S 0 0 (fun _ => 1) _ _ _ hsrc0
    (he.mono (fun p hp => hp.1)),?_⟩
  apply originalPhysical_congr S 2 0 (fun _ => 1) _ _ _ hsrc2
  filter_upwards [he] with p hp
  exact congrArg ContinuousAlternatingMap.toContinuousMultilinearMap hp.2

include hS hphi in
/-- Adding back the SAME original logarithmic tensor identifies the
literal scalar/self-dual output of the reference operator. -/
theorem actualReferencePairSmooth_output_physical
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (x : actualReferencePairSpace S D0)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (hphysical : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T) :
    let C := nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint (fun _ => 0) T hT S.weight
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1)
      (actualLowerTargetScalarH0Map S (actualReferencePairOutput S D0 x))
      (nativeTensorTraceLast S.metricData.metric C) ∧
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1)
      (actualLowerTargetTwoH0Map S (actualReferencePairOutput S D0 x))
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric C) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let D := nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
  let W := nativeLogTensor S.bundle S.weight T
  let w := actualReferencePairLogTensorMap S hS hphi D0 x
  have hsrc := actualReferencePairSmooth_unweighted_output_physical S hS hphi
    D0 hD0 x T hT hphysical
  have hW := actualReferencePairLogTensor_physical S hS hphi D0 x T hphysical
  have hw0 := originalSobolevTraceMap_physical S hS 0 0 w W hW
  have hw2 := actualH0SelfDualOutputMap_physical S hS w W hW
  have h0 := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1)
    (actualReferencePairScalarSourceMap S hS hphi D0 x)
    (originalSobolevTraceMap S hS 0 0 w)
    (nativeTensorTraceLast S.metricData.metric D)
    (nativeTensorTraceLast S.metricData.metric W) hsrc.1 hw0
  have h2 := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1)
    (actualReferencePairTwoSourceMap S hS hphi D0 x)
    (actualH0SelfDualOutputMap S hS w)
    (nativeTensorSelfDualOutput S.bundle S.metricData.metric D)
    (nativeTensorSelfDualOutput S.bundle S.metricData.metric W) hsrc.2 hw2
  have h0map : actualReferencePairScalarSourceMap S hS hphi D0 x +
      originalSobolevTraceMap S hS 0 0 w =
        actualLowerTargetScalarH0Map S (actualReferencePairOutput S D0 x) := by
    simpa only [actualReferencePairScalarSourceMap,sub_apply,
      ContinuousLinearMap.comp_apply] using
      (sub_add_cancel (actualLowerTargetScalarH0Map S (actualReferencePairOutput S D0 x))
        (originalSobolevTraceMap S hS 0 0 w))
  have h2map : actualReferencePairTwoSourceMap S hS hphi D0 x +
      actualH0SelfDualOutputMap S hS w =
        actualLowerTargetTwoH0Map S (actualReferencePairOutput S D0 x) := by
    simpa only [actualReferencePairTwoSourceMap,sub_apply,
      ContinuousLinearMap.comp_apply] using
      (sub_add_cancel (actualLowerTargetTwoH0Map S (actualReferencePairOutput S D0 x))
        (actualH0SelfDualOutputMap S hS w))
  change PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1)
    (actualReferencePairScalarSourceMap S hS hphi D0 x +
      originalSobolevTraceMap S hS 0 0 w) _ at h0
  change PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1)
    (actualReferencePairTwoSourceMap S hS hphi D0 x +
      actualH0SelfDualOutputMap S hS w) _ at h2
  rw [h0map] at h0
  rw [h2map] at h2
  have hC : nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint (fun _ => 0) T hT S.weight = D+W :=
    actualReferenceFirstTensor_split S T hT
  dsimp only
  rw [hC,nativeTensorTraceLast_add S.metricData.metric D W,
    actualH0_nativeSelfDualOutput_add S D W]
  exact ⟨h0,h2⟩

#print axioms actualReferencePairSmooth_unweighted_output_physical
#print axioms actualReferencePairSmooth_output_physical
end KnotHolonomy.ContractRevision20261030.ActualReferencePairSmoothPhysicalOutput
end
