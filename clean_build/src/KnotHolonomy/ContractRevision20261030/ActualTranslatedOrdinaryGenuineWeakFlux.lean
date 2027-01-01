import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothWeak
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryGenuineOutput
import KnotHolonomy.ContractRevision20261030.ActualReferencePairCoupledLowerMatrix

/-!
SOURCE_ONLY. No Lean/native execution or recursive axiom audit.

This is the needed actual ordinary weak equation after every outward
end shift, restricted to the SAME smooth physical representative of a
low pair with genuine core target output. The original target supplies
its own scalar and alternating self-dual core tensors, including all
their original finite jets. No arbitrary smooth forcing or additional
global derivative estimate is an input.

The original reference/LC rows, the actual physical logarithmic shift,
and scalar minus / SD2 normalization give precisely L=-Log-B+div(A).
The baseline compact patch, open test domain, fixed frame and physical
anchor precede the shift and the pair data. Only the already supplied
same-value smooth representative is used; no translated completed H0
space or full maximal-domain identity is constructed here.

The following quantitative carrier must still bound the cutoff values
and genuine forcing by the same restricted original physical energies.
No global high-jet bound or high-core admission follows from this file.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryGenuineWeakFlux
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.CovariantSobolev (SmoothTensor)
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (LocallyL2)
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeTensorTraceLast NativeWeakCurvatureConstruction
open PositiveWeightSupply NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryLowerRows ActualOrdinaryFourRowReadout ActualOrdinaryRowFormalIdentification
open ActualOrdinaryCoulombCoefficients
open ActualFiniteWeakSourceIdentification ActualFormalTransposeFiniteFlux
open ActualSignedOrdinaryFiniteFlux ActualOffAxisCoulombLocalGain
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualBackgroundBracketInterior ActualGenuineTargetRangeApproximation
open ActualReferenceFirstTensorSplit ActualReferencePairCoupledLowerMatrix
open ActualRegularLogLocalMatrices ActualCoulombCoupledLowerGain
open ActualOrdinaryEndGeometry ActualTranslatedOrdinaryTensorReadout ActualTranslatedOrdinaryOutputRows
open ActualRegularTranslatedOrdinaryLog ActualTranslatedOrdinarySmoothWeak
open ActualTranslatedOrdinaryGenuineOutput FiniteLocalSmoothFormalTranspose

private theorem corrected_source_matrix_algebra
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (log b : ι → ℝ) (da : ι → κ → ℝ) (f : ι → ℝ) (F : ℝ) :
    (F - ∑ i, log i*f i) - (∑ i, b i*f i) + (∑ i, ∑ d, da i d*f i) =
      F + ∑ i, (-log i-b i+∑ d, da i d)*f i := by
  simp only [add_mul,sub_mul,neg_mul,Finset.sum_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  ring

private theorem continuousOn_locallyL2
    (U : Set (Model 4)) (f : Model 4 → ℝ) (hf : ContinuousOn f U) :
    LocallyL2 U f := by
  intro P hP hPU
  exact nativeContinuousOn_compact_memLp P hP f (hf.mono hPU)

private theorem compact_test_integral_congr
    (Q : Set (Model 4)) (hQ : MeasurableSet Q)
    (F G test : Model 4 → ℝ) (hs : tsupport test ⊆ Q)
    (he : F =ᵐ[volume.restrict Q] G) :
    (∫ z, F z*test z) = ∫ z, G z*test z := by
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hQ).mp he] with z hz
  by_cases hp : z ∈ tsupport test
  · rw [hz (hs hp)]
  · simp only [image_eq_zero_of_notMem_tsupport hp,mul_zero]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

local notation "e" => EuclideanSpace.basisFun (Fin 4) ℝ

include hS in
/-- The actual zero-background first tensor splits into the same
reference derivative and logarithmic tensor before the unchanged
physical scalar minus / SD2 output is evaluated. -/
theorem actualTranslatedOrdinarySmooth_conjugated_rows_split
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)
    (r : Fin 4) (out : Fin coefficientDimension) :
    actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0
      (nativeTensorTraceLast S.metricData.metric
        (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint (fun _ => 0) T hT S.weight))
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric
        (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint (fun _ => 0) T hT S.weight)) r out z =
    actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0
      (nativeTensorTraceLast S.metricData.metric
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT))
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)) r out z +
    actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0
      (nativeTensorTraceLast S.metricData.metric (nativeLogTensor S.bundle S.weight T))
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric
        (nativeLogTensor S.bundle S.weight T)) r out z := by
  let D := nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
  let W := nativeLogTensor S.bundle S.weight T
  rw [actualTranslatedOrdinaryTensorOutput_scalarRows S hS side anchor c hc q z hz hend ht,
    actualTranslatedOrdinaryTensorOutput_scalarRows S hS side anchor c hc q z hz hend ht,
    actualTranslatedOrdinaryTensorOutput_scalarRows S hS side anchor c hc q z hz hend ht]
  have harray :
      (fun a b => actualTranslatedOrdinaryTensor S side anchor c hc q
        (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint (fun _ => 0) T hT S.weight) z ![e a,e b]) =
      (fun a b => actualTranslatedOrdinaryTensor S side anchor c hc q D z ![e a,e b]) +
      (fun a b => actualTranslatedOrdinaryTensor S side anchor c hc q W z ![e a,e b]) := by
    funext a b
    rw [actualReferenceFirstTensor_split S T hT]
    change actualTranslatedOrdinaryFiberMap S side anchor c hc q z
        ((D (actualTranslatedOrdinaryBase S side anchor c hc q z) +
          W (actualTranslatedOrdinaryBase S side anchor c hc q z)) _) = _
    simp only [actualTranslatedOrdinaryTensor,ContinuousMultilinearMap.add_apply,map_add,Pi.add_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.coe_coe]
  rw [harray,ordinaryFourJetReadout_add,map_add,Finsupp.add_apply]

variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

include hS hphi in
/-- Actual all-shift ordinary weak flux for the SAME smooth pair value
and its own genuine target-core tensors. The compact baseline patch and
open test domain are fixed before the shift and every solution datum.
The complete original target classes are retained for the later
restricted finite-jet energy estimate. -/
theorem actualReferencePairSmooth_genuine_translated_weakFlux
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (hsub : Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ∀ z ∈ Q, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z ∈ Q, 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)
    (U : Set (Model 4)) (hU : IsOpen U) (hUQ : U ⊆ Q)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (x : actualReferencePairSpace S D0)
    (y : actualGraphTarget S) (hy : y ∈ actualGenuineHighTargetCore S)
    (hout : actualReferencePairOutput S D0 x = actualHighToBaseTarget S y)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (hphysical : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T) :
    ∃ (b0 : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 (S.order-1))
      (b2 : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 (S.order-1)),
      actualTargetScalarPart S y = actualBracketCoreElement S 0 (S.order-1) b0 ∧
      actualTargetTwoPart S y = actualBracketCoreElement S 2 (S.order-1) b2 ∧
      (∃ F : ASDClosedGraph.TwoForm S.bundle,
        ∀ p, b2.val.val p = (F p).toContinuousMultilinearMap ∧
          ASDGeometry.hodgeAt S.completion S.metricData.metric p (F p) = F p) ∧
      ∀ (c : ℝ) (hc : 0 ≤ c) (r : Fin 4) (out : Fin coefficientDimension)
        (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
        (∫ z, coupledLowerSource (actualReferencePairOrdinaryCoupledLowerMatrix S q z0)
          (actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0 b0.val.val b2.val.val)
          (actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T) r out z * test z) =
        -(∑ p : Fin 4 × Fin 4, ∫ z,
          actualCoulombLocalFlux
            (actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0)
            (fun j => actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T j out)
            r p z * fderiv ℝ test z (actualCoulombFluxDirections p)) := by
  obtain ⟨b0,b2,h0,h2,hSD,houtAE⟩ :=
    actualReferencePairSmooth_genuine_translated_output S hS hphi side anchor q z0
      Q hQ hsub hend ht D0 hD0 x y hy hout T hT hphysical
  refine ⟨b0,b2,h0,h2,hSD,?_⟩
  intro c hc r out test hTest hcompact hs
  let a := fun i : Fin 4 × Fin coefficientDimension =>
    actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2
  let b := fun i : Fin 4 × Fin coefficientDimension =>
    actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2
  let f := fun i : Fin 4 × Fin coefficientDimension =>
    actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T i.1 i.2
  let df := fun (i : Fin 4 × Fin coefficientDimension) (d : Fin 4) (z : Model 4) =>
    fderiv ℝ (f i) z (e d)
  let g := finiteWeakFirstOrderValue a b f df
  have ha (i : Fin 4 × Fin coefficientDimension) (d : Fin 4) :
      ContDiffOn ℝ ∞ (a i d) U :=
    (actualOrdinaryScalarPrincipalCoefficient_contDiffOn S q z0 r out i.1 i.2 d).mono
      (hUQ.trans hsub)
  have hb (i : Fin 4 × Fin coefficientDimension) : ContinuousOn (b i) U :=
    (actualOrdinaryLowerScalarMatrix_contDiffOn S q z0 r out i.1 i.2).continuousOn.mono
      (hUQ.trans hsub)
  have hf (i : Fin 4 × Fin coefficientDimension) : ContDiffOn ℝ ∞ (f i) U :=
    actualTranslatedOrdinaryFrozenScalar_contDiffOn S side anchor c hc q z0 U
      (hUQ.trans hsub) (fun z hz => hend z (hUQ hz)) T hT i.1 i.2
  have hfL (i : Fin 4 × Fin coefficientDimension) : LocallyL2 U (f i) :=
    continuousOn_locallyL2 U (f i) (hf i).continuousOn
  have hdL (i : Fin 4 × Fin coefficientDimension) (d : Fin 4) : LocallyL2 U (df i d) :=
    continuousOn_locallyL2 U (df i d)
      (((hf i).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
  have hg : LocallyL2 U g := finiteWeakFirstOrderValue_locallyL2 U a b f df
    (fun i d => (ha i d).continuousOn) hb hfL hdL
  have hweak := finiteFormalTranspose_localSmooth_test_identity U hU a ha b f hb hf
    e test hTest hcompact hs
  have hflux := finiteFormalTranspose_weak_flux U hU a ha b f hb hfL g hg
    e test hTest hcompact hs hweak
  rw [actualOrdinaryScalarPrincipal_flux_sum S q z0 r out
    (actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T) test] at hflux
  have he : finiteCorrectedSource a b f g e =ᵐ[volume.restrict Q]
      coupledLowerSource (actualReferencePairOrdinaryCoupledLowerMatrix S q z0)
        (actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0 b0.val.val b2.val.val)
        (actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T) r out := by
    filter_upwards [houtAE c hc,ae_restrict_mem hQ.measurableSet] with z hz hzQ
    have hsplit := actualTranslatedOrdinarySmooth_conjugated_rows_split S hS side anchor c hc
      q z0 T hT z (hsub hzQ) (hend z hzQ) (ht z hzQ) r out
    have hrow := actualTranslatedOrdinarySmoothReference_row_coefficient S hS side anchor c hc
      q z0 hz0 T hT z (hsub hzQ) (hend z hzQ) (ht z hzQ) r out
    have hlog := actualRegularLog_translatedOrdinary_rows S hphi hS side anchor c hc
      q z0 hz0 T z (hsub hzQ) (hend z hzQ) (ht z hzQ) r out
    rw [hrow,hlog] at hsplit
    have hgEq : g z =
        actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0 b0.val.val b2.val.val r out z -
          ∑ i : Fin 4 × Fin coefficientDimension,
            actualOrdinaryLogScalarMatrix S (phi := S.weight) q z0 r out i.1 i.2 z * f i z := by
      change finiteWeakFirstOrderValue a b f df z = _
      have hv := (hz r out).symm.trans hsplit
      exact eq_sub_iff_add_eq.mpr hv.symm
    simp only [finiteCorrectedSource,coupledLowerSource,
      actualReferencePairOrdinaryCoupledLowerMatrix]
    rw [hgEq]
    exact corrected_source_matrix_algebra
      (fun i : Fin 4 × Fin coefficientDimension =>
        actualOrdinaryLogScalarMatrix S (phi := S.weight) q z0 r out i.1 i.2 z)
      (fun i => b i z)
      (fun i d => fderiv ℝ (a i d) z (e d)) (fun i => f i z)
      (actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0 b0.val.val b2.val.val r out z)
  calc
    _ = ∫ z, finiteCorrectedSource a b f g e z * test z :=
      (compact_test_integral_congr Q hQ.measurableSet _ _ test (hs.trans hUQ) he).symm
    _ = _ := by
      simpa only [Fintype.sum_prod_type,actualCoulombLocalFlux,actualCoulombFluxDirections] using hflux

#print axioms actualTranslatedOrdinarySmooth_conjugated_rows_split
#print axioms actualReferencePairSmooth_genuine_translated_weakFlux
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryGenuineWeakFlux
end
