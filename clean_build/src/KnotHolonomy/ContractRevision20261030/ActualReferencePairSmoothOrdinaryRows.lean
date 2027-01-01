import KnotHolonomy.ContractRevision20261030.ActualReferencePairOrdinaryWeak

/-!
SOURCE_ONLY.  Only a pair that already has its SAME original smooth
physical representative is considered.  The existing ordinary compact
test equation for that pair is compared with the existing equation for
the same smooth tensor.  Scalar distribution uniqueness then identifies
the actual minus-trace / twice-self-dual rows almost everywhere.

No global norm of the native first derivative is assumed.  Its output
rows are locally L2 because the same tensor is smooth on the original
ordinary charts.  No new shifted H0 completion or maximal-domain
identity is constructed.  Smoothness is supplied by CanonicalSmooth in
the genuine-forcing caller, not added as a final contract input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairSmoothOrdinaryRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (LocallyL2 chartDomain)
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeTensorTraceLast NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualOrdinaryChartCoefficients ActualOrdinaryCurvaturePolynomial
open ActualOrdinaryMaximalL2 ActualOrdinaryFourRowReadout ActualOrdinaryLowerRows
open ActualFiniteFormalAdjointIdentification ActualOrdinaryRowFormalIdentification
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualReferencePairClosure ActualReferencePairUnweightedSource
open ActualReferencePairOrdinaryWeak ActualOrdinaryTensorOutputRows ActualOrdinarySmoothCoreWeak
open ActualH0OrdinaryReadoutPhysical FiniteLocalSmoothFormalTranspose

private theorem local_source_eq_of_tests
    (U : Set (Model 4)) (hU : IsOpen U) (f g : Model 4 → ℝ)
    (hf : LocallyL2 U f) (hg : LocallyL2 U g)
    (htests : ∀ psi : Model 4 → ℝ, ContDiff ℝ ∞ psi → HasCompactSupport psi →
      tsupport psi ⊆ U → (∫ z, f z * psi z) = ∫ z, g z * psi z) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U → f z = g z := by
  have hfg : LocallyL2 U (fun z => f z-g z) := fun P hP hPU =>
    (hf P hP hPU).sub (hg P hP hPU)
  have he := nativeLocallyL2_ae_zero_of_test_identity U hU (fun z => f z-g z) hfg (by
    intro psi hpsi hcompact hsupport
    have hs0 (z : Model 4) (hz : z ∉ tsupport psi) : psi z = 0 :=
      image_eq_zero_of_notMem_tsupport hz
    have hfint := nativeLocalL2_testPairing_integrable U f hf
      (tsupport psi) hcompact hsupport psi hpsi.continuous.continuousOn hs0
    have hgint := nativeLocalL2_testPairing_integrable U g hg
      (tsupport psi) hcompact hsupport psi hpsi.continuous.continuousOn hs0
    have hmul : (fun z => psi z*(f z-g z)) =
        (fun z => f z*psi z-g z*psi z) := by
      funext z
      ring
    rw [hmul,integral_sub hfint hgint,htests psi hpsi hcompact hsupport,sub_self])
  exact he.mono (fun z hz hzU => sub_eq_zero.mp (hz hzU))

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

private theorem smooth_native_output_rows_locallyL2
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (r : Fin 4) (out : Fin coefficientDimension) :
    LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualOrdinaryScalarSourceRows S q z0
        (nativeTensorTraceLast S.metricData.metric
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT))
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)) r out) := by
  let D := nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
  have hD : SmoothTensor AdjointModel D :=
    nativeCovariantTensor_smooth AdjointModel coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  let R := fun z => ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
    (fun a b => ordinaryTensorCoefficient S q D ![a,b] z) r
  letI : FiniteDimensional ℝ AdjointModel := coefficientBasis.finiteDimensional_of_finite
  let C : AdjointModel →L[ℝ] ℝ := (coefficientBasis.coord out).toContinuousLinearMap
  have hR : ContDiffOn ℝ ∞ R U := ordinaryFourJetReadout_contDiffOn
    S.completion S.metricData.metric q z0 U (fun _ hz => hz.1)
    (fun z a b => ordinaryTensorCoefficient S q D ![a,b] z)
    (fun a b => ordinaryTensorCoefficient_contDiffOn S q D ![a,b] hD) r
  intro P hP hPU
  have hm := nativeContinuousOn_compact_memLp P hP (fun z => C (R z))
    ((C.continuous.comp_continuousOn hR.continuousOn).mono hPU)
  apply (memLp_congr_ae ?_).mpr hm
  filter_upwards [ae_restrict_mem hP.measurableSet] with z hzP
  exact actualOrdinaryTensorOutput_scalarRows S q z0 z (hPU hzP) D r out

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hS hphi in
/-- The actual ordinary output rows of a SAME smooth pair representative
are the original pair's unweighted source, almost everywhere.  No first
jet integrability is an input.  The scalar minus sign and SD factor two
are contained in the unchanged actualOrdinaryScalarSourceRows. -/
theorem actualReferencePairSmooth_ordinary_source_rows_ae
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (x : actualReferencePairSpace S D0)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (hphysical : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) :
    ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
      ∀ (r : Fin 4) (out : Fin coefficientDimension),
        actualReferencePairOrdinarySource S hS hphi D0 q z0 x r out z =
          actualOrdinaryScalarSourceRows S q z0
            (nativeTensorTraceLast S.metricData.metric
              (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT))
            (nativeTensorSelfDualOutput S.bundle S.metricData.metric
              (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)) r out z := by
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  have hU : IsOpen U := nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q
  have hvalue := actualH0OrdinaryFrozenValue_physical_ae S hS q z0
    (actualReferencePairValue S D0 x) T hphysical
  have hrow (r : Fin 4) (out : Fin coefficientDimension) :
      ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U →
        actualReferencePairOrdinarySource S hS hphi D0 q z0 x r out z =
          actualOrdinaryScalarSourceRows S q z0
            (nativeTensorTraceLast S.metricData.metric
              (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT))
            (nativeTensorSelfDualOutput S.bundle S.metricData.metric
              (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)) r out z := by
    apply local_source_eq_of_tests U hU _ _
      (actualReferencePairOrdinarySource_locallyL2 S hS hphi D0 q z0 x r out)
      (smooth_native_output_rows_locallyL2 S q z0 T hT r out)
    intro psi hpsi hcompact hsupport
    have hp := actualReferencePairOrdinary_compact_test S hS hphi D0 hD0 q z0 hz0
      r out psi hpsi hcompact hsupport x
    have hs := actualOrdinarySmoothReference_compact_test S q z0 hz0 T hT
      r out psi hpsi hcompact hsupport
    have he : (fun z => ∑ i : Fin 4 × Fin coefficientDimension,
        actualReferencePairOrdinaryValue S hS D0 q z0 x i.1 i.2 z *
          finiteFormalTranspose
            (actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
            (actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
            psi (EuclideanSpace.basisFun (Fin 4) ℝ) z) =ᵐ[volume]
        (fun z => ∑ i : Fin 4 × Fin coefficientDimension,
          actualOrdinaryFrozenScalarValue S q z0 T i.1 i.2 z *
            finiteFormalTranspose
              (actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
              (actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
              psi (EuclideanSpace.basisFun (Fin 4) ℝ) z) := by
      filter_upwards [hvalue] with z hz
      apply Finset.sum_congr rfl
      intro i _
      by_cases hzU : z ∈ U
      · exact congrArg (fun t => t * finiteFormalTranspose
          (actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
          (actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
          psi (EuclideanSpace.basisFun (Fin 4) ℝ) z) (hz hzU i.1 i.2)
      · have hzsupport : z ∉ tsupport psi := fun hzpsi => hzU (hsupport hzpsi)
        rw [finiteFormalTranspose_zero_off_testSupport _ _ psi _ z hzsupport]
        simp only [mul_zero]
    exact hp.symm.trans ((integral_congr_ae he).trans hs)
  filter_upwards [ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun out => hrow r out))]
    with z hz
  intro hzU r out
  exact hz r out hzU

#print axioms actualReferencePairSmooth_ordinary_source_rows_ae
end KnotHolonomy.ContractRevision20261030.ActualReferencePairSmoothOrdinaryRows
end
