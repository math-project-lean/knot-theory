import KnotHolonomy.ContractRevision20261030.ActualTranslatedCanonicalH0Tests
import KnotHolonomy.ContractRevision20261030.ActualTranslatedCanonicalRestrictedEnergy
import KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalSmoothWeak
import KnotHolonomy.ContractRevision20261030.ActualReferencePairUnweightedSource

/-!
SOURCE_ONLY: not elaborated, compiled, or kernel checked.

The original closed low pair satisfies the fixed translated normal weak
system. Its value is the already defined literal translated canonical
H0 value. Its source is the original pair output minus the actual
weight-log tensor, read by the original minus-scalar/twice-SD2 rows.

The compact-test equation is proved on the original smooth m-core and
passes by bounded H0 readouts to its dense pair closure. There is no
weak-equation, integrability, source-smoothness, or higher-pair-jet input.
The value and source are L2 on the full patch including its axis; tests
are compactly supported off-axis exactly as in the original normal
gain receiver. The chosen patch and coefficient matrices precede c,
D0, and the pair. All coefficients in the displayed weak equation are
the fixed baseline principal/reference/LC coefficients.

This file deliberately retains the unweighted-source map, whose actual
log subtraction is already proved on the original pair. Replacing its
translated log readout by the fixed Regular delta matrix and inserting
genuine high forcing into the localized weak carrier are subsequent
actual identifications, not assumptions or conclusions of this file.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedReferencePairNormalWeak
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev CovariantSobolev ASDDomains
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeTranslatedCoverGradient NativeCovariantCalculus NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualNormalScalarUnitComparison ActualNormalFrozenScalarUnits
open ActualNormalCoulombValueL2 ActualNormalFourSourceL2 ActualFiniteFormalAdjointIdentification
open ActualTranslatedNormalTensorJet
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualBackgroundBracketInterior
open ActualReferencePairClosure ActualReferencePairCoreReadout ActualReferencePairUnweightedSource
open ActualNormalScalarReadoutLinear FiniteLocalSmoothFormalTranspose
open ActualTranslatedCanonicalH0Tests ActualTranslatedCanonicalRestrictedEnergy ActualTranslatedNormalSmoothWeak

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

def actualTranslatedReferencePairNormalSource
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (c : ℝ) (hc : 0 ≤ c)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) (r : Fin 4) (out : Fin coefficientDimension)
    (z : Model 4) : ℝ :=
  coefficientBasis.repr (actualNormalTensorSourceRows S s z0
    (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 0
      (actualReferencePairScalarSourceMap S hS hphi D0 x))
    (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 2
      (actualReferencePairTwoSourceMap S hS hphi D0 x)) r z) out

theorem actualTranslatedReferencePairNormalValue_locallyL2
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (V : Set (Model 4))
    (hsub : V ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ V → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ V → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (c : ℝ) (hc : 0 ≤ c)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) (j : Fin 4) (out : Fin coefficientDimension) :
    LocallyL2 V (actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x j out) := by
  intro P hP hPV
  exact actualNormalFrozenScalarCoefficient_memLp S s z0 j out _ _
    (actualTranslatedCanonicalH0Tensor_memLp S hS side anchor q0 s P hP
      (fun z hz => hsub (hPV hz)) (fun z hz => hend z (hPV hz)) (fun z hz => ht z (hPV hz))
      c hc 1 (actualReferencePairValue S D0 x))

theorem actualTranslatedReferencePairNormalSource_locallyL2
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (V : Set (Model 4))
    (hsub : V ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ V → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ V → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (c : ℝ) (hc : 0 ≤ c)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) (r : Fin 4) (out : Fin coefficientDimension) :
    LocallyL2 V
      (actualTranslatedReferencePairNormalSource S hS hphi side anchor q0 s z0 c hc D0 x r out) := by
  intro P hP hPV
  exact (coefficientBasis.coord out).toContinuousLinearMap.comp_memLp'
    (actualNormalTensorSourceRows_memLp S s z0 _ _ _
      (actualTranslatedCanonicalH0Tensor_memLp S hS side anchor q0 s P hP
        (fun z hz => hsub (hPV hz)) (fun z hz => hend z (hPV hz)) (fun z hz => ht z (hPV hz))
        c hc 0 (actualReferencePairScalarSourceMap S hS hphi D0 x))
      (actualTranslatedCanonicalH0Tensor_memLp S hS side anchor q0 s P hP
        (fun z hz => hsub (hPV hz)) (fun z hz => hend z (hPV hz)) (fun z hz => ht z (hPV hz))
        c hc 2 (actualReferencePairTwoSourceMap S hS hphi D0 x)) r)

theorem actualTranslatedReferencePairNormal_compact_test
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (V : Set (Model 4)) (hV : IsOpen V)
    (hsub : V ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ V → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ V → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (c : ℝ) (hc : 0 ≤ c)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (r : Fin 4) (out : Fin coefficientDimension)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hpc : HasCompactSupport psi)
    (hps : tsupport psi ⊆ V ∩ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (x : actualReferencePairSpace S D0) :
    (∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
      actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x i.1 i.2 z *
        finiteFormalTranspose
          (actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
          (actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
          psi (EuclideanSpace.basisFun (Fin 4) ℝ) z) =
      ∫ z, actualTranslatedReferencePairNormalSource S hS hphi side anchor q0 s z0 c hc D0 x r out z*psi z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let P := tsupport psi
  have hPV : P ⊆ V := fun z hz => (hps hz).1
  have hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart :=
    fun z hz => hsub (hPV hz)
  have hPend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side :=
    fun z hz => hend z (hPV hz)
  have hPt : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val :=
    fun z hz => ht z (hPV hz)
  let tau := fun i : Fin 4 × Fin coefficientDimension =>
    finiteFormalTranspose (actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
      (actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
      psi (EuclideanSpace.basisFun (Fin 4) ℝ)
  have htau (i : Fin 4 × Fin coefficientDimension) : ContinuousOn (tau i) P :=
    (finiteFormalTranspose_continuousOn V hV
      _ (fun k => (actualNormalScalarPrincipalCoefficient_contDiffOn S hS s z0 r out i.1 i.2 k).mono hsub)
      _ psi ((actualNormalLowerScalarMatrix_contDiffOn S hS s z0 r out i.1 i.2).continuousOn.mono hsub)
      hpsi _).mono hPV
  have htz (i : Fin 4 × Fin coefficientDimension) (z : Model 4) (hz : z ∉ P) : tau i z = 0 :=
    finiteFormalTranspose_zero_off_testSupport _ _ psi _ z hz
  have hI (y : actualReferencePairSpace S D0) (i : Fin 4 × Fin coefficientDimension) :
      Integrable (fun z => actualTranslatedReferencePairNormalValue S hS
        side anchor q0 s z0 c hc D0 y i.1 i.2 z*tau i z) :=
    nativeLocalL2_testPairing_integrable V _
      (actualTranslatedReferencePairNormalValue_locallyL2 S hS side anchor q0 s z0
        V hsub hend ht c hc D0 y i.1 i.2) P hpc hPV (tau i) (htau i) (htz i)
  have hleft : Continuous (fun y : actualReferencePairSpace S D0 =>
      ∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
        actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 y i.1 i.2 z*tau i z) := by
    have he : (fun y : actualReferencePairSpace S D0 =>
        ∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
          actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 y i.1 i.2 z*tau i z) =
      (fun y : actualReferencePairSpace S D0 =>
        ∑ i : Fin 4 × Fin coefficientDimension,
          ∫ z, actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 y i.1 i.2 z*tau i z) := by
      funext y
      exact integral_finsetSum Finset.univ (fun i _ => hI y i)
    rw [he]
    apply continuous_finset_sum Finset.univ
    intro i _
    simpa only [actualNormalFrozenScalarMap_apply,actualTranslatedReferencePairNormalValue,
      actualTranslatedCanonicalH0Tensor,Function.comp_def] using
      (actualTranslatedCanonicalH0_testPairing_continuous S hS side anchor q0 s
        P hpc hPU hPend hPt c hc 1 (actualNormalFrozenScalarMap S s z0 i.1 i.2)
        (tau i) (htau i) (htz i)).comp (actualReferencePairValue S D0).continuous
  have hright : Continuous (fun y : actualReferencePairSpace S D0 =>
      ∫ z, actualTranslatedReferencePairNormalSource S hS hphi side anchor q0 s z0 c hc D0 y r out z*psi z) := by
    let L0 := actualReferencePairScalarSourceMap S hS hphi D0
    let L2 := actualReferencePairTwoSourceMap S hS hphi D0
    let C0 := actualNormalScalarSourceZeroMap r out
    let C2 := actualNormalScalarSourceTwoMap S s z0 r out
    have hp0 (z : Model 4) (hz : z ∉ P) : psi z = 0 := image_eq_zero_of_notMem_tsupport hz
    have he (y : actualReferencePairSpace S D0) :
        (∫ z, actualTranslatedReferencePairNormalSource S hS hphi side anchor q0 s z0 c hc D0 y r out z*psi z) =
        (∫ z, C0 (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 0 (L0 y) z)*psi z) +
        (∫ z, C2 (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 2 (L2 y) z)*psi z) := by
      rw [← integral_add
        (actualTranslatedCanonicalH0_testPairing_integrable S hS side anchor q0 s
          P hpc hPU hPend hPt c hc 0 C0 (L0 y) psi hpsi.continuous.continuousOn hp0)
        (actualTranslatedCanonicalH0_testPairing_integrable S hS side anchor q0 s
          P hpc hPU hPend hPt c hc 2 C2 (L2 y) psi hpsi.continuous.continuousOn hp0)]
      apply integral_congr_ae
      filter_upwards [] with z
      rw [← add_mul]
      exact congrArg (fun t => t*psi z)
        (actualNormalScalarSourceMaps_apply S s z0 r out _ _ z).symm
    have hcont :=
      ((actualTranslatedCanonicalH0_testPairing_continuous S hS side anchor q0 s
        P hpc hPU hPend hPt c hc 0 C0 psi hpsi.continuous.continuousOn hp0).comp L0.continuous).add
      ((actualTranslatedCanonicalH0_testPairing_continuous S hS side anchor q0 s
        P hpc hPU hPend hPt c hc 2 C2 psi hpsi.continuous.continuousOn hp0).comp L2.continuous)
    exact hcont.congr (fun y => (he y).symm)
  refine (actualReferencePairCore_dense S D0).induction_on
    (p := fun y => (∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
      actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 y i.1 i.2 z*tau i z) =
        ∫ z, actualTranslatedReferencePairNormalSource S hS hphi side anchor q0 s z0 c hc D0 y r out z*psi z)
    x (isClosed_eq hleft hright) ?_
  intro b
  let D := nativeCovariantTensor AdjointModel S.metricData.metric
    S.nativeAdjoint.val b.val.val b.val.property.1
  have hv := actualTranslatedCanonicalH0Tensor_physical_ae S hS side anchor q0 s
    P hpc hPU hPend hPt c hc 1 _ b.val.val (actualReferencePairValue_core_physical S D0 b)
  have hsource := actualReferencePair_unweightedCore_physical S hS hphi D0 hD0 b
  have hs0 := actualTranslatedCanonicalH0Tensor_physical_ae S hS side anchor q0 s
    P hpc hPU hPend hPt c hc 0 _ (nativeTensorTraceLast S.metricData.metric D) hsource.1
  have hs2 := actualTranslatedCanonicalH0Tensor_physical_ae S hS side anchor q0 s
    P hpc hPU hPend hPt c hc 2 _ (nativeTensorSelfDualOutput S.bundle S.metricData.metric D) hsource.2
  calc
    _ = ∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
        actualNormalFrozenScalarCoefficient S s z0 i.1 i.2
          (actualTranslatedNormalTensor S side anchor c hc q0 s b.val.val) z*tau i z := by
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' hpc.isCompact.measurableSet).mp hv] with z hz
      by_cases hzP : z ∈ P
      · apply Finset.sum_congr rfl
        intro i _
        apply congrArg (fun t => t*tau i z)
        simpa only [actualNormalFrozenScalarMap_apply,actualTranslatedReferencePairNormalValue,
          actualTranslatedCanonicalH0Tensor] using
          congrArg (actualNormalFrozenScalarMap S s z0 i.1 i.2) (hz hzP)
      · simp only [htz _ z hzP,mul_zero,Finset.sum_const_zero]
    _ = ∫ z, coefficientBasis.repr
        (actualNormalTensorSourceRows S s z0
          (actualTranslatedNormalTensor S side anchor c hc q0 s (nativeTensorTraceLast S.metricData.metric D))
          (actualTranslatedNormalTensor S side anchor c hc q0 s
            (nativeTensorSelfDualOutput S.bundle S.metricData.metric D)) r z) out*psi z :=
      actualTranslatedNormalSmoothReference_compact_test S hS side anchor q0 s z0 hz0
        V hV hsub hend ht c hc b.val.val b.val.property.1 r out psi hpsi hpc hps
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' hpc.isCompact.measurableSet).mp hs0,
        (ae_restrict_iff' hpc.isCompact.measurableSet).mp hs2] with z hz0 hz2
      by_cases hzP : z ∈ P
      · simp only [actualTranslatedReferencePairNormalSource,actualNormalTensorSourceRows,hz0 hzP,hz2 hzP]
      · have hp0 : psi z = 0 := image_eq_zero_of_notMem_tsupport hzP
        simp only [hp0,mul_zero]

#print axioms actualTranslatedReferencePairNormalValue_locallyL2
#print axioms actualTranslatedReferencePairNormalSource_locallyL2
#print axioms actualTranslatedReferencePairNormal_compact_test

end KnotHolonomy.ContractRevision20261030.ActualTranslatedReferencePairNormalWeak
end
