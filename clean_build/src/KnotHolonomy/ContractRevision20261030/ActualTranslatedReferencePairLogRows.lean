import KnotHolonomy.ContractRevision20261030.ActualTranslatedReferencePairNormalWeak
import KnotHolonomy.ContractRevision20261030.ActualRegularTranslatedNormalLog
import KnotHolonomy.ContractRevision20261030.ActualReferencePairCoupledLowerMatrix

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: not elaborated, compiled, or kernel checked.

The SAME closed low pair's translated logarithmic H0 outputs are the
fixed baseline logarithmic matrix applied to its translated H0 value.
The physical LogTensor theorem applies to this rough value. Physical
trace and self-dual readbacks are transported almost everywhere on each
compact FULL normal patch before using the off-axis product-end row
dictionary. Nothing is prescribed pointwise on the null axis.

The original full-positive Regular weight supplies the exact tail
logarithm shift -delta(side)*c through ActualRegularTranslatedNormalLog.
The BASE patch is required to lie in the actual end with time > 1 at
its off-axis cover points. This is the original exact tail, not a new
profile-dependent threshold, and no interior patch is treated as a tail.
Thus the baseline log row, principal row, reference connection and LC
row have no translation parameter c. The complete corrected source is
F + L f, with the original L = -Log - B + div(A), and f is the same
translated pair value. F is the original pair output's minus-scalar /
twice-self-dual readout; if Bx=Jy it is literally the corresponding
genuine target forcing. No regularity of the corrected source or of the
pair beyond H0 is assumed.

The compact-test weak flux follows from the already supplied translated
pair weak equation, full-patch value/source L2, and compact AE source
replacement. Patch and coefficients precede c,D0,x. This file supplies
no cutoff norm estimate, overlap sum, global jet bound or high-core
admission. Those remaining actual directions are separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedReferencePairLogRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev ASDDomains
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeTranslatedCoverGradient NativeCovariantCalculus NativeTensorTraceLast
open NativeWeakCurvatureConstruction NativeNormalCoverAlmostEverywhere
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.TraceLinearMap
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualTranslatedNormalTensorJet
open ActualNormalCoulombCoefficients ActualNormalScalarUnitComparison ActualNormalFrozenScalarUnits
open ActualNormalFourSourceL2 ActualNormalCoulombValueL2
open ActualFormalTransposeFiniteFlux ActualSignedNormalFiniteFlux ActualOffAxisCoulombLocalGain
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualReferencePairLogTensor ActualReferencePairUnweightedSource
open ActualAuxiliaryTargetH0Linear ActualH0SelfDualOutputMap ActualCanonicalH0PhysicalReadout
open ActualNormalScalarReadoutLinear ActualRegularLogLocalMatrices ActualRegularTranslatedNormalLog
open ActualTranslatedCanonicalH0Tests ActualTranslatedCanonicalRestrictedEnergy
open ActualTranslatedNormalSelfDualRows ActualTranslatedReferencePairNormalWeak
open ActualReferencePairCoupledLowerMatrix ActualCoulombCoupledLowerGain

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- Same original output and the same translated canonical H0 readouts.
The two fixed scalar maps retain minus scalar and twice SD2. -/
def actualTranslatedReferencePairNormalForcing
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (c : ℝ) (hc : 0 ≤ c)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) (r : Fin 4) (out : Fin coefficientDimension)
    (z : Model 4) : ℝ :=
  coefficientBasis.repr (actualNormalTensorSourceRows S s z0
    (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 0
      (actualLowerTargetScalarH0Map S (actualReferencePairOutput S D0 x)))
    (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 2
      (actualLowerTargetTwoH0Map S (actualReferencePairOutput S D0 x))) r z) out

theorem actualTranslatedReferencePairNormalForcing_of_output
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (c : ℝ) (hc : 0 ≤ c)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) (y : actualGraphTarget S)
    (hout : actualReferencePairOutput S D0 x = actualHighToBaseTarget S y) :
    actualTranslatedReferencePairNormalForcing S hS side anchor q0 s z0 c hc D0 x =
      fun r out z => coefficientBasis.repr (actualNormalTensorSourceRows S s z0
        (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 0
          (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y)))
        (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 2
          (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y))) r z) out := by
  unfold actualTranslatedReferencePairNormalForcing
  rw [hout]

/-- This AE subtraction follows from the bounded translated H0 map;
it is not a pointwise linearity assertion for the chosen representatives. -/
private theorem translatedCanonicalH0_sub_ae
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (c : ℝ) (hc : 0 ≤ c) (p : ℕ) (v w : OriginalTensorSobolevModule S p 0) :
    actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p (v-w) =ᵐ[volume.restrict P]
      actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v -
        actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p w := by
  let A := actualTranslatedCanonicalH0Map S hS side anchor q0 s P hP hsub hend ht c hc p
  filter_upwards [actualTranslatedCanonicalH0Map_ae S hS side anchor q0 s
      P hP hsub hend ht c hc p (v-w),
    actualTranslatedCanonicalH0Map_ae S hS side anchor q0 s P hP hsub hend ht c hc p v,
    actualTranslatedCanonicalH0Map_ae S hS side anchor q0 s P hP hsub hend ht c hc p w,
    Lp.coeFn_sub (A v) (A w)] with z hvw hv hw hsubLp
  change actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p (v-w) z =
    actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v z -
      actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p w z
  calc
    _ = A (v-w) z := hvw.symm
    _ = (A v-A w) z := by rw [map_sub]
    _ = A v z-A w z := hsubLp
    _ = _ := by rw [hv,hw]

variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

def actualTranslatedReferencePairNormalLogRows
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (c : ℝ) (hc : 0 ≤ c)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) (r : Fin 4) (out : Fin coefficientDimension)
    (z : Model 4) : ℝ :=
  coefficientBasis.repr (actualNormalTensorSourceRows S s z0
    (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 0
      (originalSobolevTraceMap S hS 0 0 (actualReferencePairLogTensorMap S hS hphi D0 x)))
    (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 2
      (actualH0SelfDualOutputMap S hS (actualReferencePairLogTensorMap S hS hphi D0 x))) r z) out

theorem actualTranslatedReferencePairNormalLogRows_matrix_ae
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (c : ℝ) (hc : 0 ≤ c)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) (x : actualReferencePairSpace S D0) :
    ∀ᵐ z ∂volume.restrict P, ∀ r out,
      actualTranslatedReferencePairNormalLogRows S hS hphi side anchor q0 s z0 c hc D0 x r out z =
        ∑ i : Fin 4 × Fin coefficientDimension,
          actualNormalLogScalarMatrix S hphi s z0 r out i.1 i.2 z *
            actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x i.1 i.2 z := by
  let b := actualCanonicalTensor S hS 1 0 0 (actualReferencePairValue S D0 x)
  have hb := actualCanonicalH0_physical S hS 1 (actualReferencePairValue S D0 x)
  have hlog := actualReferencePairLogTensor_physical S hS hphi D0 x b hb
  have htrace := originalSobolevTraceMap_physical S hS 0 0
    (actualReferencePairLogTensorMap S hS hphi D0 x)
    (nativeLogTensor S.bundle S.weight b) hlog
  have htwo := actualH0SelfDualOutputMap_physical S hS
    (actualReferencePairLogTensorMap S hS hphi D0 x)
    (nativeLogTensor S.bundle S.weight b) hlog
  have h0 := actualTranslatedCanonicalH0Tensor_physical_ae S hS side anchor q0 s
    P hP hsub hend ht c hc 0 _ _ htrace
  have h2 := actualTranslatedCanonicalH0Tensor_physical_ae S hS side anchor q0 s
    P hP hsub hend ht c hc 2 _ _ htwo
  filter_upwards [h0,h2,ae_restrict_mem hP.measurableSet,
    ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz0' hz2' hzP hn
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
    ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
      (S.atlas.charts s).chart z (hsub hzP) hn⟩
  intro r out
  have hrow := (actualTranslatedNormalTensorOutput_fourRows S hS
    side anchor c hc q0 s zz (hend zz hzP) (ht zz hzP) z0 hz0
    (nativeLogTensor S.bundle S.weight b) r).trans
      (actualRegularLog_translatedNormalRows S hphi side anchor c hc q0 s z0 b zz
        (hend zz hzP) (ht zz hzP) r)
  calc
    actualTranslatedReferencePairNormalLogRows S hS hphi side anchor q0 s z0 c hc D0 x r out z =
        coefficientBasis.repr (actualNormalTensorSourceRows S s z0
          (actualTranslatedNormalTensor S side anchor c hc q0 s
            (nativeTensorTraceLast S.metricData.metric (nativeLogTensor S.bundle S.weight b)))
          (actualTranslatedNormalTensor S side anchor c hc q0 s
            (nativeTensorSelfDualOutput S.bundle S.metricData.metric
              (nativeLogTensor S.bundle S.weight b))) r z) out := by
      unfold actualTranslatedReferencePairNormalLogRows
      simp only [← actualNormalScalarSourceMaps_apply S s z0 r out]
      rw [hz0',hz2']
    _ = coefficientBasis.repr (actualNormalLogRowOperator S hphi s z0 r z
        (actualTranslatedNormalTensor S side anchor c hc q0 s b z)) out :=
      congrArg (fun a : AdjointModel => coefficientBasis.repr a out) hrow
    _ = _ := by
      simpa only [actualTranslatedReferencePairNormalValue,b] using
        actualNormalLogScalarMatrix_expansion S hphi s z0 hz0 r out
          (actualTranslatedNormalTensor S side anchor c hc q0 s b) z

private theorem real_two_row_subtraction (a b c d : ℝ) :
    (a-b)+(c-d) = (a+c)-(b+d) := by ring

private theorem translatedCanonicalNormalRows_sub_ae
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (c : ℝ) (hc : 0 ≤ c)
    (v0 w0 : OriginalTensorSobolevModule S 0 0)
    (v2 w2 : OriginalTensorSobolevModule S 2 0) :
    ∀ᵐ z ∂volume.restrict P, ∀ r out,
      coefficientBasis.repr (actualNormalTensorSourceRows S s z0
        (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 0 (v0-w0))
        (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 2 (v2-w2)) r z) out =
      coefficientBasis.repr (actualNormalTensorSourceRows S s z0
        (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 0 v0)
        (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 2 v2) r z) out -
      coefficientBasis.repr (actualNormalTensorSourceRows S s z0
        (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 0 w0)
        (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 2 w2) r z) out := by
  filter_upwards [translatedCanonicalH0_sub_ae S hS side anchor q0 s P hP hsub hend ht
      c hc 0 v0 w0,
    translatedCanonicalH0_sub_ae S hS side anchor q0 s P hP hsub hend ht c hc 2 v2 w2]
    with z hz0 hz2
  intro r out
  rw [← actualNormalScalarSourceMaps_apply S s z0 r out
      (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 0 (v0-w0))
      (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 2 (v2-w2)) z,
    ← actualNormalScalarSourceMaps_apply S s z0 r out
      (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 0 v0)
      (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 2 v2) z,
    ← actualNormalScalarSourceMaps_apply S s z0 r out
      (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 0 w0)
      (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc 2 w2) z,
    hz0,hz2]
  simp only [Pi.sub_apply,map_sub]
  exact real_two_row_subtraction _ _ _ _

theorem actualTranslatedReferencePairNormalSource_forcing_log_ae
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (c : ℝ) (hc : 0 ≤ c)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) (x : actualReferencePairSpace S D0) :
    ∀ᵐ z ∂volume.restrict P, ∀ r out,
      actualTranslatedReferencePairNormalSource S hS hphi side anchor q0 s z0 c hc D0 x r out z =
        actualTranslatedReferencePairNormalForcing S hS side anchor q0 s z0 c hc D0 x r out z -
          ∑ i : Fin 4 × Fin coefficientDimension,
            actualNormalLogScalarMatrix S hphi s z0 r out i.1 i.2 z *
              actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x i.1 i.2 z := by
  have hs := translatedCanonicalNormalRows_sub_ae S hS side anchor q0 s z0 P hP hsub hend ht c hc
    (actualLowerTargetScalarH0Map S (actualReferencePairOutput S D0 x))
    (originalSobolevTraceMap S hS 0 0 (actualReferencePairLogTensorMap S hS hphi D0 x))
    (actualLowerTargetTwoH0Map S (actualReferencePairOutput S D0 x))
    (actualH0SelfDualOutputMap S hS (actualReferencePairLogTensorMap S hS hphi D0 x))
  filter_upwards [hs,actualTranslatedReferencePairNormalLogRows_matrix_ae S hS hphi
    side anchor q0 s z0 hz0 P hP hsub hend ht c hc D0 x] with z hz hlog
  intro r out
  have hsubrows :
      actualTranslatedReferencePairNormalSource S hS hphi side anchor q0 s z0 c hc D0 x r out z =
        actualTranslatedReferencePairNormalForcing S hS side anchor q0 s z0 c hc D0 x r out z -
          actualTranslatedReferencePairNormalLogRows S hS hphi side anchor q0 s z0 c hc D0 x r out z := by
    simpa only [actualTranslatedReferencePairNormalSource,actualTranslatedReferencePairNormalForcing,
      actualTranslatedReferencePairNormalLogRows,
      actualReferencePairScalarSourceMap,actualReferencePairTwoSourceMap,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply] using hz r out
  exact hsubrows.trans (congrArg
    (fun a : ℝ => actualTranslatedReferencePairNormalForcing S hS side anchor q0 s z0 c hc D0 x r out z - a)
    (hlog r out))

def actualTranslatedReferencePairNormalCorrectedSource
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (c : ℝ) (hc : 0 ≤ c)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) (out : Fin coefficientDimension) (r : Fin 4) :
    Model 4 → ℝ :=
  finiteCorrectedSource
    (fun i : Fin 4 × Fin coefficientDimension =>
      actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
    (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
    (fun i => actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x i.1 i.2)
    (actualTranslatedReferencePairNormalSource S hS hphi side anchor q0 s z0 c hc D0 x r out)
    (EuclideanSpace.basisFun (Fin 4) ℝ)

private theorem corrected_source_matrix_algebra
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (log b : ι → ℝ) (da : ι → κ → ℝ) (f : ι → ℝ) (F : ℝ) :
    (F - ∑ i, log i*f i) - (∑ i, b i*f i) + (∑ i, ∑ d, da i d*f i) =
      F + ∑ i, (-log i-b i+∑ d, da i d)*f i := by
  simp only [add_mul,sub_mul,neg_mul,Finset.sum_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  ring

theorem actualTranslatedReferencePairNormalCorrectedSource_coupled_ae
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (c : ℝ) (hc : 0 ≤ c)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) (x : actualReferencePairSpace S D0) :
    ∀ᵐ z ∂volume.restrict P, ∀ r out,
      actualTranslatedReferencePairNormalCorrectedSource S hS hphi side anchor q0 s z0 c hc D0 x out r z =
        coupledLowerSource (actualReferencePairNormalCoupledLowerMatrix S hS hphi s z0)
          (actualTranslatedReferencePairNormalForcing S hS side anchor q0 s z0 c hc D0 x)
          (actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x) r out z := by
  filter_upwards [actualTranslatedReferencePairNormalSource_forcing_log_ae S hS hphi
    side anchor q0 s z0 hz0 P hP hsub hend ht c hc D0 x] with z hz
  intro r out
  simp only [actualTranslatedReferencePairNormalCorrectedSource,finiteCorrectedSource,
    coupledLowerSource,actualReferencePairNormalCoupledLowerMatrix]
  rw [hz r out]
  exact corrected_source_matrix_algebra
    (fun i : Fin 4 × Fin coefficientDimension => actualNormalLogScalarMatrix S hphi s z0 r out i.1 i.2 z)
    (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2 z)
    (fun i d => fderiv ℝ (actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2 d) z
      (EuclideanSpace.basisFun (Fin 4) ℝ d))
    (fun i => actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x i.1 i.2 z)
    (actualTranslatedReferencePairNormalForcing S hS side anchor q0 s z0 c hc D0 x r out z)

private theorem compact_test_integral_congr
    (F G test : Model 4 → ℝ) (hc : HasCompactSupport test)
    (he : F =ᵐ[volume.restrict (tsupport test)] G) :
    (∫ z, F z*test z) = ∫ z, G z*test z := by
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hc.isCompact.measurableSet).mp he] with z hz
  by_cases hzP : z ∈ tsupport test
  · rw [hz hzP]
  · simp only [image_eq_zero_of_notMem_tsupport hzP,mul_zero]

/-- Same scalar-principal flux, same value and genuine forcing, and the
fixed original complete lower matrix. Tests retain the original off-axis
support condition; the L2 readouts and smooth coefficients are full-cover. -/
theorem actualTranslatedReferencePairNormal_coupled_weakFlux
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
    (hD0 : actualGraphRealizes S (fun _ => 0) D0) (x : actualReferencePairSpace S D0)
    (r : Fin 4) (out : Fin coefficientDimension)
    (test : Model 4 → ℝ) (hTest : ContDiff ℝ ∞ test) (hcompact : HasCompactSupport test)
    (hsupport : tsupport test ⊆ V ∩ {z | ASDGeometry.normalProjection z ≠ 0}) :
    (∫ z, coupledLowerSource (actualReferencePairNormalCoupledLowerMatrix S hS hphi s z0)
      (actualTranslatedReferencePairNormalForcing S hS side anchor q0 s z0 c hc D0 x)
      (actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x) r out z*test z) =
      -(∑ p : Fin 4 × Fin 4, ∫ z,
        actualCoulombLocalFlux (actualNormalCoulombCoefficient S s z0)
          (fun j => actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x j out)
          r p z*fderiv ℝ test z (actualCoulombFluxDirections p)) := by
  have hsV : tsupport test ⊆ V := fun z hz => (hsupport hz).1
  have hsOff : tsupport test ⊆ V ∩ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := by
    intro z hz
    exact ⟨(hsupport hz).1,actualOffAxisSource_mem_of_normalProjection_ne_zero
      S.completion nu (S.atlas.charts s).chart z (hsub (hsupport hz).1) (hsupport hz).2⟩
  have hflux := finiteFormalTranspose_weak_flux (n := 4)
    (ι := Fin 4 × Fin coefficientDimension) (κ := Fin 4) V hV
    (fun i => actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
    (fun i d => (actualNormalScalarPrincipalCoefficient_contDiffOn S hS s z0 r out i.1 i.2 d).mono hsub)
    (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
    (fun i => actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x i.1 i.2)
    (fun i => (actualNormalLowerScalarMatrix_contDiffOn S hS s z0 r out i.1 i.2).continuousOn.mono hsub)
    (fun i => actualTranslatedReferencePairNormalValue_locallyL2 S hS
      side anchor q0 s z0 V hsub hend ht c hc D0 x i.1 i.2)
    (actualTranslatedReferencePairNormalSource S hS hphi side anchor q0 s z0 c hc D0 x r out)
    (actualTranslatedReferencePairNormalSource_locallyL2 S hS hphi
      side anchor q0 s z0 V hsub hend ht c hc D0 x r out)
    (EuclideanSpace.basisFun (Fin 4) ℝ) test hTest hcompact hsV
    (actualTranslatedReferencePairNormal_compact_test S hS hphi
      side anchor q0 s z0 hz0 V hV hsub hend ht c hc D0 hD0 r out
      test hTest hcompact hsOff x)
  rw [actualNormalScalarPrincipal_flux_sum S s z0 r out
    (actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x) test] at hflux
  have he : actualTranslatedReferencePairNormalCorrectedSource S hS hphi
      side anchor q0 s z0 c hc D0 x out r =ᵐ[volume.restrict (tsupport test)]
        coupledLowerSource (actualReferencePairNormalCoupledLowerMatrix S hS hphi s z0)
          (actualTranslatedReferencePairNormalForcing S hS side anchor q0 s z0 c hc D0 x)
          (actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x) r out := by
    filter_upwards [actualTranslatedReferencePairNormalCorrectedSource_coupled_ae S hS hphi
      side anchor q0 s z0 hz0 (tsupport test) hcompact.isCompact
      (fun z hz => hsub (hsV hz)) (fun z hz => hend z (hsV hz)) (fun z hz => ht z (hsV hz))
      c hc D0 x] with z hz
    exact hz r out
  calc
    _ = ∫ z, actualTranslatedReferencePairNormalCorrectedSource S hS hphi
        side anchor q0 s z0 c hc D0 x out r z*test z :=
      (compact_test_integral_congr _ _ test hcompact he).symm
    _ = _ := by
      simpa only [actualTranslatedReferencePairNormalCorrectedSource,Fintype.sum_prod_type,
        actualCoulombLocalFlux,actualCoulombFluxDirections] using hflux

#print axioms actualTranslatedReferencePairNormalForcing_of_output
#print axioms actualTranslatedReferencePairNormalLogRows_matrix_ae
#print axioms actualTranslatedReferencePairNormalSource_forcing_log_ae
#print axioms actualTranslatedReferencePairNormalCorrectedSource_coupled_ae
#print axioms actualTranslatedReferencePairNormal_coupled_weakFlux
end KnotHolonomy.ContractRevision20261030.ActualTranslatedReferencePairLogRows
end
