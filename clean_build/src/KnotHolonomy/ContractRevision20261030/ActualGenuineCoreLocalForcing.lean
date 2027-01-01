import KnotHolonomy.ContractRevision20261030.ActualAuxiliaryTargetH0Linear
import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0CoverPhysical
import KnotHolonomy.ContractRevision20261030.ActualGenuineTargetRangeApproximation
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSmoothAdmission
import KnotHolonomy.ContractRevision20261030.ActualH0OrdinaryReadouts
import KnotHolonomy.ContractRevision20261030.ActualH0NormalReadouts

/-!
SOURCE_ONLY until complete matching native and axiom receipts exist.

Only original genuine smooth target-core forcing is considered. Its two
literal H0 readouts have every finite local Fourier order, even though
the original core's global jet integrability is required only through
S.order-1. Ordinary smoothness and the ORIGINAL full-cover smooth lift
supply this conclusion through compact AE identities. No global higher
norm, reverse maximal-weak density or smoothness of a low unknown is
assumed. The original scalar minus sign, self-dual factor 2, original
measure, reference, source/target core and all weights are retained.

This supports the smooth-forcing approximation route after the verified
same-genuine-core range/low-solution sequence. It is a sufficient local
edge, not a claim that this route or all-orders regularity is necessary
for the original finite-order range lift. Global finite jet bounds and
original high-core admission remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualGenuineCoreLocalForcing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeModelScalarCoordinates
open NativeModelCovariantPartials NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualFrozenTwoTensorTrace
open ActualOrdinaryMaximalL2 ActualNormalFourSourceL2
open ActualNormalPhysicalFourRowDictionary ActualNormalDualRowTests
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualAuxiliaryTargetH0Linear
open ActualH0OrdinaryReadouts ActualH0NormalReadouts
open ActualCanonicalH0PhysicalReadout ActualCanonicalH0CoverPhysical
open ActualBackgroundBracketInterior ActualGenuineTargetRangeApproximation
open KnotHolonomy.ContractRevision20261021.OriginalCoreCoverJets
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open NativeFourierRegularity NativeNormalCoverAlmostEverywhere

private theorem localFourierSobolev_of_compact_ae
    (U : Set (Model 4)) (f g : Model 4 → ℝ) (r : ℝ)
    (hf : nativeLocalFourierSobolev U f r)
    (he : ∀ P : Set (Model 4), IsCompact P → P ⊆ U → f =ᵐ[volume.restrict P] g) :
    nativeLocalFourierSobolev U g r := by
  refine ⟨fun P hP hPU => (memLp_congr_ae (he P hP hPU)).mp (hf.1 P hP hPU),?_⟩
  intro psi hpsi hcompact hsub hLp
  have hLf := nativeLocalFourierSobolev_cutoff_memLp hf psi hpsi hcompact hsub
  have hfg : (fun z => psi z*f z) =ᵐ[volume] fun z => psi z*g z := by
    have hp := (ae_restrict_iff' hcompact.measurableSet).mp (he _ hcompact hsub)
    filter_upwards [hp] with z hz
    by_cases hzs : z ∈ tsupport psi
    · rw [hz hzs]
    · rw [image_eq_zero_of_notMem_tsupport hzs,zero_mul,zero_mul]
  rw [← nativeRealL2Distribution_ae_congr _ _ hLf hLp hfg]
  exact hf.2 psi hpsi hcompact hsub hLf

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- A genuine original smooth core tensor supplies arbitrary LOCAL orders
to the same H0 class. No global higher Sobolev membership is inserted. -/
theorem actualCoreH0_chart_all_localOrders
    (q : ASDGeometry.Complement S.completion) (p k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (v : OriginalTensorSobolevModule S p 0)
    (he : v.val 0 = (actualBracketCoreElement S p k b).val 0)
    (ell : ℕ) (index : Fin p → Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualCanonicalChartScalar S hS q p 0 0 index out v) (ell : ℝ) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  let f := tensorCoefficient AdjointModel coefficientBasis b.val.val q index out
  have hU : IsOpen U := nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q
  have hf : ContDiffOn ℝ ∞ f U :=
    nativeSmoothTensorCoefficient_contDiffOn AdjointModel coefficientBasis
      b.val.val b.val.property.1 q index out
  have hp := actualPhysicalH0_of_zeroJet_eq S p k v
    (actualBracketCoreElement S p k b) b.val.val he (originalCore_physical_self S p k b)
  apply localFourierSobolev_of_compact_ae U f _ (ell : ℝ)
    (nativeLocalFourierSobolev_of_contDiffOn U hU f hf ell)
  intro P hP hPU
  have hc := actualCanonicalH0_chart_eq_physical_ae S hS p v b.val.val hp q index out
  filter_upwards [ae_restrict_of_ae hc,ae_restrict_mem hP.measurableSet] with z hz hzP
  exact (hz (hPU hzP)).symm

/-- The ORIGINAL smooth full-cover lift supplies all local orders including
axis-crossing compact sets. Equality with the physical pullback is used only
off-axis, and the already proved actual axis-null theorem closes the AE step. -/
theorem actualCoreH0_cover_all_localOrders
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk)
    (p k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (v : OriginalTensorSobolevModule S p 0)
    (he : v.val 0 = (actualBracketCoreElement S p k b).val 0)
    (ell : ℕ) (index : Fin p → Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (canonicalCoverScalarCoefficient S hS s p 0 v 0 index out) (ell : ℝ) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let L := originalCoreCoverLift S s p k b
  let f := nativeModelScalarTensorCoefficient coefficientBasis L index out
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  have hL : ContDiffOn ℝ ∞ L U := (originalCoreCoverLift_spec S s p k b).1
  have hf : ContDiffOn ℝ ∞ f U :=
    nativeModelScalarTensorCoefficient_contDiffOn coefficientBasis U L hL index out
  have hp := actualPhysicalH0_of_zeroJet_eq S p k v
    (actualBracketCoreElement S p k b) b.val.val he (originalCore_physical_self S p k b)
  apply localFourierSobolev_of_compact_ae U f _ (ell : ℝ)
    (nativeLocalFourierSobolev_of_contDiffOn U hU f hf ell)
  intro P hP hPU
  have hc := actualCanonicalH0_cover_eq_physical_ae S hS q0 s P hP hPU p v b.val.val hp
  filter_upwards [hc,ae_restrict_mem hP.measurableSet,
    ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hzP hzn
  have hzoff := actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
    (S.atlas.charts s).chart z (hPU hzP) hzn
  have hlift : L z = nativeNormalTensorPullback S s b.val.val z := by
    apply ContinuousMultilinearMap.ext
    intro slots
    rw [nativeNormalTensorPullback_offAxis S s b.val.val ⟨z,hzoff⟩]
    exact (originalCoreCoverLift_spec S s p k b).2 ⟨z,hzoff⟩ slots
  have hsame : L z = canonicalCoverTensor S hS s p 0 v 0 z := hlift.trans hz.symm
  exact congrArg (nativeModelScalarTensorProjection coefficientBasis index out) hsame

private theorem actualGenuineTarget_coreZeroJets
    (y : actualGraphTarget S) (hy : y ∈ actualGenuineHighTargetCore S) :
    ∃ (b0 : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 (S.order-1))
      (b2 : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 (S.order-1)),
      (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y)).val 0 =
        (actualBracketCoreElement S 0 (S.order-1) b0).val 0 ∧
      (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)).val 0 =
        (actualBracketCoreElement S 2 (S.order-1) b2).val 0 := by
  change y.val ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint S.order at hy
  obtain ⟨b0,b2,F,hvalue,hF⟩ := hy
  refine ⟨b0,b2,?_,?_⟩
  · rw [(actualLowerTargetH0Map_zeroJets S (actualHighToBaseTarget S y)).1]
    change y.val.ofLp.1 0 = _
    rw [hvalue]
    rfl
  · rw [(actualLowerTargetH0Map_zeroJets S (actualHighToBaseTarget S y)).2]
    change y.val.ofLp.2 0 = _
    rw [hvalue]
    rfl

/-- Genuine smooth forcing has all finite local orders in its SAME ordinary
H0 rows, retaining the scalar minus sign and self-dual factor 2. -/
theorem actualGenuineTarget_ordinary_source_all_localOrders
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (y : actualGraphTarget S) (hy : y ∈ actualGenuineHighTargetCore S) (ell : ℕ)
    (r : Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualH0OrdinarySourceRows S hS q z0
        (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y))
        (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)) r out) (ell : ℝ) := by
  let v0 := actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y)
  let v2 := actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  let P := nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0
  have hU : IsOpen U := nativeWeakChartDomain_isOpen AdjointModel (V := Fiber S.bundle) q
  obtain ⟨b0,b2,hzero0,hzero2⟩ := actualGenuineTarget_coreZeroJets S y hy
  have h0 := actualCoreH0_chart_all_localOrders S hS q 0 (S.order-1)
    b0 v0 hzero0 ell Fin.elim0 out
  have h2 (i j : Fin 4) := actualCoreH0_chart_all_localOrders S hS q 2 (S.order-1)
    b2 v2 hzero2 ell ![i,j] out
  refine Fin.cases ?_ (fun k => ?_) r
  · exact nativeLocalFourierSobolev_neg h0
  · change nativeLocalFourierSobolev U (fun z => 2 * ∑ i : Fin 4, ∑ j : Fin 4,
      (P i (ASDGeometry.pairFirst (Fin.castLE (by decide : 3 ≤ 6) k)) *
        P j (ASDGeometry.pairSecond (Fin.castLE (by decide : 3 ≤ 6) k))) *
      actualCanonicalChartScalar S hS q 2 0 0 ![i,j] out v2 z) (ell : ℝ)
    apply nativeLocalFourierSobolev_mul_contDiffOn hU ?_ contDiffOn_const
    apply nativeLocalFourierSobolev_finsetSum
    intro i
    apply nativeLocalFourierSobolev_finsetSum
    intro j
    exact nativeLocalFourierSobolev_mul_contDiffOn hU (h2 i j) contDiffOn_const

/-- Fixed normal vectors introduce only the original constant matrix
coefficients. No smoothness or high regularity of the tensor is used. -/
private theorem normalTwoCoefficient_fixedFrame
    (s : Completion.Surface disk) (z0 : Model 4)
    (B : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (i j : Fin 4) (out : Fin coefficientDimension) :
    coefficientBasis.repr (B z ![normalFrozenCoverFrame S s z0 i,
      normalFrozenCoverFrame S s z0 j]) out =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (nativeNormalFrozenFrameMatrix S s z0 a i * nativeNormalFrozenFrameMatrix S s z0 b j) *
          nativeModelScalarTensorCoefficient coefficientBasis B ![a,b] out z := by
  have he := twoTensor_fixed_coordinates (B z) (EuclideanSpace.basisFun (Fin 4) ℝ)
    (nativeNormalFrozenFrameMatrix S s z0) i j
  change B z ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j] = _ at he
  rw [he]
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have harg : (fun t : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (![a,b] t)) =
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] := by
    funext t
    fin_cases t <;> rfl
  simp only [nativeModelScalarTensorCoefficient,actualModelTensorCoefficient,harg]

/-- Genuine smooth forcing has all finite local orders on the SAME full
normal cover, including axis-crossing compacts and the original SD rows. -/
theorem actualGenuineTarget_normal_source_all_localOrders
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (y : actualGraphTarget S) (hy : y ∈ actualGenuineHighTargetCore S) (ell : ℕ)
    (r : Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (actualH0NormalSourceRows S hS s z0
        (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y))
        (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)) r out) (ell : ℝ) := by
  let v0 := actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y)
  let v2 := actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let P := nativeNormalFrozenFrameMatrix S s z0
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  obtain ⟨b0,b2,hzero0,hzero2⟩ := actualGenuineTarget_coreZeroJets S y hy
  have h0 := actualCoreH0_cover_all_localOrders S hS q0 s 0 (S.order-1)
    b0 v0 hzero0 ell Fin.elim0 out
  have h2 (i j : Fin 4) := actualCoreH0_cover_all_localOrders S hS q0 s 2 (S.order-1)
    b2 v2 hzero2 ell ![i,j] out
  refine Fin.cases ?_ (fun k => ?_) r
  · have hrows : actualH0NormalSourceRows S hS s z0 v0 v2 0 out =
        -canonicalCoverScalarCoefficient S hS s 0 0 v0 0 Fin.elim0 out := by
      funext z
      simp only [actualH0NormalSourceRows,actualNormalTensorSourceRows,Fin.cases_zero,
        canonicalCoverScalarCoefficient,nativeModelScalarTensorCoefficient,actualModelTensorCoefficient,
        map_neg,Finsupp.neg_apply,Pi.neg_apply]
      exact congrArg (fun args : Fin 0 → Model 4 =>
        -(coefficientBasis.repr (canonicalCoverTensor S hS s 0 0 v0 0 z args)) out)
        (Subsingleton.elim _ _)
    change nativeLocalFourierSobolev U (actualH0NormalSourceRows S hS s z0 v0 v2 0 out) (ell : ℝ)
    rw [hrows]
    exact nativeLocalFourierSobolev_neg h0
  · have hrows : actualH0NormalSourceRows S hS s z0 v0 v2 k.succ out =
        fun z => 2 * ∑ i : Fin 4, ∑ j : Fin 4,
          (P i (ASDGeometry.pairFirst (fourRowLowIndex k)) *
            P j (ASDGeometry.pairSecond (fourRowLowIndex k))) *
          canonicalCoverScalarCoefficient S hS s 2 0 v2 0 ![i,j] out z := by
      funext z
      simp only [actualH0NormalSourceRows,actualNormalTensorSourceRows,Fin.cases_succ,
        map_smul,Finsupp.smul_apply,smul_eq_mul]
      exact congrArg (fun t : ℝ => 2*t)
        (normalTwoCoefficient_fixedFrame S s z0 (canonicalCoverTensor S hS s 2 0 v2 0) z
          (ASDGeometry.pairFirst (fourRowLowIndex k))
          (ASDGeometry.pairSecond (fourRowLowIndex k)) out)
    change nativeLocalFourierSobolev U (actualH0NormalSourceRows S hS s z0 v0 v2 k.succ out) (ell : ℝ)
    rw [hrows]
    apply nativeLocalFourierSobolev_mul_contDiffOn hU ?_ contDiffOn_const
    apply nativeLocalFourierSobolev_finsetSum
    intro i
    apply nativeLocalFourierSobolev_finsetSum
    intro j
    exact nativeLocalFourierSobolev_mul_contDiffOn hU (h2 i j) contDiffOn_const

#print axioms actualCoreH0_chart_all_localOrders
#print axioms actualCoreH0_cover_all_localOrders
#print axioms actualGenuineTarget_ordinary_source_all_localOrders
#print axioms actualGenuineTarget_normal_source_all_localOrders
end KnotHolonomy.ContractRevision20261030.ActualGenuineCoreLocalForcing
end
