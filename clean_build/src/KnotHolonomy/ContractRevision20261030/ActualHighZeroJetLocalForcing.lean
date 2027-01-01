import KnotHolonomy.ContractRevision20261030.ActualAuxiliaryTargetH0Linear
import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0CoverPhysical

/-!
SOURCE_ONLY: no elaboration or kernel check has been performed.

Only the zero jet of an ORIGINAL high Sobolev tensor is transported to
its SAME H0 canonical readout. The physical tensor, original measure,
ordinary chart and full normal cover are retained through AE identities.
Existing forward canonical Fourier regularity then supplies every
ell <= k. No smooth representative, reverse density, or higher regularity
of a pair value is assumed. For the actual target the equal zero classes
are proved from J, so this does not add a new final input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualHighZeroJetLocalForcing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualAuxiliaryTargetH0Linear
open ActualCanonicalH0PhysicalReadout ActualCanonicalH0CoverPhysical

/-- Only compact AE identities enter the cutoff distribution. Values on
an exceptional null set, including the normal axis, are immaterial. -/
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

/-- The existing high canonical zero jet realizes its original class. -/
theorem actualCanonicalZero_physical (p k : ℕ)
    (v : OriginalTensorSobolevModule S p k) :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (fun _ => 1) v
      (actualCanonicalTensor S hS p k 0 v) := by
  apply Filter.Eventually.of_forall
  intro q
  simpa only [zeroJet,one_smul] using
    congrFun (actualCanonicalTensor_weighted S hS p k 0 v) q

/-- The SAME high tensor gives the H0 full-cover readout, almost
everywhere on every genuine compact normal subset. -/
theorem actualCanonicalH0_cover_eq_highZero_ae
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p k : ℕ) (v0 : OriginalTensorSobolevModule S p 0)
    (v : OriginalTensorSobolevModule S p k) (he : v0.val 0 = v.val 0) :
    canonicalCoverTensor S hS s p 0 v0 0 =ᵐ[volume.restrict P]
      canonicalCoverTensor S hS s p k v 0 := by
  change canonicalCoverTensor S hS s p 0 v0 0 =ᵐ[volume.restrict P]
    nativeNormalTensorPullback S s (actualCanonicalTensor S hS p k 0 v)
  exact actualCanonicalH0_cover_eq_physical_ae S hS q0 s P hP hPU p v0 _
    (actualPhysicalH0_of_zeroJet_eq S p k v0 v _ he
      (actualCanonicalZero_physical S hS p k v))

/-- Existing arbitrary-order ordinary regularity is transferred to the
same H0 canonical coefficient, using only equality of its zero L2 class. -/
theorem actualCanonicalH0_chart_localFourier_of_zeroJet
    (q : ASDGeometry.Complement S.completion) (p k : ℕ)
    (v0 : OriginalTensorSobolevModule S p 0) (v : OriginalTensorSobolevModule S p k)
    (he : v0.val 0 = v.val 0) (ell : ℕ) (hell : ell ≤ k)
    (index : Fin p → Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualCanonicalChartScalar S hS q p 0 0 index out v0) (ell : ℝ) := by
  apply localFourierSobolev_of_compact_ae _
    (actualCanonicalChartScalar S hS q p k 0 index out v) _ _
    (actualCanonicalChartScalar_localFourierSobolev S hS q p k 0 index out v ell
      (by simpa using hell))
  intro P hP hPU
  have hp := actualPhysicalH0_of_zeroJet_eq S p k v0 v _ he
    (actualCanonicalZero_physical S hS p k v)
  have hchart := actualCanonicalH0_chart_eq_physical_ae S hS p v0
    (actualCanonicalTensor S hS p k 0 v) hp q index out
  filter_upwards [ae_restrict_of_ae hchart,ae_restrict_mem hP.measurableSet] with z hz hzP
  exact (hz (hPU hzP)).symm

/-- The full normal cover, with its original volume and axis-crossing
compact tests, retains the SAME zero coefficient and high Fourier order. -/
theorem actualCanonicalH0_cover_localFourier_of_zeroJet
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (p k : ℕ)
    (v0 : OriginalTensorSobolevModule S p 0) (v : OriginalTensorSobolevModule S p k)
    (he : v0.val 0 = v.val 0) (ell : ℕ) (hell : ell ≤ k)
    (index : Fin p → Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (canonicalCoverScalarCoefficient S hS s p 0 v0 0 index out) (ell : ℝ) := by
  apply localFourierSobolev_of_compact_ae _
    (canonicalCoverScalarCoefficient S hS s p k v 0 index out) _ _
    (originalSobolev_canonicalCoverScalar_localFourierSobolev S hS q0 s p k v ell
      0 (by simpa using hell) index out)
  intro P hP hPU
  filter_upwards [actualCanonicalH0_cover_eq_highZero_ae S hS q0 s P hP hPU p k v0 v he]
    with z hz
  exact congrArg (nativeModelScalarTensorProjection coefficientBasis index out) hz.symm

/-- The actual map J forgets only higher target jets. Both H0 classes
are the original scalar and genuine self-dual target zero classes. -/
theorem actualHighToBaseTarget_H0_zeroJets (y : actualGraphTarget S) :
    (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y)).val 0 =
        (actualTargetScalarPart S y).val 0 ∧
      (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)).val 0 =
        (actualTargetTwoPart S y).val 0 := by
  constructor
  · rw [(actualLowerTargetH0Map_zeroJets S (actualHighToBaseTarget S y)).1]
    rfl
  · rw [(actualLowerTargetH0Map_zeroJets S (actualHighToBaseTarget S y)).2]
    rfl

#print axioms actualCanonicalZero_physical
#print axioms actualCanonicalH0_cover_eq_highZero_ae
#print axioms actualCanonicalH0_chart_localFourier_of_zeroJet
#print axioms actualCanonicalH0_cover_localFourier_of_zeroJet
#print axioms actualHighToBaseTarget_H0_zeroJets
end KnotHolonomy.ContractRevision20261030.ActualHighZeroJetLocalForcing
end
