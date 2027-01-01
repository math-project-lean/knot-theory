import KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverPartials
import KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
import KnotHolonomy.ContractRevision20261020.NativeWeakPartialFromSmoothLimits

/-! The SAME original canonical normal-cover jet family satisfies genuine
Euclidean compact weak tests on the FULL covering domain. The scalar weak
partials are determined by the same adjacent tensors and original B/Gamma;
all identities follow from the literal original core approximants. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverWeakPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeOriginalCanonicalCoverLimits
open NativeCanonicalCoverPartials NativeOriginalCoreCoverJets NativeOriginalCoreCoverLp
open NativeOriginalCoreCoverPartialLp NativeModelScalarCoordinates NativeModelCovariantPartials

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeCanonicalCoverWeakMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeCanonicalCoverWeakBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def nativeCanonicalCoverScalarCoefficient (s : Completion.Surface d) (degree k : ℕ)
    (u : ASDDomains.JetSpace S.measure degree k) (j : Fin (k+1))
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    Model 4 → ℝ :=
  nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis
    (nativeCanonicalCoverJet S s degree k u j) index out

def nativeCanonicalCoverScalarPartial (s : Completion.Surface d) (degree k : ℕ)
    (u : ASDDomains.JetSpace S.measure degree k) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (z : Model 4) : ℝ :=
  ASDDomains.coefficientBasis.repr (nativeCanonicalCoverJetPartial S hS s degree k u j i index z) out

include hS in
theorem originalSobolev_canonicalCoverScalar_locallyL2
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin (k+1))
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    LocallyL2 (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (nativeCanonicalCoverScalarCoefficient S s degree k u.val j index out) := by
  intro P hP hsub
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  exact nativeModelScalarTensorCoefficient_memLp ASDDomains.coefficientBasis (volume.restrict P)
    (nativeCanonicalCoverJet S s degree k u.val j)
    (originalSobolev_canonicalCoverJet_memLp S hS q₀ s degree k u j P hP hsub) index out

include hS in
theorem originalSobolev_canonicalCoverScalarPartial_locallyL2
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    LocallyL2 (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (nativeCanonicalCoverScalarPartial S hS s degree k u.val j i index out) := by
  intro P hP hsub
  have h := originalSobolev_canonicalCoverJetPartial_memLp S hS q₀ s degree k u j i index P hP hsub
  exact h.continuousLinearMap_comp (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap

include hS in
/-- The full-cover scalar weak equation has no new assumption about
weak lifts, approximation, or behavior on the axis. -/
theorem originalSobolev_canonicalCoverScalar_test_identity
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test) (hcompact : HasCompactSupport test)
    (hsub : tsupport test ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    (∫ z, nativeCanonicalCoverScalarPartial S hS s degree k u.val j i index out z*test z) =
      -(∫ z, nativeCanonicalCoverScalarCoefficient S s degree k u.val j.castSucc index out z*
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  obtain ⟨sequence,hconv⟩ := originalSobolev_core_approximation S degree k u
  let FN := fun N => originalCoreCoverTensorJet S hS s degree k (sequence N) j.val
  let fN := fun N => nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis (FN N) index out
  have hFN (N : ℕ) : ContDiffOn ℝ ∞ (FN N) U :=
    (originalCoreCoverTensorJet_spec S hS s degree k (sequence N) j.val).1
  have hfN (N : ℕ) : ContDiffOn ℝ ∞ (fN N) U :=
    nativeModelScalarTensorCoefficient_contDiffOn ASDDomains.coefficientBasis U (FN N) (hFN N) index out
  have hconvF (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U) :
      Tendsto (fun N => eLpNorm (fN N-
        nativeCanonicalCoverScalarCoefficient S s degree k u.val j.castSucc index out) 2
        (volume.restrict P)) atTop (𝓝 0) := by
    have hc := originalCoreCoverTensorJet_tendsto_canonical S hS q₀ s P hP hPU
      degree k sequence u.val hconv j.castSucc
    exact nativeModelScalarTensorCoefficient_tendsto_L2 ASDDomains.coefficientBasis
      (volume.restrict P) FN (nativeCanonicalCoverJet S s degree k u.val j.castSucc)
      (fun N => (originalCoreCoverTensorJet_memLp S hS q₀ s P hP hPU
        degree k (sequence N) j.castSucc).aestronglyMeasurable)
      hc.1.aestronglyMeasurable hc.2 index out
  have hconvD (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U) :
      Tendsto (fun N => eLpNorm
        ((fun z => fderiv ℝ (fN N) z (EuclideanSpace.basisFun (Fin 4) ℝ i))-
          nativeCanonicalCoverScalarPartial S hS s degree k u.val j i index out) 2
        (volume.restrict P)) atTop (𝓝 0) := by
    have hc := originalCoreCoverTensorJetPartial_tendsto_canonical S hS q₀ s P hP hPU
      degree k sequence u.val hconv j i index
    let L : AdjointModel →L[ℝ] ℝ := (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap
    have hpartialMem := originalSobolev_canonicalCoverJetPartial_memLp S hS q₀ s degree k u j i index P hP hPU
    have hprojection := nativeContinuousLinearMap_Lp_tendsto (volume.restrict P) 2 L atTop
      (fun N => originalCoreCoverTensorJetPartial S hS s degree k (sequence N) j.val i index)
      (nativeCanonicalCoverJetPartial S hS s degree k u.val j i index)
      (fun N => (originalCoreCoverTensorJetPartial_memLp S hS q₀ s P hP hPU
        degree k (sequence N) j.val (by omega) i index).aestronglyMeasurable)
      hpartialMem.aestronglyMeasurable hc
    apply hprojection.congr
    intro N
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
    have hdiff : DifferentiableAt ℝ (FN N) z :=
      (((hFN N) z (hPU hz)).contDiffAt (hU.mem_nhds (hPU hz))).differentiableAt (by simp)
    have heq := nativeModelScalarTensorCoefficient_fderiv ASDDomains.coefficientBasis
      (FN N) z hdiff i index out
    exact congrArg (fun a : ℝ => a-
      nativeCanonicalCoverScalarPartial S hS s degree k u.val j i index out z) heq.symm
  exact nativeLocalWeak_partial_of_smooth_limits U hU fN
    (nativeCanonicalCoverScalarCoefficient S s degree k u.val j.castSucc index out)
    (nativeCanonicalCoverScalarPartial S hS s degree k u.val j i index out)
    (EuclideanSpace.basisFun (Fin 4) ℝ i) hfN hconvF hconvD test htest hcompact hsub

end KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverWeakPartials
