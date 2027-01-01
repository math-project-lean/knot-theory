import KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverPartials
import KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
import KnotHolonomy.ContractRevision20261020.NativeWeakPartialFromSmoothLimits

/-! The SAME E21 canonical normal-cover family satisfies genuine compact
Euclidean weak tests on the FULL source. Its derivative is the actual
B/Gamma formula of the SAME adjacent tensors. One genuine E21 core
sequence is obtained from the literal completion closure, and its scalar
values and literal derivatives converge on every compact subset.

The selected old supplier is a carrier-free compact weak-limit theorem.
No old canonical inverse, old vector MemLp, independent derivative witness,
global reverse density, or conclusion as a new input is used.
SOURCE CANDIDATE; no native validation or axis continuity is claimed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverPartials
open KnotHolonomy.ContractRevision20261021.OriginalCoreCoverJets
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartials

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance canonicalCoverWeakMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance canonicalCoverWeakBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def canonicalCoverScalarCoefficient (s : Completion.Surface d) (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin (k+1))
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    Model 4 → ℝ :=
  nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (canonicalCoverTensor S hS s degree k u j) index out

def canonicalCoverScalarPartial (s : Completion.Surface d) (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (z : Model 4) : ℝ :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.repr (canonicalCoverTensorPartial S hS s degree k u j i index z) out

include hS in
theorem originalSobolev_canonicalCoverScalar_locallyL2
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin (k+1))
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    LocallyL2 (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (canonicalCoverScalarCoefficient S hS s degree k u j index out) := by
  intro P hP hsub
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  exact nativeModelScalarTensorCoefficient_memLp KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (volume.restrict P)
    (canonicalCoverTensor S hS s degree k u j)
    (canonicalCoverTensor_memLp S hS q₀ s P hP hsub degree k u j) index out

include hS in
theorem originalSobolev_canonicalCoverScalarPartial_locallyL2
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    LocallyL2 (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (canonicalCoverScalarPartial S hS s degree k u j i index out) := by
  intro P hP hsub
  have h := canonicalCoverTensorPartial_memLp S hS q₀ s degree k u j i index P hP hsub
  exact h.continuousLinearMap_comp (KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.coord out).toContinuousLinearMap

include hS in
/-- The full-cover scalar weak equation has no new assumption about
weak lifts, approximation, or behavior on the axis. -/
theorem originalSobolev_canonicalCoverScalar_test_identity
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test) (hcompact : HasCompactSupport test)
    (hsub : tsupport test ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    (∫ z, canonicalCoverScalarPartial S hS s degree k u j i index out z*test z) =
      -(∫ z, canonicalCoverScalarCoefficient S hS s degree k u j.castSucc index out z*
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  obtain ⟨sequence,hconv⟩ := originalSobolev_core_sequence S degree k u
  let FN := fun N => originalCoreCoverTensorJet S hS s degree k (sequence N) j.val
  let fN := fun N => nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (FN N) index out
  have hFN (N : ℕ) : ContDiffOn ℝ ∞ (FN N) U :=
    (originalCoreCoverTensorJet_spec S hS s degree k (sequence N) j.val).1
  have hfN (N : ℕ) : ContDiffOn ℝ ∞ (fN N) U :=
    nativeModelScalarTensorCoefficient_contDiffOn KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis U (FN N) (hFN N) index out
  have hconvF (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U) :
      Tendsto (fun N => eLpNorm (fN N-
        canonicalCoverScalarCoefficient S hS s degree k u j.castSucc index out) 2
        (volume.restrict P)) atTop (𝓝 0) := by
    have hc := originalCoreCoverTensorJet_canonical_L2_tendsto S hS q₀ s
      degree k sequence u hconv P hP hPU j.castSucc
    have hmem := canonicalCoverTensor_memLp S hS q₀ s P hP hPU degree k u j.castSucc
    exact nativeModelScalarTensorCoefficient_tendsto_L2 KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (volume.restrict P) FN (canonicalCoverTensor S hS s degree k u j.castSucc)
      (fun N => (originalCoreCoverTensorJet_memLp S hS q₀ s P hP hPU
        degree k (sequence N) j.castSucc).aestronglyMeasurable)
      hmem.aestronglyMeasurable hc index out
  have hconvD (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U) :
      Tendsto (fun N => eLpNorm
        ((fun z => fderiv ℝ (fN N) z (EuclideanSpace.basisFun (Fin 4) ℝ i))-
          canonicalCoverScalarPartial S hS s degree k u j i index out) 2
        (volume.restrict P)) atTop (𝓝 0) := by
    have hc := originalCoreCoverTensorJetPartial_canonical_L2_tendsto S hS q₀ s
      degree k sequence u hconv P hP hPU j i index
    let L : AdjointModel →L[ℝ] ℝ := (KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.coord out).toContinuousLinearMap
    have hpartialMem := canonicalCoverTensorPartial_memLp S hS q₀ s degree k u j i index P hP hPU
    have hprojection := nativeContinuousLinearMap_Lp_tendsto (volume.restrict P) 2 L atTop
      (fun N => originalCoreCoverTensorJetPartial S hS s degree k (sequence N) j.val i index)
      (canonicalCoverTensorPartial S hS s degree k u j i index)
      (fun N => (originalCoreCoverTensorJetPartial_memLp S hS q₀ s P hP hPU
        degree k (sequence N) j.val (by omega) i index).aestronglyMeasurable)
      hpartialMem.aestronglyMeasurable hc
    apply hprojection.congr
    intro N
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
    have hdiff : DifferentiableAt ℝ (FN N) z :=
      (((hFN N) z (hPU hz)).contDiffAt (hU.mem_nhds (hPU hz))).differentiableAt (by simp)
    have heq := nativeModelScalarTensorCoefficient_fderiv KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (FN N) z hdiff i index out
    exact congrArg (fun a : ℝ => a-
      canonicalCoverScalarPartial S hS s degree k u j i index out z) heq.symm
  exact nativeLocalWeak_partial_of_smooth_limits U hU fN
    (canonicalCoverScalarCoefficient S hS s degree k u j.castSucc index out)
    (canonicalCoverScalarPartial S hS s degree k u j i index out)
    (EuclideanSpace.basisFun (Fin 4) ℝ i) hfN hconvF hconvD test htest hcompact hsub

#print axioms originalSobolev_canonicalCoverScalar_locallyL2
#print axioms originalSobolev_canonicalCoverScalarPartial_locallyL2
#print axioms originalSobolev_canonicalCoverScalar_test_identity
end KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
