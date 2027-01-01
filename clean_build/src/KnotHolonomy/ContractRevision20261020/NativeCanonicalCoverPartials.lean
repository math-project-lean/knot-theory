import KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalCoverLimits
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreCoverPartialLp

/-! The actual partial-coefficient formula of the SAME canonical cover
jets. Its coefficients are the original B and full-cover Levi-Civita
symbols, and it is the genuine L2 limit of the literal smooth core
derivatives. All compact sets may meet the null axis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeOriginalCanonicalCoverLimits
open NativeOriginalCoreCoverJets NativeOriginalCoreCoverLp NativeOriginalCoreCoverPartialLp
open NativeModelCovariantPartials NativeModelCovariantPartialLp
open NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeCanonicalCoverPartialMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeCanonicalCoverPartialBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- One actual candidate for each ordinary partial, determined by the
SAME adjacent jets rather than selected as an independent derivative. -/
def nativeCanonicalCoverJetPartial (s : Completion.Surface d) (degree k : ℕ)
    (u : ASDDomains.JetSpace S.measure degree k) (j : Fin k)
    (i : Fin 4) (index : Fin (tensorRank degree j.val) → Fin 4) : Model 4 → AdjointModel :=
  actualModelPartialCoefficient (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s)
    (nativeCanonicalCoverJet S s degree k u j.castSucc)
    (nativeCanonicalCoverJet S s degree k u j.succ) i index

include hS in
theorem originalCoreCoverTensorJetPartial_tendsto_canonical
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (degree k : ℕ)
    (sequence : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (u : ASDDomains.JetSpace S.measure degree k)
    (hconv : Tendsto (fun N => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k (sequence N)) atTop (𝓝 u))
    (j : Fin k) (i : Fin 4) (index : Fin (tensorRank degree j.val) → Fin 4) :
    Tendsto (fun N => eLpNorm
      (originalCoreCoverTensorJetPartial S hS s degree k (sequence N) j.val i index -
        nativeCanonicalCoverJetPartial S hS s degree k u j i index) 2 (volume.restrict P)) atTop (𝓝 0) := by
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val+1) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  have hzero := originalCoreCoverTensorJet_tendsto_canonical S hS q₀ s P hP hsub
    degree k sequence u hconv j.castSucc
  have hnext := originalCoreCoverTensorJet_tendsto_canonical S hS q₀ s P hP hsub
    degree k sequence u hconv j.succ
  have hB := (referenceCoverCoefficients_condition S hS s).1.continuousOn
  have hpartial := actualModelPartialCoefficient_tendsto_L2
    (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
    _ hB P hP hsub
    (fun N => originalCoreCoverTensorJet S hS s degree k (sequence N) j.val)
    (fun N => originalCoreCoverTensorJet S hS s degree k (sequence N) (j.val+1))
    (nativeCanonicalCoverJet S s degree k u j.castSucc)
    (nativeCanonicalCoverJet S s degree k u j.succ)
    (fun N => (originalCoreCoverTensorJet_memLp S hS q₀ s P hP hsub degree k (sequence N) j.castSucc).aestronglyMeasurable)
    (fun N => (originalCoreCoverTensorJet_memLp S hS q₀ s P hP hsub degree k (sequence N) j.succ).aestronglyMeasurable)
    hzero.1.aestronglyMeasurable hnext.1.aestronglyMeasurable hzero.2 hnext.2 i index
  apply hpartial.congr
  intro N
  apply eLpNorm_congr_ae
  exact (originalCoreCoverTensorJetPartial_ae S hS s P hP.measurableSet hsub degree k
    (sequence N) j.val i index).symm.sub Filter.EventuallyEq.rfl

include hS in
theorem originalSobolev_canonicalCoverJetPartial_memLp
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (degree k : ℕ)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (j : Fin k) (i : Fin 4) (index : Fin (tensorRank degree j.val) → Fin 4)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    MemLp (nativeCanonicalCoverJetPartial S hS s degree k u.val j i index) 2 (volume.restrict P) := by
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val+1) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  have hf := originalSobolev_canonicalCoverJet_memLp S hS q₀ s degree k u j.castSucc P hP hsub
  have hdf := originalSobolev_canonicalCoverJet_memLp S hS q₀ s degree k u j.succ P hP hsub
  obtain ⟨C,hC,hbound⟩ := actualModelPartialCoefficient_compact_L2_bound
    (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
    _ (referenceCoverCoefficients_condition S hS s).1.continuousOn P hP hsub (tensorRank degree j.val)
  have h := hbound _ _ hf.aestronglyMeasurable hdf.aestronglyMeasurable i index
  exact h.trans_lt (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr
    ⟨hdf.eLpNorm_lt_top,hf.eLpNorm_lt_top⟩))

end KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverPartials
