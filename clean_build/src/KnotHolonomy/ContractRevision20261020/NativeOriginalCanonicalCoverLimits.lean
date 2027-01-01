import KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
import KnotHolonomy.ContractRevision20261020.NativeLpSameLimitCompletion
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreCoverLp
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreJetConvergence
import Mathlib.Topology.Sequences

/-! Completion of the SAME original core jet family on the actual full
normal cover. The limit is fixed in advance by the original u.val tensor
reconstruction; only a genuine a.e. subsequence is used to identify it.
Full L2 convergence then follows from the actual original core Cauchy
estimate. No new lift or derivative witness is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalCoverLimits
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeOriginalCoreCoverJets
open NativeOriginalCoreCoverLp NativeOriginalCoreJetConvergence

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeOriginalCanonicalCoverMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeOriginalCanonicalCoverBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- Every member of the SAME canonical family is the actual full-cover
L2 limit of the corresponding original core jets, including the axis. -/
theorem originalCoreCoverTensorJet_tendsto_canonical
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (degree k : ℕ)
    (sequence : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (u : ASDDomains.JetSpace S.measure degree k)
    (hconv : Tendsto (fun N => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k (sequence N)) atTop (𝓝 u)) (j : Fin (k+1)) :
    letI : NormedAddCommGroup
        (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    MemLp (nativeCanonicalCoverJet S s degree k u j) 2 (volume.restrict P) ∧
      Tendsto (fun N => eLpNorm
        (originalCoreCoverTensorJet S hS s degree k (sequence N) j.val -
          nativeCanonicalCoverJet S s degree k u j) 2 (volume.restrict P)) atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let T : ℕ → CovariantTensor S.bundle (tensorRank degree j.val) := fun N =>
    (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1
      (sequence N).val.val (sequence N).val.property.1 j.val).val
  let T₀ : CovariantTensor S.bundle (tensorRank degree j.val) :=
    nativeJetClassTensorFamily AdjointModel (V := Fiber S.bundle) S.metricData.metric
      ASDDomains.coefficientBasis S.measure degree k u j
  let f := fun N => originalCoreCoverTensorJet S hS s degree k (sequence N) j.val
  let f₀ := nativeCanonicalCoverJet S s degree k u j
  have hweighted : Tendsto (fun N => eLpNorm
      (weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) (T N) -
        weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T₀)
      2 S.measure) atTop (𝓝 0) :=
    originalCore_nativeTensor_tendsto S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k sequence u hconv j
  obtain ⟨ns,hns,hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hweighted).exists_seq_tendsto_ae
  have hpull := nativeNormalCover_ae_compact S hS q₀ s P hP hsub
    (fun q => Tendsto (fun N => weightedTensor AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) (T (ns N)) q) atTop
      (𝓝 (weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) T₀ q))) hpoint
  have hf (N : ℕ) : MemLp (f N) 2 (volume.restrict P) :=
    originalCoreCoverTensorJet_memLp S hS q₀ s P hP hsub degree k (sequence N) j
  have hseq (N : ℕ) (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin (tensorRank degree j.val) → Model 4) :
      f N z.val v = (S.atlas.charts s).fiberIsometry z
        (T N (coverPoint nu (S.atlas.charts s).chart z)
          (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) :=
    (originalCoreCoverTensorJet_spec S hS s degree k (sequence N) j.val).2 z v
  have hzero (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin (tensorRank degree j.val) → Model 4) :
      f₀ z.val v = (S.atlas.charts s).fiberIsometry z
        (T₀ (coverPoint nu (S.atlas.charts s).chart z)
          (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) :=
    nativeCanonicalCoverJet_offAxis S s degree k u j z v
  have hpointCover : ∀ᵐ z ∂volume.restrict P,
      Tendsto (fun N => f (ns N) z) atTop (𝓝 (f₀ z)) := by
    filter_upwards [hpull,ae_restrict_mem hP.measurableSet] with z hz hzP
    obtain ⟨hzA,hzlim⟩ := hz
    exact nativeNormalCoverTensor_tendsto_of_weighted S hS s P hP (tensorRank degree j.val)
      (fun N => T (ns N)) T₀ (fun N => f (ns N)) f₀ (fun N => hseq (ns N)) hzero
      ⟨z,hzA⟩ hzP hzlim
  have hcauchy : Tendsto (fun N : ℕ × ℕ => eLpNorm (f N.1-f N.2) 2 (volume.restrict P))
      atTop (𝓝 0) :=
    originalCoreCoverTensorJet_cauchy_L2 S hS q₀ s P hP hsub degree k sequence u hconv j
  exact ⟨nativeMemLp_of_pair_cauchy_ae_subsequence (volume.restrict P) 2 (by norm_num)
      f f₀ hf hcauchy ns hns hpointCover,
    nativeLp_tendsto_of_pair_cauchy_ae_subsequence (volume.restrict P) 2 f f₀
      (fun N => (hf N).aestronglyMeasurable) hcauchy ns hns hpointCover⟩

/-- The ORIGINAL closure supplies its own genuine core approximation.
No approximation sequence is added to the original Sobolev domain. -/
theorem originalSobolev_core_approximation (degree k : ℕ)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) :
    ∃ sequence : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k,
      Tendsto (fun N => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k (sequence N)) atTop (𝓝 u.val) := by
  obtain ⟨v,hv,hconv⟩ := mem_closure_iff_seq_limit.mp u.property
  choose sequence hsequence using hv
  refine ⟨sequence,?_⟩
  exact hconv.congr (fun N => (hsequence N).symm)

include hS in
/-- Actual full-cover local L2 membership for every canonical jet of
each ORIGINAL Sobolev element; no extra covering input remains. -/
theorem originalSobolev_canonicalCoverJet_memLp
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (degree k : ℕ)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin (k+1))
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI : NormedAddCommGroup
        (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    MemLp (nativeCanonicalCoverJet S s degree k u.val j) 2 (volume.restrict P) := by
  obtain ⟨sequence,hconv⟩ := originalSobolev_core_approximation S degree k u
  exact (originalCoreCoverTensorJet_tendsto_canonical S hS q₀ s P hP hsub
    degree k sequence u.val hconv j).1

end KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalCoverLimits
