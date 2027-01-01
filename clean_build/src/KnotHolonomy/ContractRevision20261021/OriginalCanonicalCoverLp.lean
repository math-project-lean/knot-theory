import KnotHolonomy.ContractRevision20261021.OriginalCoreCoverJets
import KnotHolonomy.ContractRevision20261021.NormalCoverLpLimits
import KnotHolonomy.ContractRevision20261021.WeakJetNormalCoverLp
import KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
import KnotHolonomy.ContractRevision20261021.CoreGraphSequence

/-!
Every genuine E21 core sequence converging in the defined full-jet carrier
has the SAME canonical actual tensor family as its compact full-normal-cover
L2 limit. Its smooth cover jets all come from ONE initial lift for each
core member. The limit family is the already fixed canonical weak family;
no cover-dependent, order-dependent or subsequence-dependent physical
representatives are chosen.

The core sequence exists because the E21 Sobolev carrier is the literal
closure of the actual core image. This is a forward statement about that
defined completion. It does not assume or prove the reverse density of
all maximal weak tensors. Both NEW physical coefficient arrays and actual
cover functions have their own measurability proofs before every L2 step.
SOURCE CANDIDATE until source and fresh owner audit both pass.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCoreCoverJets
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.NormalCoverLpLimits
open KnotHolonomy.ContractRevision20261021.WeakJetNormalCoverLp
open KnotHolonomy.ContractRevision20261021.RoughNormalCoverMeasurability
open KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The literal full-cover pullback of the same canonical weak family.
The fixed zero extension on the axis does not assert continuity there. -/
def canonicalCoverTensor (s : Completion.Surface d) (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin (k + 1)) :
    Model 4 → ContinuousMultilinearMap ℝ
      (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeNormalTensorPullback S s
    ((originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume degree k u).val j)

include hS in
/-- Compact full-cover membership for the fixed canonical tensors follows
from their actual local weak coefficients and their NEW global L2 jets. -/
theorem canonicalCoverTensor_memLp
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin (k + 1)) :
    letI : NormedAddCommGroup (ContinuousMultilinearMap ℝ
        (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    MemLp (canonicalCoverTensor S hS s degree k u j) 2 (volume.restrict P) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let W := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume degree k u
  exact weakJet_normalTensor_compact_memLp S hS q₀ s P hP hsub degree k W.val W.property j

include hS in
/-- Every smooth core cover jet has its own measurable full-source lift
and finite NEW global coefficient norm. No old-vector norm is used. -/
theorem originalCoreCoverTensorJet_memLp
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (degree k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin (k + 1)) :
    letI : NormedAddCommGroup (ContinuousMultilinearMap ℝ
        (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    MemLp (originalCoreCoverTensorJet S hS s degree k a j.val) 2
      (volume.restrict P) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup (ContinuousMultilinearMap ℝ
      (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let T := nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis
    S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
    a.val.val a.val.property.1 j.val
  have hjet := originalCoreCoverTensorJet_spec S hS s degree k a j.val
  have hT : MemLp (weightedTensor AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) T.val) 2 S.measure := by
    dsimp only [T]
    rw [KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq]
    exact a.val.property.2 j
  exact KnotHolonomy.ContractRevision20261021.MetricNormalCoverLp.actualNormalCoverTensor_compact_memLp
    S hS q₀ s P hP hsub (tensorRank degree j.val) T.val
    (originalCoreCoverTensorJet S hS s degree k a j.val)
    ((hjet.1.continuousOn.mono hsub).aestronglyMeasurable hP.measurableSet)
    hjet.2 hT

include hS in
/-- ONE given core sequence converges to the already fixed physical weak
family in every compact full-cover L2 jet. The compact set and jet order
are arbitrary after that sequence has been fixed. -/
theorem originalCoreCoverTensorJet_canonical_L2_tendsto
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (degree k : ℕ)
    (sequence : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (hconv : Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k (sequence N)) atTop (𝓝 u.val))
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (j : Fin (k + 1)) :
    letI : NormedAddCommGroup (ContinuousMultilinearMap ℝ
        (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    Tendsto (fun N => eLpNorm
      (originalCoreCoverTensorJet S hS s degree k (sequence N) j.val -
        canonicalCoverTensor S hS s degree k u j) 2 (volume.restrict P)) atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup (ContinuousMultilinearMap ℝ
      (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let T := fun N => (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis
    S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
    (sequence N).val.val (sequence N).val.property.1 j.val).val
  let W := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume degree k u
  have hT (N : ℕ) : MemLp (weightedTensor AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) (T N)) 2 S.measure := by
    dsimp only [T]
    rw [KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq]
    exact (sequence N).val.property.2 j
  have hW : MemLp (weightedTensor AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) (W.val j)) 2 S.measure := W.property.2.2 j
  have hlocal : ∀ a index out,
      LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) a)
        (tensorCoefficient AdjointModel ASDDomains.coefficientBasis (W.val j) a index out) :=
    fun a => Fin.cases (W.property.1 a) (fun i => (W.property.2.1 i).2.1 a) j
  have hcoefficient := KnotHolonomy.ContractRevision20261021.CoreGraphSequence.originalCoreJet_coefficient_tendsto
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint
    degree k sequence u.val hconv j
  have hweighted := originalSobolev_canonicalWeakWitness_weighted
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint hS.volume degree k u j
  have hnew : Tendsto (fun N => eLpNorm
      (weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) (T N) - weightedTensor AdjointModel S.metricData.metric
          ASDDomains.coefficientBasis (fun _ => 1) (W.val j)) 2 S.measure) atTop (𝓝 0) := by
    simpa only [T, W,
      KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq,
      hweighted] using hcoefficient
  exact actualNormalCoverTensor_compact_L2_tendsto S hS q₀ s P hP hsub
    (tensorRank degree j.val) T (W.val j)
    (fun N => originalCoreCoverTensorJet S hS s degree k (sequence N) j.val)
    (nativeNormalTensorPullback S s (W.val j))
    (fun N => ((originalCoreCoverTensorJet_spec S hS s degree k (sequence N) j.val).1.continuousOn.mono
      hsub).aestronglyMeasurable hP.measurableSet)
    (roughNormalTensor_aestronglyMeasurable S hS s (W.val j) hlocal).restrict
    (fun N => (originalCoreCoverTensorJet_spec S hS s degree k (sequence N) j.val).2)
    (nativeNormalTensorPullback_offAxis S s (W.val j))
    (fun N => (hT N).aestronglyMeasurable) hW.aestronglyMeasurable hnew

/-- An actual core sequence exists for each element of the defined
completion, before choosing any chart, compact set or derivative order.
This follows from its literal closure definition, not reverse density. -/
theorem originalSobolev_core_sequence (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) :
    ∃ sequence : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k,
      Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k (sequence N)) atTop (𝓝 u.val) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨f, hf, hconv⟩ := mem_closure_iff_seq_limit.mp u.property
  have hcore : ∀ N, ∃ a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k,
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k a = f N := hf
  choose sequence hsequence using hcore
  exact ⟨sequence, hconv.congr (fun N => (hsequence N).symm)⟩

#print axioms canonicalCoverTensor_memLp
#print axioms originalCoreCoverTensorJet_memLp
#print axioms originalCoreCoverTensorJet_canonical_L2_tendsto
#print axioms originalSobolev_core_sequence
end KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
