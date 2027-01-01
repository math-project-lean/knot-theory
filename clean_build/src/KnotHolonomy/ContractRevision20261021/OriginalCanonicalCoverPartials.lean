import KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
import KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartialLp

/-!
Actual first partials of the SAME full-cover jets converge to the literal
B/Gamma expression of the SAME canonical adjacent jets. The smooth core
partials are genuine Frechet derivatives, and all cover functions retain
independent measurability in the compact L2 estimates.

The pure core partial identities are versioned from the exact CP028 NativeOriginalCoreCoverPartialLp
source; the new convergence uses the E21 physical coefficient carrier.
No old canonical inverse, old vector MemLp, global reverse density or
extra weak-derivative witness is used. SOURCE CANDIDATE, not yet compiled.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCoreCoverJets
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartials
open KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartialLp
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def originalCoreCoverTensorJetPartial (s : Completion.Surface d) (degree k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : ℕ)
    (i : Fin 4) (index : Fin (tensorRank degree j) → Fin 4) (z : Model 4) : AdjointModel :=
  fderiv ℝ (actualModelTensorCoefficient (originalCoreCoverTensorJet S hS s degree k a j) index) z
    (EuclideanSpace.basisFun (Fin 4) ℝ i)

include hS in
theorem originalCoreCoverTensorJetPartial_ae
    (s : Completion.Surface d) (P : Set (Model 4)) (hP : MeasurableSet P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (degree k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : ℕ)
    (i : Fin 4) (index : Fin (tensorRank degree j) → Fin 4) :
    originalCoreCoverTensorJetPartial S hS s degree k a j i index =ᵐ[volume.restrict P]
      actualModelPartialCoefficient (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s)
        (originalCoreCoverTensorJet S hS s degree k a j)
        (originalCoreCoverTensorJet S hS s degree k a (j+1)) i index := by
  filter_upwards [ae_restrict_mem hP] with z hz
  exact originalCoreCoverTensorJet_partial_eq S hS s degree k a j z (hsub hz) i index

include hS in
theorem originalCoreCoverTensorJetPartial_memLp
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (degree k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : ℕ) (hj : j+1 ≤ k)
    (i : Fin 4) (index : Fin (tensorRank degree j) → Fin 4) :
    MemLp (originalCoreCoverTensorJetPartial S hS s degree k a j i index) 2 (volume.restrict P) := by
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j+1) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  have hf : MemLp (originalCoreCoverTensorJet S hS s degree k a j) 2 (volume.restrict P) :=
    originalCoreCoverTensorJet_memLp S hS q₀ s P hP hsub degree k a ⟨j,by omega⟩
  have hdf : MemLp (originalCoreCoverTensorJet S hS s degree k a (j+1)) 2 (volume.restrict P) :=
    originalCoreCoverTensorJet_memLp S hS q₀ s P hP hsub degree k a ⟨j+1,by omega⟩
  have hB := (referenceCoverCoefficients_condition S hS s).1.continuousOn
  obtain ⟨C,hC,hbound⟩ := actualModelPartialCoefficient_compact_L2_bound
    (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
    _ hB P hP hsub (tensorRank degree j)
  have hnorm := hbound _ _ hf.aestronglyMeasurable hdf.aestronglyMeasurable i index
  have hmem : MemLp
      (actualModelPartialCoefficient (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s)
        (originalCoreCoverTensorJet S hS s degree k a j)
        (originalCoreCoverTensorJet S hS s degree k a (j+1)) i index)
      2 (volume.restrict P) :=
    hnorm.trans_lt (ENNReal.mul_lt_top hC
      (ENNReal.add_lt_top.mpr ⟨hdf.eLpNorm_lt_top,hf.eLpNorm_lt_top⟩))
  exact (memLp_congr_ae
    (originalCoreCoverTensorJetPartial_ae S hS s P hP.measurableSet hsub degree k a j i index)).2 hmem

/-- The actual model formula of the same canonical adjacent tensor pair;
no derivative representative is chosen independently. -/
def canonicalCoverTensorPartial (s : Completion.Surface d) (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin k)
    (i : Fin 4) (index : Fin (tensorRank degree j.val) → Fin 4) : Model 4 → AdjointModel :=
  actualModelPartialCoefficient (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s)
    (canonicalCoverTensor S hS s degree k u j.castSucc)
    (canonicalCoverTensor S hS s degree k u j.succ) i index

include hS in
theorem canonicalCoverTensorPartial_memLp
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (j : Fin k) (i : Fin 4) (index : Fin (tensorRank degree j.val) → Fin 4)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    MemLp (canonicalCoverTensorPartial S hS s degree k u j i index) 2
      (volume.restrict P) := by
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val+1) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  have hf := canonicalCoverTensor_memLp S hS q₀ s P hP hsub degree k u j.castSucc
  have hdf := canonicalCoverTensor_memLp S hS q₀ s P hP hsub degree k u j.succ
  obtain ⟨C,hC,hbound⟩ := actualModelPartialCoefficient_compact_L2_bound
    (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
    _ (referenceCoverCoefficients_condition S hS s).1.continuousOn P hP hsub
    (tensorRank degree j.val)
  have h := hbound _ _ hf.aestronglyMeasurable hdf.aestronglyMeasurable i index
  exact h.trans_lt (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr
    ⟨hdf.eLpNorm_lt_top,hf.eLpNorm_lt_top⟩))

include hS in
/-- The literal derivatives of ONE core sequence converge to the same
canonical adjacent-pair formula on every compact FULL normal set. -/
theorem originalCoreCoverTensorJetPartial_canonical_L2_tendsto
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
    (j : Fin k) (i : Fin 4) (index : Fin (tensorRank degree j.val) → Fin 4) :
    Tendsto (fun N => eLpNorm
      (originalCoreCoverTensorJetPartial S hS s degree k (sequence N) j.val i index -
        canonicalCoverTensorPartial S hS s degree k u j i index) 2
      (volume.restrict P)) atTop (𝓝 0) := by
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val+1) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  have hzero := originalCoreCoverTensorJet_canonical_L2_tendsto S hS q₀ s degree k
    sequence u hconv P hP hsub j.castSucc
  have hnext := originalCoreCoverTensorJet_canonical_L2_tendsto S hS q₀ s degree k
    sequence u hconv P hP hsub j.succ
  have hf := canonicalCoverTensor_memLp S hS q₀ s P hP hsub degree k u j.castSucc
  have hdf := canonicalCoverTensor_memLp S hS q₀ s P hP hsub degree k u j.succ
  have hB := (referenceCoverCoefficients_condition S hS s).1.continuousOn
  have hpartial := actualModelPartialCoefficient_tendsto_L2
    (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
    _ hB P hP hsub
    (fun N => originalCoreCoverTensorJet S hS s degree k (sequence N) j.val)
    (fun N => originalCoreCoverTensorJet S hS s degree k (sequence N) (j.val+1))
    (canonicalCoverTensor S hS s degree k u j.castSucc)
    (canonicalCoverTensor S hS s degree k u j.succ)
    (fun N => (originalCoreCoverTensorJet_memLp S hS q₀ s P hP hsub degree k
      (sequence N) j.castSucc).aestronglyMeasurable)
    (fun N => (originalCoreCoverTensorJet_memLp S hS q₀ s P hP hsub degree k
      (sequence N) j.succ).aestronglyMeasurable)
    hf.aestronglyMeasurable hdf.aestronglyMeasurable hzero hnext i index
  apply hpartial.congr
  intro N
  apply eLpNorm_congr_ae
  exact (originalCoreCoverTensorJetPartial_ae S hS s P hP.measurableSet hsub degree k
    (sequence N) j.val i index).symm.sub Filter.EventuallyEq.rfl

#print axioms originalCoreCoverTensorJetPartial_ae
#print axioms originalCoreCoverTensorJetPartial_memLp
#print axioms canonicalCoverTensorPartial_memLp
#print axioms originalCoreCoverTensorJetPartial_canonical_L2_tendsto
end KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverPartials

