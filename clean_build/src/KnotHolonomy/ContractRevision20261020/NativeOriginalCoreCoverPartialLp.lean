import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreCoverLp
import KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartialLp

/-! The literal Euclidean partials of the ONE original full-cover jet
family are locally L2 and Cauchy along the original core approximating
sequence. No cover derivative or cover convergence hypothesis is added:
both follow from the next member of the SAME family and the original
jetMap convergence. These are the actual functions used in the weak
integration-by-parts limit on the full covering neighborhood. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCoreCoverPartialLp
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeOriginalCoreCoverJets NativeOriginalCoreCoverLp
open NativeModelCovariantPartials NativeModelCovariantPartialLp
open NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def originalCoreCoverTensorJetPartial (s : Completion.Surface d) (degree k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : ℕ)
    (i : Fin 4) (index : Fin (tensorRank degree j) → Fin 4) (z : Model 4) : AdjointModel :=
  fderiv ℝ (actualModelTensorCoefficient (originalCoreCoverTensorJet S hS s degree k a j) index) z
    (EuclideanSpace.basisFun (Fin 4) ℝ i)

include hS in
theorem originalCoreCoverTensorJetPartial_ae
    (s : Completion.Surface d) (P : Set (Model 4)) (hP : MeasurableSet P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (degree k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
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
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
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

include hS in
theorem originalCoreCoverTensorJetPartial_cauchy_L2
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (degree k : ℕ)
    (sequence : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (u : ASDDomains.JetSpace S.measure degree k)
    (hconv : Tendsto (fun N => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k (sequence N)) atTop (𝓝 u))
    (j : ℕ) (hj : j+1 ≤ k) (i : Fin 4) (index : Fin (tensorRank degree j) → Fin 4) :
    Tendsto (fun N : ℕ × ℕ => eLpNorm
      (originalCoreCoverTensorJetPartial S hS s degree k (sequence N.1) j i index -
        originalCoreCoverTensorJetPartial S hS s degree k (sequence N.2) j i index)
      2 (volume.restrict P)) atTop (𝓝 0) := by
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j+1) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  have hf (N : ℕ) : MemLp (originalCoreCoverTensorJet S hS s degree k (sequence N) j)
      2 (volume.restrict P) :=
    originalCoreCoverTensorJet_memLp S hS q₀ s P hP hsub degree k (sequence N) ⟨j,by omega⟩
  have hdf (N : ℕ) : MemLp (originalCoreCoverTensorJet S hS s degree k (sequence N) (j+1))
      2 (volume.restrict P) :=
    originalCoreCoverTensorJet_memLp S hS q₀ s P hP hsub degree k (sequence N) ⟨j+1,by omega⟩
  have hc := originalCoreCoverTensorJet_cauchy_L2 S hS q₀ s P hP hsub degree k sequence u hconv
    ⟨j,by omega⟩
  have hdc := originalCoreCoverTensorJet_cauchy_L2 S hS q₀ s P hP hsub degree k sequence u hconv
    ⟨j+1,by omega⟩
  have hB := (referenceCoverCoefficients_condition S hS s).1.continuousOn
  obtain ⟨C,hC,hbound⟩ := actualModelPartialCoefficient_compact_L2_bound
    (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
    _ hB P hP hsub (tensorRank degree j)
  have hsum := hdc.add hc
  simp only [add_zero] at hsum
  have hupper := ENNReal.Tendsto.const_mul hsum (Or.inr hC.ne)
  simp only [mul_zero] at hupper
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree (j+1)) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ => bot_le)
  intro N
  dsimp only
  rw [eLpNorm_congr_ae
    ((originalCoreCoverTensorJetPartial_ae S hS s P hP.measurableSet hsub degree k (sequence N.1) j i index).sub
      (originalCoreCoverTensorJetPartial_ae S hS s P hP.measurableSet hsub degree k (sequence N.2) j i index))]
  rw [← actualModelPartialCoefficient_sub]
  exact hbound _ _ ((hf N.1).aestronglyMeasurable.sub (hf N.2).aestronglyMeasurable)
    ((hdf N.1).aestronglyMeasurable.sub (hdf N.2).aestronglyMeasurable) i index

#print axioms originalCoreCoverTensorJetPartial_memLp
#print axioms originalCoreCoverTensorJetPartial_cauchy_L2

end KnotHolonomy.ContractRevision20261020.NativeOriginalCoreCoverPartialLp
