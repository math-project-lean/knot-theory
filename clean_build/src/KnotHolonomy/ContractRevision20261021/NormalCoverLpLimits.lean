import KnotHolonomy.ContractRevision20261021.MetricNormalCoverLp
import KnotHolonomy.ContractRevision20261021.RoughNormalCoverMeasurability
import KnotHolonomy.ContractRevision20261021.TensorReconstruction

/-!
One actual full-cover compact constant transports convergence of the SAME
new physical coefficient arrays. Both the cover functions and the new
physical arrays have explicit independent measurability before applying
the L2 bound. The compact set may meet the normal axis.

The final local-coefficient wrapper derives cover measurability from the
original weak scalar coefficients; it does not assume an inverse Borel
coordinate reconstruction or old-vector MemLp. No global reverse density,
curvature convergence, Bianchi equation or elliptic gain is claimed here.
SOURCE CANDIDATE until source and fresh audit both pass.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.NormalCoverLpLimits
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261021.MetricNormalCoverLp
open KnotHolonomy.ContractRevision20261021.RoughNormalCoverMeasurability
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- The same geometric constant works for every difference, before any
limit is taken. Neither side is replaced by a scalar eLpNorm without its
own vector measurability. -/
theorem actualNormalCoverTensor_compact_L2_tendsto
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    letI : NormedAddCommGroup
        (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    ∀ (T : ℕ → CovariantTensor S.bundle p) (T₀ : CovariantTensor S.bundle p)
      (f : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
      (f₀ : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel),
      (∀ N, AEStronglyMeasurable (f N) (volume.restrict P)) →
      AEStronglyMeasurable f₀ (volume.restrict P) →
      (∀ N (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin p → Model 4), f N z.val v = (S.atlas.charts s).fiberIsometry z
          (T N (coverPoint nu (S.atlas.charts s).chart z)
            (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) →
      (∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin p → Model 4), f₀ z.val v = (S.atlas.charts s).fiberIsometry z
          (T₀ (coverPoint nu (S.atlas.charts s).chart z)
            (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) →
      (∀ N, AEStronglyMeasurable (weightedTensor AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) (T N)) S.measure) →
      AEStronglyMeasurable (weightedTensor AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T₀) S.measure →
      Tendsto (fun N => eLpNorm
        (weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (T N) - weightedTensor AdjointModel S.metricData.metric
            ASDDomains.coefficientBasis (fun _ => 1) T₀) 2 S.measure) atTop (𝓝 0) →
      Tendsto (fun N => eLpNorm (f N - f₀) 2 (volume.restrict P)) atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  intro T T₀ f f₀ hf hf₀ hmatch hmatch₀ hT hT₀ hconv
  obtain ⟨C, hC, hbound⟩ :=
    actualNormalCoverTensor_compact_L2_bound S hS q₀ s P hP hsub p
  have hupper : Tendsto (fun N => C * eLpNorm
      (weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) (T N) - weightedTensor AdjointModel S.metricData.metric
          ASDDomains.coefficientBasis (fun _ => 1) T₀) 2 S.measure) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv (Or.inr hC.ne)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ => bot_le)
  intro N
  have heq (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin p → Model 4) :
      (f N - f₀) z.val v = (S.atlas.charts s).fiberIsometry z
        ((T N - T₀) (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) := by
    simpa only [Pi.sub_apply, ContinuousMultilinearMap.sub_apply, map_sub] using
      congrArg₂ (· - ·) (hmatch N z v) (hmatch₀ z v)
  have hphysical : AEStronglyMeasurable
      (weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) (T N - T₀)) S.measure := by
    rw [weightedTensor_sub]
    exact (hT N).sub hT₀
  have h := hbound (T N - T₀) (f N - f₀) ((hf N).sub hf₀) heq hphysical.restrict
  rw [weightedTensor_sub] at h
  exact h.trans (_root_.mul_le_mul_right
    (eLpNorm_mono_measure _ Measure.restrict_le_self) C)

include hS in
/-- Actual local weak scalar L2 data supply the cover measurability in
the preceding limit theorem. The limit is the literal pullback of T₀. -/
theorem roughNormalTensor_compact_L2_tendsto
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    {p : ℕ} (T : ℕ → CovariantTensor S.bundle p) (T₀ : CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    letI : NormedAddCommGroup
        (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    (∀ N a index out, LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) a)
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis (T N) a index out)) →
    (∀ a index out, LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) a)
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T₀ a index out)) →
    (∀ N, AEStronglyMeasurable (weightedTensor AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) (T N)) S.measure) →
    AEStronglyMeasurable (weightedTensor AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) T₀) S.measure →
    Tendsto (fun N => eLpNorm
      (weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) (T N) - weightedTensor AdjointModel S.metricData.metric
          ASDDomains.coefficientBasis (fun _ => 1) T₀) 2 S.measure) atTop (𝓝 0) →
    Tendsto (fun N => eLpNorm
      (nativeNormalTensorPullback S s (T N) - nativeNormalTensorPullback S s T₀)
        2 (volume.restrict P)) atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  intro hlocal hlocal₀ hT hT₀ hconv
  exact actualNormalCoverTensor_compact_L2_tendsto S hS q₀ s P hP hsub p T T₀
    (fun N => nativeNormalTensorPullback S s (T N)) (nativeNormalTensorPullback S s T₀)
    (fun N => (roughNormalTensor_aestronglyMeasurable S hS s (T N) (hlocal N)).restrict)
    (roughNormalTensor_aestronglyMeasurable S hS s T₀ hlocal₀).restrict
    (fun N => nativeNormalTensorPullback_offAxis S s (T N))
    (nativeNormalTensorPullback_offAxis S s T₀) hT hT₀ hconv

#print axioms actualNormalCoverTensor_compact_L2_tendsto
#print axioms roughNormalTensor_compact_L2_tendsto
end KnotHolonomy.ContractRevision20261021.NormalCoverLpLimits
