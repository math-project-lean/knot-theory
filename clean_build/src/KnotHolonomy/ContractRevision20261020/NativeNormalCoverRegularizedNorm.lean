import KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarEnergy
import KnotHolonomy.ContractRevision20261020.NativeTensorScalarEnergy
import KnotHolonomy.ContractRevision20261020.NativeLocalSobolevFour

/-! The regularized physical tensor norm has a genuine smooth extension
through the axis of the original covering chart. Its one actual tensor
lift supplies every regularization parameter. Compact cutoff Sobolev
estimates therefore apply on the full four-dimensional cover itself. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverRegularizedNorm
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeNormalCoverScalarEnergy NativeCovariantCalculus

def actualCoverRegularizedTensorNorm {p : ℕ} (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (epsilon : ℝ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
      ASDAdjoint.AdjointModel) (z : Model 4) : ℝ :=
  Real.sqrt (epsilon^2 + actualCoverTensorEnergy nu b a f z) - epsilon

theorem actualCoverRegularizedTensorNorm_contDiffOn {p : ℕ} (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
      ASDAdjoint.AdjointModel) (U : Set (Model 4)) (hf : ContDiffOn ℝ ∞ f U)
    (hE : ∀ z ∈ U, 0 ≤ actualCoverTensorEnergy nu b a f z) :
    ContDiffOn ℝ ∞ (actualCoverRegularizedTensorNorm nu b a epsilon f) U := by
  have henergy := actualCoverTensorEnergy_contDiffOn nu b a ha f U hf
  have hp : ∀ z ∈ U, epsilon^2 + actualCoverTensorEnergy nu b a f z ≠ 0 := by
    intro z hz
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hepsilon) (hE z hz)).ne'
  exact ((contDiffOn_const.add henergy).sqrt hp).sub contDiffOn_const

theorem actualCoverRegularizedTensorNorm_nonneg {p : ℕ} (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
      ASDAdjoint.AdjointModel) (z : Model 4)
    (hE : 0 ≤ actualCoverTensorEnergy nu b a f z) :
    0 ≤ actualCoverRegularizedTensorNorm nu b a epsilon f z := by
  apply sub_nonneg.mpr
  exact (Real.le_sqrt hepsilon (add_nonneg (sq_nonneg _) hE)).mpr
    (le_add_of_nonneg_right hE)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
theorem actualCoverRegularizedTensorNorm_eq_physical {p : ℕ} (s : Completion.Surface d) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
      (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
        ASDAdjoint.AdjointModel),
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
          (T (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
            (fun j => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v j)))) →
      ∀ (epsilon : ℝ)
        (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
        actualCoverRegularizedTensorNorm nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) epsilon f z.val =
        nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
          ASDDomains.coefficientBasis epsilon T
          (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T f hf epsilon z
  change Real.sqrt (epsilon^2 + actualCoverTensorEnergy nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) f z.val) - epsilon = _
  rw [actualCoverTensorEnergy_eq_physical S hS s T f hf z]
  rfl

include hS in
/-- A single original tensor lift works for ALL positive regularizations.
In particular no scalar extension across the axis is assumed as input. -/
theorem actualOrbifoldTensor_regularizedNorm_extension {p : ℕ} (s : Completion.Surface d) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle p),
      ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T →
      ∃ f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
          ASDAdjoint.AdjointModel,
        ∀ epsilon : ℝ, 0 < epsilon →
          ContDiffOn ℝ ∞ (actualCoverRegularizedTensorNorm nu (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) epsilon f)
            (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) ∧
          (∀ z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart,
            0 ≤ actualCoverRegularizedTensorNorm nu (S.metricData.surfaceMetrics s)
              (S.metricData.normalConnections s) epsilon f z) ∧
          (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
            actualCoverRegularizedTensorNorm nu (S.metricData.surfaceMetrics s)
              (S.metricData.normalConnections s) epsilon f z.val =
            nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
              ASDDomains.coefficientBasis epsilon T
              (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T hT
  obtain ⟨f,hf,heq,hdeck⟩ := hT
  have hE := actualCoverTensorEnergy_nonneg S hS s T f hf heq
  refine ⟨f,?_⟩
  intro epsilon hepsilon
  refine ⟨actualCoverRegularizedTensorNorm_contDiffOn nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) epsilon hepsilon f _ hf hE,?_,?_⟩
  · intro z hz
    exact actualCoverRegularizedTensorNorm_nonneg nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) epsilon hepsilon.le f z (hE z hz)
  · exact actualCoverRegularizedTensorNorm_eq_physical S hS s T f heq epsilon

/-- The genuine four-dimensional Sobolev estimate is applied to the
full-cover regularized norm, with multiplication before differentiation. -/
theorem actualCoverRegularizedTensorNorm_cutoff_L4 {p : ℕ} (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
      ASDAdjoint.AdjointModel) (U : Set (Model 4)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hE : ∀ z ∈ U, 0 ≤ actualCoverTensorEnergy nu b a f z)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hcompact : HasCompactSupport psi)
    (hsub : tsupport psi ⊆ U) :
    eLpNorm (fun z => psi z * actualCoverRegularizedTensorNorm nu b a epsilon f z) 4 volume ≤
      nativeFourSobolevConstant * eLpNorm
        (fderiv ℝ (fun z => psi z * actualCoverRegularizedTensorNorm nu b a epsilon f z)) 2 volume :=
  nativeLocalCutoff_eLpNorm_four_le U hU _
    (actualCoverRegularizedTensorNorm_contDiffOn nu b a ha epsilon hepsilon f U hf hE)
    psi hpsi hcompact hsub

#print axioms actualCoverRegularizedTensorNorm_eq_physical
#print axioms actualOrbifoldTensor_regularizedNorm_extension
#print axioms actualCoverRegularizedTensorNorm_cutoff_L4

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverRegularizedNorm
