import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisMetricIdentification
import Mathlib.Analysis.Matrix.Normed

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002OrdinaryAxisMetricIdentification
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisNormalizedMetricIdentification
universe u

open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

/-- On the same normalized source, the original atom's retained double-sum
Gram is the literal pullback of the canonical actual cover Gram through its
very same L. The conclusion is local on Uhat and asserts no equality outside
U. The displayed right-hand sum is definitionally affineCoverGram when that
separate full-axis row module is imported. -/
theorem same_retained_axis_metric_has_its_literal_actual_normalized_gram
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (s : Completion.Surface disk) (gc : SmoothMetric (Model 4)),
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
          (a b : Model 4),
        gc.tensor z.val ((NormedSpace.fromTangentSpace z.val).symm a)
          ((NormedSpace.fromTangentSpace z.val).symm b) =
        S.metricData.metric.tensor (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
          (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z a)
          (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z b)) →
      ∀ (x0 : Model 4) (L : Model 4 ≃L[ℝ] Model 4),
      let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
      let coord := fun x : Model 4 => x0 + L x
      let Uhat := coord ⁻¹' U
      let actual := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
        gc.tensor z ((NormedSpace.fromTangentSpace z).symm (e i))
          ((NormedSpace.fromTangentSpace z).symm (e j))
      let originalGhat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j =>
        ∑ a : Fin 4, ∑ b : Fin 4,
          (L (e i)).ofLp a * gram (coord x) a b * (L (e j)).ofLp b
      let actualGhat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j =>
        ∑ a : Fin 4, ∑ b : Fin 4,
          (L (e i)).ofLp a * CovariantSobolev.metricGram actual (coord x) a b *
            (L (e j)).ofLp b
      EqOn originalGhat actualGhat Uhat := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro s gc hPhysical x0 L U coord Uhat actual e gram originalGhat actualGhat
  have hMetric :=
    same_original_physical_metric_extension_has_the_literal_full_axis_metric_and_first_jets
      S hGeom s gc hPhysical
  have hGram (z : Model 4) (hz : z ∈ U) :
      gram z = CovariantSobolev.metricGram actual z := by
    calc
      gram z = CovariantSobolev.metricGram gc z := by
        rw [← cover_gram_is_metric_gram gc z]
        funext i j
        rw [original_cover_metric_linear_value]
        rfl
      _ = CovariantSobolev.metricGram actual z := hMetric.2.2.1 hz
  intro x hx
  dsimp only [originalGhat, actualGhat]
  rw [hGram (coord x) hx]

/-- The exact same local matrix equality transfers every metric condition
needed by the retained analytic cell: normalization, smoothness, positivity,
and the original inverse-entry bound at its unchanged delta. The subset
premise is supplied by the retained closure(Vsmall) subset Uhat intersection
box, and is not a new original SOURCE condition. -/
theorem same_normalized_gram_equality_retains_the_original_cell_conditions
    (gOld gActual : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (Uhat Vsmall : Set (Model 4)) (delta : ℝ)
    (hEq : EqOn gOld gActual Uhat)
    (hZero : (0 : Model 4) ∈ Uhat) (hV : Vsmall ⊆ Uhat)
    (hNorm : gOld 0 = 1) (hSmooth : ContDiffOn ℝ ∞ gOld Uhat)
    (hPos : ∀ x ∈ Uhat, Matrix.PosDef (gOld x))
    (hBound : ∀ i j : Fin 4, ∀ x ∈ Vsmall,
      |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j - (gOld x)⁻¹ i j| ≤ delta) :
    gActual 0 = 1 ∧ ContDiffOn ℝ ∞ gActual Uhat ∧
    (∀ x ∈ Uhat, Matrix.PosDef (gActual x)) ∧
    (∀ i j : Fin 4, ∀ x ∈ Vsmall,
      |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j - (gActual x)⁻¹ i j| ≤ delta) := by
  refine ⟨(hEq hZero).symm.trans hNorm, ?_, ?_, ?_⟩
  · exact hSmooth.congr (fun x hx => (hEq hx).symm)
  · intro x hx
    rw [← hEq hx]
    exact hPos x hx
  · intro i j x hx
    rw [← hEq (hV hx)]
    exact hBound i j x hx

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisNormalizedMetricIdentification
