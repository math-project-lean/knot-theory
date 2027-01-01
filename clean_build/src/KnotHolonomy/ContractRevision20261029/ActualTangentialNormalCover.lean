import KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
import KnotHolonomy.ContractRevision20261020.NativeOriginalConeCoverMetric
import KnotHolonomy.ContractRevision20261029.ActualNormalChartSignedThom

/-!
Exact tangential calculus for the ORIGINAL radius-preserving normal cover and
the actual surface chart. The cover need not be differentiable at its axis.
Only its genuine off-axis derivative is used, and every actual surface tangent
is proved to have zero normal coordinates. The actual complement inclusion
and its derivative inverse cancel on the SAME original point.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeOriginalConeCoverMetric
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

namespace KnotHolonomy.ContractRevision20261029.ActualTangentialNormalCover

theorem tangentialProjection_eq_of_normal_zero (v : Model 4) (hv : normalProjection v = 0) :
    tangentialProjection v = v := by
  obtain ⟨h2,h3⟩ := (normalProjection_eq_zero_iff v).mp hv
  ext i
  fin_cases i <;> simp [tangentialProjection, innerSL_apply_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply, h2, h3]

/-- The original off-axis cover derivative fixes every actual tangential
vector. No derivative of the radius-preserving cover at the axis is used. -/
theorem normalUniformizing_fderiv_tangential (nu : ℕ) (z v : Model 4)
    (hz : normalProjection z ≠ 0) (hv : normalProjection v = 0) :
    fderiv ℝ (normalUniformizingCoordinates nu) z v = v := by
  rw [actualNormalUniformizing_fderiv nu z hz]
  simp only [actualNormalUniformizingDifferential, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, hv, map_zero, add_zero]
  exact tangentialProjection_eq_of_normal_zero v hv

variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)

/-- Genuine native derivative of the actual cover, followed by the actual
open complement inclusion, on exactly the original tangential direction. -/
theorem originalCover_inclusion_tangent
    (nu : ℕ) (C : AdaptedNormalChart G) (z : OffAxisSource (G := G) nu C)
    (v : Model 4) (hv : normalProjection v = 0) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d)
      (coverPoint nu C z) (coverTangent nu C z v) =
        mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart (normalUniformizingCoordinates nu z.val)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (normalUniformizingCoordinates nu z.val)).symm v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualCoverTangent_eq_normalChartVector G nu C z v,
    normalUniformizing_fderiv_tangential nu z.val v
      (actualOffAxisCover_normalProjection_ne_zero G nu C z) hv]
  change mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d)
    (coverPoint nu C z)
      ((mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d)
        (coverPoint nu C z)).inverse
          (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart (normalUniformizingCoordinates nu z.val)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (normalUniformizingCoordinates nu z.val)).symm v))) = _
  exact (actualComplement_inclusion_isInvertible G _).self_apply_inverse _

/-- The genuine smooth inverse normal chart composed with the original
surface embedding, at every point belonging to that chart. -/
theorem surface_normal_coordinates_smoothAt (C : AdaptedNormalChart G)
    (p : Surface d) (hp : surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 4) ∞ (fun q : Surface d => C.chart.symm (surfaceMap d q)) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hp)).comp p
    G.surfaceEmbedding.contMDiff.contMDiffAt

/-- Actual surface coordinates lie on the original normal axis as a germ,
so their genuine native derivative has zero normal component. -/
theorem surface_normal_coordinates_tangent (C : AdaptedNormalChart G)
    (p : Surface d) (hp : surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ v : TangentSpace (𝓡 2) p,
      normalProjection (mfderiv (𝓡 2) 𝓘(ℝ,Model 4)
        (fun q : Surface d => C.chart.symm (surfaceMap d q)) p v) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  let c : Surface d → Model 4 := fun q => C.chart.symm (surfaceMap d q)
  have hc := surface_normal_coordinates_smoothAt G C p hp
  have heq : (normalProjection ∘ c) =ᶠ[𝓝 p] (fun _ => (0 : Model 2)) := by
    have hnear := G.surfaceEmbedding.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (C.chart.open_target.mem_nhds hp)
    filter_upwards [hnear] with q hq
    apply (normalProjection_eq_zero_iff (c q)).mpr
    apply (C.surface_iff (c q) (C.chart.map_target hq)).mp
    change C.chart (C.chart.symm (surfaceMap d q)) ∈ range (surfaceMap d)
    rw [C.chart.right_inv hq]
    exact mem_range_self q
  have hproj : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 2) ∞ normalProjection :=
    normalProjection.contDiff.contMDiff
  have h := mfderiv_comp_apply p
    (hproj.contMDiffAt.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) v
  rw [heq.mfderiv_eq, mfderiv_const] at h
  simp only [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply] at h
  change (0 : Model 2) = normalProjection (mfderiv (𝓡 2) 𝓘(ℝ,Model 4) c p v) at h
  exact h.symm

/-- Pushing the actual inverse-chart derivative forward recovers the SAME
original surface tangent, including its exact ambient base point. -/
theorem surface_normal_coordinates_pushforward (C : AdaptedNormalChart G)
    (p : Surface d) (hp : surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ v : TangentSpace (𝓡 2) p,
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart (C.chart.symm (surfaceMap d p))
        (mfderiv (𝓡 2) 𝓘(ℝ,Model 4)
          (fun q : Surface d => C.chart.symm (surfaceMap d q)) p v) =
      mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  let c : Surface d → Model 4 := fun q => C.chart.symm (surfaceMap d q)
  have hc := surface_normal_coordinates_smoothAt G C p hp
  have heq : (C.chart ∘ c) =ᶠ[𝓝 p] (surfaceMap d) := by
    have hnear := G.surfaceEmbedding.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (C.chart.open_target.mem_nhds hp)
    filter_upwards [hnear] with q hq
    exact C.chart.right_inv hq
  have h := mfderiv_comp_apply p
    ((C.smooth.contMDiffAt (C.chart.open_source.mem_nhds (C.chart.map_target hp))).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) v
  rw [heq.mfderiv_eq] at h
  exact h.symm

#print axioms normalUniformizing_fderiv_tangential
#print axioms originalCover_inclusion_tangent
#print axioms surface_normal_coordinates_tangent
#print axioms surface_normal_coordinates_pushforward
end KnotHolonomy.ContractRevision20261029.ActualTangentialNormalCover
end
