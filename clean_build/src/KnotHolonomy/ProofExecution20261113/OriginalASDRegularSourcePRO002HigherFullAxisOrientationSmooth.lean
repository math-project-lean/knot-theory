import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisMetricRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionUniformizingVectors
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
open Set Filter Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherHodgeFrame
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalASDRegularSourcePRO002SignedCompletionUniformizingVectors
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisOrientationSmooth
universe u

open private actual_orientation_evaluation_smoothAt from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

/-- The actual physical off-axis source is precisely the original cover
source with its normal axis removed. This uses the unchanged adapted chart
surface equation and the literal normal cover map. -/
theorem same_actual_off_axis_source_is_the_original_source_minus_its_normal_axis
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    ASDAdjoint.OffAxisSource (G := G) nu C =
      ASDGeometry.uniformizingSource G nu C ∩
        {z : Model 4 | ASDGeometry.normalProjection z ≠ 0} := by
  ext z
  constructor
  · intro hz
    exact ⟨hz.1,original_off_axis_chart_point_has_nonzero_normal_projection G nu C ⟨z,hz⟩⟩
  · rintro ⟨hzU,hzNormal⟩
    refine ⟨hzU,?_⟩
    intro hzSurface
    have hCoords := (C.surface_iff (ASDGeometry.normalUniformizingCoordinates nu z) hzU).mp hzSurface
    have hCoverZero : KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap nu
        (ASDGeometry.normalProjection z) = 0 := by
      ext i
      fin_cases i
      · simpa [ASDGeometry.normalUniformizingCoordinates,ASDGeometry.tangentialProjection,
          ASDGeometry.normalInclusion,EuclideanSpace.inner_single_left] using hCoords.1
      · simpa [ASDGeometry.normalUniformizingCoordinates,ASDGeometry.tangentialProjection,
          ASDGeometry.normalInclusion,EuclideanSpace.inner_single_left] using hCoords.2
    exact KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_ne_zero nu hzNormal hCoverZero

/-- The original ambient top form applied to the actual derivative of the
original cover map and the four fixed model directions. -/
def actualFullAxisOrientation
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    Model 4 → ℝ :=
  letI := G.ambientCharts
  fun z => G.ambientOrientation.topForm (ASDGeometry.uniformizingMap G nu C z)
    (fun i : Fin 4 => ASDGeometry.uniformizingDerivative G nu C z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (EuclideanSpace.single i 1)))

/-- This scalar is exactly the orientation sign input of the retained
physical Hodge row at every actual off-axis point. -/
theorem same_actual_full_axis_orientation_is_the_literal_physical_orientation
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (z : ASDAdjoint.OffAxisSource (G := G) nu C) :
    actualFullAxisOrientation G nu C z.val =
      ASDGeometry.orientationForm G (ASDAdjoint.coverPoint nu C z)
        (fun i : Fin 4 => ASDAdjoint.coverTangent nu C z (EuclideanSpace.single i 1)) := by
  letI := G.ambientCharts
  simp only [actualFullAxisOrientation,ASDGeometry.orientationForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    original_complement_inclusion_derivative_is_identity,ASDAdjoint.coverTangent,
    ContinuousLinearMap.comp_apply,original_complement_inclusion_inverse_is_identity,
    ContinuousLinearMap.id_apply,Function.comp_apply]
  rfl

/-- The literal cover orientation is smooth off the actual normal axis.
Only the smooth original ambient orientation and the actual derivative of
the original cover map are used; no preferred fiber frame is differentiated. -/
theorem same_actual_full_axis_orientation_is_smooth_off_its_normal_axis
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    ContDiffOn ℝ ∞ (actualFullAxisOrientation G nu C)
      (ASDGeometry.uniformizingSource G nu C ∩
        {z : Model 4 | ASDGeometry.normalProjection z ≠ 0}) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let Z := ASDGeometry.uniformizingSource G nu C ∩
    {z : Model 4 | ASDGeometry.normalProjection z ≠ 0}
  let phi := ASDGeometry.uniformizingMap G nu C
  have hZOpen : IsOpen Z :=
    (ASDGeometry.uniformizingSource_isOpen G nu C).inter
      (isOpen_ne_fun ASDGeometry.normalProjection.continuous continuous_const)
  have hPhiAt (z : Model 4) (hz : z ∈ Z) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ phi z :=
    ASDGeometry.uniformizingMap_contMDiffAt G nu C hz.1 hz.2
  have hPhi : ContMDiffOn (𝓡 4) (𝓡 4) ∞ phi Z :=
    fun z hz => (hPhiAt z hz).contMDiffWithinAt
  let TZ : Set (TangentBundle (𝓡 4) (Model 4)) :=
    (Bundle.TotalSpace.proj : TangentBundle (𝓡 4) (Model 4) → Model 4) ⁻¹' Z
  have hTZOpen : IsOpen TZ := hZOpen.preimage
    (FiberBundle.continuous_proj (Model 4) (TangentSpace (𝓡 4) : Model 4 → Type))
  have hTangent : ContMDiffOn (𝓡 4).tangent (𝓡 4).tangent ∞
      (tangentMap (𝓡 4) (𝓡 4) phi) TZ := by
    have hWithin := hPhi.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hZOpen.uniqueMDiffOn
    apply hWithin.congr
    intro p hp
    exact (tangentMapWithin_eq_tangentMap (hZOpen.uniqueMDiffOn p.proj hp)
      ((hPhiAt p.proj hp).mdifferentiableAt (by simp))).symm
  intro z hz
  have hu (i : Fin 4) : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨phi x,ASDGeometry.uniformizingDerivative G nu C x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.single i 1))⟩ :
          TangentBundle (𝓡 4) (Completion.Ambient disk))) z := by
    let v : (x : Model 4) → TangentSpace (𝓡 4) x := fun x =>
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.single i 1)
    have hv : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x,v x⟩ : TangentBundle (𝓡 4) (Model 4))) z := by
      apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      exact contDiffAt_const
    let p : TangentBundle (𝓡 4) (Model 4) := ⟨z,v z⟩
    have hp : p ∈ TZ := hz
    have hAt : ContMDiffAt (𝓡 4).tangent (𝓡 4).tangent ∞
        (tangentMap (𝓡 4) (𝓡 4) phi) p :=
      hTangent.contMDiffAt (hTZOpen.mem_nhds hp)
    change ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => tangentMap (𝓡 4) (𝓡 4) phi
        (⟨x,v x⟩ : TangentBundle (𝓡 4) (Model 4))) z
    exact hAt.comp z hv
  have hOrientation := actual_orientation_evaluation_smoothAt G.ambientOrientation phi z
    (fun x i => ASDGeometry.uniformizingDerivative G nu C x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.single i 1)))
    (hPhiAt z hz) hu
  exact hOrientation.contDiffAt.contDiffWithinAt

/-- On the same actual punctured source the orientation never vanishes,
because the retained cover tangent is an actual native linear equivalence. -/
theorem same_actual_full_axis_orientation_ne_zero
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart ∩
      {x : Model 4 | ASDGeometry.normalProjection x ≠ 0}) :
    actualFullAxisOrientation S.completion nu (S.atlas.charts s).chart z ≠ 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hzOff : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := by
    rw [same_actual_off_axis_source_is_the_original_source_minus_its_normal_axis]
    exact hz
  rw [same_actual_full_axis_orientation_is_the_literal_physical_orientation
    S.completion nu (S.atlas.charts s).chart ⟨z,hzOff⟩]
  exact same_physical_orientation_nonzero_in_any_axes S.completion
    (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart ⟨z,hzOff⟩)
    (actualOriginalCoverNativeFrameEquiv S hGeom s ⟨z,hzOff⟩)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisOrientationSmooth
