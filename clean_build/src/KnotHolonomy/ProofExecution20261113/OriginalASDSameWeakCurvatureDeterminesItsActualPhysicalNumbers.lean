import KnotHolonomy.ProofExecution20261113.Original0306SuppliesTheActualSourceDiskTopology
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

noncomputable section

open Set Filter MeasureTheory
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open scoped _root_.Topology Manifold ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameWeakCurvatureDeterminesItsActualPhysicalNumbers

universe u

def ExpectedTheSameWeakCurvatureDeterminesItsAxisRead : Prop := by
  exact ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), 0 < ν → S.GeometryConditions →
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
      borel (ASDGeometry.Complement S.completion)
    ∀ (F H : ASDClosedGraph.TwoForm S.bundle),
      (∀ᵐ q ∂S.measure, F q = H q) →
      ∀ (Ω Ψ : SurfaceCurvature S.completion),
        AxisCurvatureRelation S F Ω →
        AxisCurvatureRelation S H Ψ →
        Ω = Ψ

def ExpectedTheSameConfigurationHasOnePhysicalNumberPair : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (T : TopologyData d),
    0 < ν → S.GeometryConditions →
      ∀ (a : S.Configuration) (k1 m1 k2 m2 : ℝ),
        T.PhysicalNumbersRelation S a k1 m1 → T.PhysicalNumbersRelation S a k2 m2 →
          k1 = k2 ∧ m1 = m2

open Manifold KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

open private originalMetricVolume_hasFinitePositiveNeighborhoods from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private actual_normal_projection_coordinates actual_off_axis_source_iff
  actual_off_axis_source_dense_in_uniformizing_source from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem actual_coverPoint_isOpenMap
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} (hν : 0 < ν) (C : ASDGeometry.AdaptedNormalChart G) :
    IsOpenMap (ASDAdjoint.coverPoint ν C) := by
  have hOff : IsOpen (ASDAdjoint.OffAxisSource (G := G) ν C) := by
    have hSet : ASDAdjoint.OffAxisSource (G := G) ν C =
        ASDGeometry.uniformizingSource G ν C ∩ {z | ASDGeometry.normalProjection z ≠ 0} :=
      Set.ext (actual_off_axis_source_iff C)
    rw [hSet]
    exact (ASDGeometry.uniformizingSource_isOpen G ν C).inter
      (isOpen_ne_fun ASDGeometry.normalProjection.continuous continuous_const)
  have hUniform :=
    OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient
      ν hν
  have hAmbient : IsOpenMap (fun z : ASDAdjoint.OffAxisSource (G := G) ν C =>
      ASDGeometry.uniformizingMap G ν C z.val) := by
    intro V hV
    let X := Subtype.val '' V
    have hX : IsOpen X := hOff.isOpenMap_subtype_val V hV
    let Y := ASDGeometry.normalUniformizingCoordinates ν '' X
    have hY : IsOpen Y := hUniform.2.2.1 X hX
    have hSource : Y ⊆ C.chart.source := by
      rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩
      exact z.property.1
    simpa only [Y, X, Set.image_image, ASDGeometry.uniformizingMap, Function.comp_apply] using
      C.chart.isOpen_image_of_subset_source hY hSource
  exact hAmbient.subtype_mk _

private theorem normal_uniformizer_fixes_axis (ν : ℕ) (z : Model 4)
    (hz : z 2 = 0 ∧ z 3 = 0) : ASDGeometry.normalUniformizingCoordinates ν z = z := by
  have hNormal : ASDGeometry.normalProjection z = 0 := by
    rw [actual_normal_projection_coordinates]
    ext i
    fin_cases i <;> simp [hz.1, hz.2]
  have hZero : NormalCone.coverMap ν (0 : Model 2) = 0 :=
    norm_eq_zero.mp (by rw [NormalCone.coverMap_norm, norm_zero])
  rw [ASDGeometry.normalUniformizingCoordinates, hNormal, hZero, map_zero, add_zero]
  ext i
  fin_cases i <;>
    simp [ASDGeometry.tangentialProjection, EuclideanSpace.inner_single_left, hz.1, hz.2]

set_option linter.style.haveILetI false in
/-- Two continuous lifts of the same almost-everywhere physical curvature have
the same first diagonal evaluated on the actual surface chart tangents. -/
theorem the_same_weak_curvature_determines_its_actual_axis_read :
    ExpectedTheSameWeakCurvatureDeterminesItsAxisRead.{u} := by
  intro K d ν omega S hν hGeom
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
    borel (ASDGeometry.Complement S.completion)
  letI : Measure.IsOpenPosMeasure S.measure :=
    (originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom).2
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  intro F H hAE Ω Ψ hΩ hΨ
  have hDense : Dense {q | F q = H q} := Measure.dense_of_ae hAE
  funext p
  let C := S.atlas.charts p
  let O := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
  let U := ASDGeometry.uniformizingSource S.completion ν C.chart
  let q := ASDAdjoint.coverPoint ν C.chart
  obtain ⟨f, hf, hfCover, hfAxis⟩ := hΩ p
  obtain ⟨g, hg, hgCover, hgAxis⟩ := hΨ p
  have hOffDense : Dense (q ⁻¹' {y | F y = H y}) :=
    hDense.preimage (actual_coverPoint_isOpenMap hν C.chart)
  have hSub : O ⊆ U := fun _ hz => hz.1
  have hOnOff : (fun z : O => f z.val) = (fun z : O => g z.val) := by
    apply Continuous.ext_on hOffDense
    · exact continuousOn_iff_continuous_domRestrict.mp (hf.mono hSub)
    · exact continuousOn_iff_continuous_domRestrict.mp (hg.mono hSub)
    · intro z hz
      apply ContinuousMultilinearMap.ext
      intro v
      change F (q z) = H (q z) at hz
      rw [hfCover z v, hgCover z v, hz]
  have hOff : EqOn f g O :=
    fun z hz => congrFun hOnOff ⟨z, hz⟩
  have hOn : EqOn f g U := hOff.of_subset_closure hf hg hSub
    (actual_off_axis_source_dense_in_uniformizing_source C.chart)
  let coord := fun s : Completion.Surface d =>
    C.chart.chart.symm (Completion.surfaceMap d s)
  have hp := S.atlas.covers_surface p
  have hz : coord p ∈ C.chart.chart.source := C.chart.chart.symm.map_source hp
  have hNormal : coord p 2 = 0 ∧ coord p 3 = 0 := by
    apply (C.chart.surface_iff (coord p) hz).mp
    exact ⟨p, (C.chart.chart.right_inv hp).symm⟩
  have hzU : coord p ∈ U := by
    change ASDGeometry.normalUniformizingCoordinates ν (coord p) ∈ C.chart.chart.source
    rwa [normal_uniformizer_fixes_axis ν (coord p) hNormal]
  apply ContinuousMultilinearMap.ext
  intro v
  let w := fun i => mfderiv (𝓡 2) 𝓘(ℝ,Model 4) coord p (v i)
  calc
    Ω p v = ASDAdjoint.modelMatrix (f (coord p) w) 0 0 := ((hfAxis p hp).2 v).symm
    _ = ASDAdjoint.modelMatrix (g (coord p) w) 0 0 :=
      congrArg (fun t => ASDAdjoint.modelMatrix (t w) 0 0) (hOn hzU)
    _ = Ψ p v := (hgAxis p hp).2 v

set_option linter.style.haveILetI false in
/-- The actual trace integral and whole-surface monopole integral determine one
pair for the same original configuration and the same topology data. -/
theorem the_same_original_configuration_has_one_actual_physical_number_pair :
    ExpectedTheSameConfigurationHasOnePhysicalNumberPair.{u} := by
  intro K d ν omega S T hν hGeom a k₁ m₁ k₂ m₂ h₁ h₂
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
    borel (ASDGeometry.Complement S.completion)
  obtain ⟨F, Ω, hF, hΩ, _, _, hk₁, hm₁⟩ := h₁
  obtain ⟨H, Ψ, hH, hΨ, _, _, hk₂, hm₂⟩ := h₂
  obtain ⟨aF, daF, rF, haF, hdaF, hrF, hweakF⟩ := hF
  obtain ⟨aH, daH, rH, haH, hdaH, hrH, hweakH⟩ := hH
  have hBoth :=
    OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
      S hGeom a aF aH daF daH F H rF rH haF haH hdaF hdaH hrF hrH hweakF hweakH
  have hAE : ∀ᵐ q ∂S.measure, F q = H q := hBoth.mono fun _ h => h.2.2
  have hSurface :=
    the_same_weak_curvature_determines_its_actual_axis_read S hν hGeom F H hAE Ω Ψ hΩ hΨ
  constructor
  · rw [hk₁, hk₂]
    apply integral_congr_ae
    filter_upwards [hAE] with q hq
    unfold ASDClosedGraph.curvatureKappaDensity ASDClosedGraph.traceWedgeCoefficient
    rw [hq]
  · rw [hm₁, hm₂, hSurface]

end KnotHolonomy.ProofExecution20261113.OriginalASDSameWeakCurvatureDeterminesItsActualPhysicalNumbers
