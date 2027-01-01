import KnotHolonomy.ProofPlan.W03_06.Contract
import Mathlib.Topology.Algebra.Module.Basic

/-! Density and uniqueness for the ORIGINAL radius-preserving normal cover.
The actual axis is identified from the original adapted chart; no complex
power map or replacement divisor is introduced. These results make the
eventual continuous physical curvature and its surface value unambiguous. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis

theorem normalProjection_coordinates (z : Model 4) :
    normalProjection z = WithLp.toLp 2 ![z 2,z 3] := by
  ext i
  fin_cases i <;> simp [normalProjection, EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply]

theorem normalProjection_eq_zero_iff (z : Model 4) :
    normalProjection z = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by
  rw [normalProjection_coordinates]
  constructor
  · intro h
    exact ⟨congrArg (fun v : Model 2 => v 0) h,
      congrArg (fun v : Model 2 => v 1) h⟩
  · rintro ⟨h2,h3⟩
    ext i
    fin_cases i <;> simp [h2,h3]

theorem normalProjection_normalUniformizingCoordinates (ν : ℕ) (z : Model 4) :
    normalProjection (normalUniformizingCoordinates ν z) =
      NormalCone.coverMap ν (normalProjection z) := by
  ext i
  fin_cases i <;> simp [normalProjection, normalUniformizingCoordinates,
    tangentialProjection, normalInclusion, EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply]

theorem actualNormalCover_eq_zero_iff (ν : ℕ) (z : Model 2) :
    NormalCone.coverMap ν z = 0 ↔ z = 0 := by
  constructor
  · intro h
    apply norm_eq_zero.mp
    rw [← NormalCone.coverMap_norm ν z, h, norm_zero]
  · intro h
    subst z
    simp [NormalCone.coverMap]

theorem normalUniformizingCoordinates_eq_self_of_axis (ν : ℕ) (z : Model 4)
    (hz : normalProjection z = 0) : normalUniformizingCoordinates ν z = z := by
  obtain ⟨h2,h3⟩ := (normalProjection_eq_zero_iff z).mp hz
  ext i
  fin_cases i <;> simp [normalUniformizingCoordinates, tangentialProjection,
    normalInclusion, hz, NormalCone.coverMap, EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply, h2,h3]

/-- The original codimension-two normal axis has dense complement. -/
theorem actualNormalComplement_dense : Dense {z : Model 4 | normalProjection z ≠ 0} := by
  let L : Submodule ℝ (Model 4) := LinearMap.ker normalProjection.toLinearMap
  have hproper : L ≠ ⊤ := by
    intro htop
    have he : normalProjection (EuclideanSpace.basisFun (Fin 4) ℝ 2) = 0 := by
      change EuclideanSpace.basisFun (Fin 4) ℝ 2 ∈ L
      rw [htop]
      trivial
    have h0 := congrArg (fun v : Model 2 => v 0) he
    norm_num [normalProjection_coordinates, EuclideanSpace.basisFun_apply] at h0
  have hinterior : interior (L : Set (Model 4)) = ∅ := by
    letI : NeBot (𝓝[{x : ℝ | IsUnit x}] 0) := by
      have hset : {x : ℝ | IsUnit x} = ({0} : Set ℝ)ᶜ := by
        ext x
        simp
      rw [hset]
      exact (inferInstance : NeBot (𝓝[≠] (0 : ℝ)))
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hproper (L.eq_top_of_nonempty_interior' ⟨z,hz⟩)
  exact (interior_eq_empty_iff_dense_compl.mp hinterior)

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem actualUniformizingMap_surface_iff (ν : ℕ) (C : AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ uniformizingSource G ν C) :
    uniformizingMap G ν C z ∈ range (Completion.surfaceMap d) ↔ normalProjection z = 0 := by
  change C.chart (normalUniformizingCoordinates ν z) ∈ range (Completion.surfaceMap d) ↔ _
  rw [C.surface_iff _ hz, ← normalProjection_eq_zero_iff,
    normalProjection_normalUniformizingCoordinates, actualNormalCover_eq_zero_iff]

theorem actualOffAxisSource_eq (ν : ℕ) (C : AdaptedNormalChart G) :
    OffAxisSource (G := G) ν C = uniformizingSource G ν C ∩
      {z : Model 4 | normalProjection z ≠ 0} := by
  ext z
  constructor
  · rintro ⟨hz,hnot⟩
    exact ⟨hz, fun hn => hnot ((actualUniformizingMap_surface_iff G ν C z hz).mpr hn)⟩
  · rintro ⟨hz,hn⟩
    exact ⟨hz, fun hs => hn ((actualUniformizingMap_surface_iff G ν C z hz).mp hs)⟩

theorem actualUniformizingSource_subset_closure_offAxis (ν : ℕ) (C : AdaptedNormalChart G) :
    uniformizingSource G ν C ⊆ closure (OffAxisSource (G := G) ν C) := by
  rw [actualOffAxisSource_eq]
  exact actualNormalComplement_dense.open_subset_closure_inter (uniformizingSource_isOpen G ν C)

/-- Any two continuous extensions of the exact same off-axis function
agree throughout the original uniformizing source, including the axis. -/
theorem actualContinuousExtension_unique (ν : ℕ) (C : AdaptedNormalChart G)
    {W : Type*} [TopologicalSpace W] [T2Space W] (f h : Model 4 → W)
    (hf : ContinuousOn f (uniformizingSource G ν C))
    (hh : ContinuousOn h (uniformizingSource G ν C))
    (heq : EqOn f h (OffAxisSource (G := G) ν C)) :
    EqOn f h (uniformizingSource G ν C) :=
  heq.of_subset_closure hf hh (fun _ hz => hz.1)
    (actualUniformizingSource_subset_closure_offAxis G ν C)

theorem actualSurfaceCoordinates_mem_uniformizingSource (ν : ℕ)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    C.chart.symm (Completion.surfaceMap d p) ∈ uniformizingSource G ν C := by
  let z := C.chart.symm (Completion.surfaceMap d p)
  have hz : z ∈ C.chart.source := C.chart.map_target hp
  have haxis : z 2 = 0 ∧ z 3 = 0 :=
    (C.surface_iff z hz).mp (by rw [C.chart.right_inv hp]; exact mem_range_self p)
  change normalUniformizingCoordinates ν z ∈ C.chart.source
  rw [normalUniformizingCoordinates_eq_self_of_axis ν z
    ((normalProjection_eq_zero_iff z).mpr haxis)]
  exact hz

open EndpointIndexContracts

/-- The exact original AxisCurvatureRelation has at most one surface
curvature for one fixed physical F. Every chart's continuous extension is
first identified on the dense actual off-axis domain. -/
theorem axisCurvatureRelation_unique {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (F : ASDClosedGraph.TwoForm S.bundle)
    (Omega Lambda : SurfaceCurvature S.completion)
    (hOmega : AxisCurvatureRelation S F Omega) (hLambda : AxisCurvatureRelation S F Lambda) :
    Omega = Lambda := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts; letI := S.completion.surfaceManifold
  funext p
  obtain ⟨f,hfc,hfF,hfOmega⟩ := hOmega p
  obtain ⟨h,hhc,hhF,hhLambda⟩ := hLambda p
  let C := S.atlas.charts p
  have heq : EqOn f h (uniformizingSource S.completion ν C.chart) := by
    apply actualContinuousExtension_unique S.completion ν C.chart f h hfc hhc
    intro z hz
    apply ContinuousMultilinearMap.ext
    intro v
    exact (hfF ⟨z,hz⟩ v).trans (hhF ⟨z,hz⟩ v).symm
  have hp := S.atlas.covers_surface p
  have hz := actualSurfaceCoordinates_mem_uniformizingSource S.completion ν C.chart p hp
  have hvalue := heq hz
  apply ContinuousMultilinearMap.ext
  intro v
  have h1 := (hfOmega p hp).2 v
  have h2 := (hhLambda p hp).2 v
  rw [hvalue] at h1
  exact h1.symm.trans h2

#print axioms actualNormalComplement_dense
#print axioms actualContinuousExtension_unique
#print axioms axisCurvatureRelation_unique

end KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
