import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere
import Mathlib.Geometry.Manifold.Instances.Real

/-! The actual standard half-space model frontier is Lebesgue null.
The normal axis and the boundary hyperplane remain distinct sets. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceHalfSpaceNullMeasure
open KnotHolonomy.Dots.SharedGeometry

theorem actualHalfspace_range :
    range (𝓡∂ 4)={w:E4 | 0≤w 0} := by
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact z.property
  · intro hw
    exact ⟨⟨w,hw⟩,rfl⟩

theorem actualHalfspace_frontier_subset :
    frontier (range (𝓡∂ 4))⊆{w:E4 | w 0=0} := by
  rw [actualHalfspace_range]
  intro w hw
  have hc : IsClosed {z:E4 | 0≤z 0} := isClosed_le continuous_const (by fun_prop)
  have hn : 0≤w 0 := by
    have h := hw.1
    rwa [hc.closure_eq] at h
  change w 0=0
  by_contra hne
  have hp : 0<w 0 := lt_of_le_of_ne hn (Ne.symm hne)
  have hopen : IsOpen {z:E4 | 0<z 0} := isOpen_lt continuous_const (by fun_prop)
  have hsub : {z:E4 | 0<z 0}⊆{z:E4 | 0≤z 0} := by
    intro z hz
    change 0≤z 0
    exact le_of_lt (show 0<z 0 from hz)
  have hi : w∈interior {z:E4 | 0≤z 0} :=
    interior_maximal hsub hopen hp
  exact hw.2 hi

theorem actualHalfspace_hyperplane_measure_zero :
    volume {w:E4 | w 0=0}=0 := by
  let L : E4 →ₗ[ℝ] ℝ :=
    { toFun := fun w=>w 0
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  have hL : L≠0 := by
    intro h
    have hh := congrArg (fun A : E4 →ₗ[ℝ] ℝ=>
      A (EuclideanSpace.basisFun (Fin 4) ℝ 0)) h
    change (EuclideanSpace.basisFun (Fin 4) ℝ 0) 0=0 at hh
    simpa [EuclideanSpace.basisFun_apply,PiLp.single_apply] using hh
  exact Measure.addHaar_submodule volume (LinearMap.ker L)
    (fun h=>hL (LinearMap.ker_eq_top.mp h))

theorem actualHalfspace_frontier_measure_zero :
    volume (frontier (range (𝓡∂ 4)))=0 :=
  measure_mono_null actualHalfspace_frontier_subset actualHalfspace_hyperplane_measure_zero

#print axioms actualHalfspace_frontier_measure_zero
end KnotHolonomy.ContractRevision20261109.SourceHalfSpaceNullMeasure
