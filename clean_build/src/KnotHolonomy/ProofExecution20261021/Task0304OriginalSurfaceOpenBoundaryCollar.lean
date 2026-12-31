import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceBoundaryCollarProduct
import Mathlib.Geometry.Manifold.ContMDiff.Basic

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceOpenBoundaryCollar
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition

/-- The original boundary clock extends to a genuine original-open collar. -/
theorem original_surface_open_boundary_collar (S : CompactOrientedSurface.{u}) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  letI : Fact (0 < eps) := ⟨(collarWidth_spec f bc).1⟩
  let C := Circle × ↥(Set.Icc (0 : ℝ) eps)
  let P : TopologicalSpace.Opens C :=
    ⟨{q | q.2.val < eps},
      isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
  let U : TopologicalSpace.Opens S.core.carrier :=
    ⟨{p | 1 - eps < f p}, isOpen_lt continuous_const f.contMDiff.continuous⟩
  ∃ d : Diffeomorph ((𝓡 1).prod (𝓡∂ 1)) boundaryModel ↥P ↥U ∞,
    (boundaryModel.boundary S.core.carrier ⊆ (U : Set S.core.carrier)) ∧
    (∀ z : Circle,
      (d ⟨(z, ⟨0, le_rfl, (collarWidth_spec f bc).1.le⟩),
        (collarWidth_spec f bc).1⟩).val = S.boundary.map z) ∧
    (∀ q : ↥P, f (d q).val = 1 - q.val.2.val) := by
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  have heps : 0 < eps := (collarWidth_spec f bc).1
  let _ : Fact (0 < eps) := ⟨heps⟩
  let _ := nativeBoundaryChartedSpace (S := S.core.carrier)
  let _ := nativeTopstripChartedSpace f bc
  let C := Circle × ↥(Set.Icc (0 : ℝ) eps)
  let P : TopologicalSpace.Opens C :=
    ⟨{q | q.2.val < eps},
      isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
  let U : TopologicalSpace.Opens S.core.carrier :=
    ⟨{p | 1 - eps < f p}, isOpen_lt continuous_const f.contMDiff.continuous⟩
  obtain ⟨d, hzero, hvalue, hambient⟩ :=
    Task0304OriginalSurfaceBoundaryCollarProduct.original_surface_boundary_collar_product S
  have htime (r : OriginalTopstrip f bc) :
      (d.symm r).2.val = 1 - f r.val := by
    have hv : f r.val = 1 - (d.symm r).2.val :=
      (congrArg (fun r' : OriginalTopstrip f bc => f r'.val)
        (d.apply_symm_apply r)).symm.trans (hvalue (d.symm r))
    linarith only [hv]
  let lift : ↥U → OriginalTopstrip f bc := fun p =>
    ⟨p.val, ⟨le_of_lt p.property, relative_f_le_one bc p.val⟩⟩
  have hforward_mem (q : ↥P) : 1 - eps < f (d q.val).val := by
    have hv := hvalue q.val
    have ht : q.val.2.val < eps := q.property
    linarith only [hv, ht]
  let forward : ↥P → ↥U := fun q => ⟨(d q.val).val, hforward_mem q⟩
  have hinverse_mem (p : ↥U) : (d.symm (lift p)).2.val < eps := by
    have ht : (d.symm (lift p)).2.val = 1 - f p.val := htime (lift p)
    have hp : 1 - eps < f p.val := p.property
    linarith only [ht, hp]
  let inverse : ↥U → ↥P := fun p => ⟨d.symm (lift p), hinverse_mem p⟩
  have hleft : LeftInverse inverse forward := by
    intro q
    apply Subtype.ext
    have hlift : lift (forward q) = d q.val := by
      apply Subtype.ext
      rfl
    change d.symm (lift (forward q)) = q.val
    exact (congrArg (fun r : OriginalTopstrip f bc => d.symm r) hlift).trans
      (d.symm_apply_apply q.val)
  have hright : RightInverse inverse forward := by
    intro p
    apply Subtype.ext
    change (d (d.symm (lift p))).val = p.val
    exact congrArg (fun r : OriginalTopstrip f bc => r.val) (d.apply_symm_apply (lift p))
  have hforward_smooth :
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) boundaryModel ∞ forward := by
    have hraw : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) boundaryModel ∞
        (fun q : ↥P => (d q.val).val) :=
      hambient.comp (contMDiff_subtype_val (I := (𝓡 1).prod (𝓡∂ 1)) (U := P))
    exact (ContMDiff.subtypeVal_comp_iff U forward).mp hraw
  have hlift_smooth : ContMDiff boundaryModel boundaryModel ∞ lift := by
    apply (nativeTopstrip_lift_contMDiff_iff_original f bc lift).mpr
    change ContMDiff boundaryModel boundaryModel ∞
      (Subtype.val : ↥U → S.core.carrier)
    exact contMDiff_subtype_val
  have hinverse_smooth :
      ContMDiff boundaryModel ((𝓡 1).prod (𝓡∂ 1)) ∞ inverse := by
    have hraw : ContMDiff boundaryModel ((𝓡 1).prod (𝓡∂ 1)) ∞
        (fun p : ↥U => d.symm (lift p)) :=
      d.symm.contMDiff.comp hlift_smooth
    exact (ContMDiff.subtypeVal_comp_iff P inverse).mp hraw
  let openD : Diffeomorph ((𝓡 1).prod (𝓡∂ 1)) boundaryModel ↥P ↥U ∞ :=
    { toEquiv :=
        { toFun := forward
          invFun := inverse
          left_inv := hleft
          right_inv := hright }
      contMDiff_toFun := hforward_smooth
      contMDiff_invFun := hinverse_smooth }
  refine ⟨openD, ?_, ?_, ?_⟩
  · intro p hp
    change 1 - eps < f p
    have hf : f p = 1 := (relative_f_eq_one_iff bc p).mpr hp
    rw [hf]
    linarith only [heps]
  · intro z
    change (d (z, ⟨0, le_rfl, (collarWidth_spec f bc).1.le⟩)).val = S.boundary.map z
    exact hzero z
  · intro q
    change f (d q.val).val = 1 - q.val.2.val
    exact hvalue q.val

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceOpenBoundaryCollar
