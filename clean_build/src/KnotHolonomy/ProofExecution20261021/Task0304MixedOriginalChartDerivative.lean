import KnotHolonomy.Geometry.SurfaceGenus
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

noncomputable section
open Set Function Filter Manifold IsManifold
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304MixedOriginalChartDerivative
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus

private theorem ordinary_model_range : Set.range ordinaryModel = Set.univ := by
  ext v
  exact ⟨fun _ => Set.mem_univ v, fun _ => ⟨v, rfl⟩⟩

/-- The preferred interior coordinate germ is the identity on its actual open
Euclidean neighborhood, so the actual inclusion differential is the identity. -/
private theorem interior_inclusion_mfderiv_eq_id
    (S : CompactOrientedSurface.{u}) (p : SurfaceInterior S.core.carrier) :
    mfderiv ordinaryModel boundaryModel
      (Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) p =
      ContinuousLinearMap.id ℝ Plane := by
  have hi : MDifferentiableAt ordinaryModel boundaryModel
      (Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) p :=
    interior_inclusion_contMDiff.mdifferentiableAt (by simp)
  rw [hi.mfderiv_abuse]
  change fderivWithin ℝ
    (fun y : Plane =>
      extChartAt boundaryModel p.val ((interiorChart p).symm y).val)
    (Set.range ordinaryModel) (interiorChart p p) = ContinuousLinearMap.id ℝ Plane
  rw [ordinary_model_range, fderivWithin_univ,
    (interior_inclusion_coordinates_eventuallyEq p).fderiv_eq, fderiv_id]

/-- Arbitrary given ordinary coordinates and the original supplied positive chart
have invertible mixed coordinate derivative. No determinant sign is asserted. -/
theorem mixed_original_chart_derivative_invertible
    (S : CompactOrientedSurface.{u})
    (E : OpenPartialHomeomorph S.core.carrier HalfPlane)
    (hE : E ∈ S.core.orientation.charts)
    (χ : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
    (hχ : ContMDiffOn ordinaryModel ordinaryModel ∞ χ χ.source)
    (hχinv : ContMDiffOn ordinaryModel ordinaryModel ∞ χ.symm χ.target)
    (hcontain : ∀ p ∈ χ.source, (p : S.core.carrier) ∈ E.source) :
    ∀ x ∈ χ.target,
      ContinuousLinearMap.IsInvertible
        (fderiv ℝ (fun v : Plane => E.extend boundaryModel (χ.symm v).val) x)
 := by
  classical
  intro x hx
  let p : SurfaceInterior S.core.carrier := χ.symm x
  have hpχ : p ∈ χ.source := χ.map_target hx
  have hpE : p.val ∈ E.source := hcontain p hpχ
  have hE1 : E ∈ IsManifold.maximalAtlas boundaryModel 1 S.core.carrier :=
    IsManifold.maximalAtlas_subset_of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞) (S.core.orientation.smooth hE)
  have hEDiff : MDifferentiableAt boundaryModel ordinaryModel
      (E.extend boundaryModel) p.val := E.mdifferentiableAt_extend hE1 hpE
  have hEInv : ContinuousLinearMap.IsInvertible
      (mfderiv boundaryModel ordinaryModel (E.extend boundaryModel) p.val) :=
    isInvertible_mfderiv_extend hE1 hpE
  have hχMD : χ.MDifferentiable ordinaryModel ordinaryModel :=
    ⟨hχ.mdifferentiableOn (by simp), hχinv.mdifferentiableOn (by simp)⟩
  have hχDiff : MDifferentiableAt ordinaryModel ordinaryModel χ.symm x :=
    hχMD.mdifferentiableAt_symm hx
  have hχInv : ContinuousLinearMap.IsInvertible
      (mfderiv ordinaryModel ordinaryModel χ.symm x) :=
    ⟨hχMD.symm.mfderiv hx, rfl⟩
  have hi : MDifferentiableAt ordinaryModel boundaryModel
      (Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) p :=
    interior_inclusion_contMDiff.mdifferentiableAt (by simp)
  have hiInv : ContinuousLinearMap.IsInvertible
      (mfderiv ordinaryModel boundaryModel
        (Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) p) := by
    rw [interior_inclusion_mfderiv_eq_id S p]
    exact ⟨ContinuousLinearEquiv.refl ℝ Plane, rfl⟩
  have hmid : MDifferentiableAt ordinaryModel boundaryModel
      ((Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) ∘ χ.symm) x :=
    hi.comp x hχDiff
  have hmidEq : mfderiv ordinaryModel boundaryModel
      ((Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) ∘ χ.symm) x =
      (mfderiv ordinaryModel boundaryModel
        (Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) p).comp
          (mfderiv ordinaryModel ordinaryModel χ.symm x) :=
    mfderiv_comp x hi hχDiff
  let F : Plane → Plane := fun v => E.extend boundaryModel (χ.symm v).val
  have hFDiff : MDifferentiableAt ordinaryModel ordinaryModel F x :=
    hEDiff.comp x hmid
  have hchain : mfderiv ordinaryModel ordinaryModel F x =
      (mfderiv boundaryModel ordinaryModel (E.extend boundaryModel) p.val).comp
        ((mfderiv ordinaryModel boundaryModel
          (Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) p).comp
            (mfderiv ordinaryModel ordinaryModel χ.symm x)) := by
    have hstep : mfderiv ordinaryModel ordinaryModel F x =
        (mfderiv boundaryModel ordinaryModel (E.extend boundaryModel) p.val).comp
          (mfderiv ordinaryModel boundaryModel
            ((Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) ∘ χ.symm) x) :=
      mfderiv_comp x hEDiff hmid
    exact Eq.trans hstep (congrArg
      (fun L : Plane →L[ℝ] Plane =>
        (mfderiv boundaryModel ordinaryModel (E.extend boundaryModel) p.val).comp L)
      hmidEq)
  have hMFInv : ContinuousLinearMap.IsInvertible
      (mfderiv ordinaryModel ordinaryModel F x) := by
    rw [hchain]
    exact hEInv.comp (hiInv.comp hχInv)
  have hordinary : mfderiv ordinaryModel ordinaryModel F x = fderiv ℝ F x := by
    rw [hFDiff.mfderiv_abuse]
    change fderivWithin ℝ F (Set.range ordinaryModel) x = fderiv ℝ F x
    rw [ordinary_model_range, fderivWithin_univ]
  change ContinuousLinearMap.IsInvertible (fderiv ℝ F x)
  rw [← hordinary]
  exact hMFInv

end KnotHolonomy.ProofExecution20261021.Task0304MixedOriginalChartDerivative