import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceActualCurveCutProduct
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceOpenBoundaryCollar
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.LieGroup

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceTwoSidedCutCollar
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition

theorem original_surface_two_sided_cut_collar (S : CompactOrientedSurface.{u}) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  let qS : Circle → Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map z, by
      rw [← S.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  ∀ (a : ℝ), 0 < a → a < eps →
    ∃ eta : ℝ, 0 < eta ∧ eta < a ∧ eta < eps - a ∧
      let T : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta) eta, isOpen_Ioo⟩
      let U : TopologicalSpace.Opens S.core.carrier :=
        ⟨{p | |(1 - f p) - a| < eta},
          isOpen_lt (((continuous_const.sub f.contMDiff.continuous).sub
            continuous_const).abs) continuous_const⟩
      ∃ D : Diffeomorph ((𝓡 1).prod (𝓘(ℝ))) boundaryModel
          (Circle × ↥T) ↥U ∞,
        (∀ q : Circle × ↥T,
          (D q).val = curve f bc (qS q.1, a + q.2.val)) ∧
        (∀ q : Circle × ↥T, f (D q).val = 1 - (a + q.2.val)) ∧
        ∀ q : Circle × ↥T, f (D q).val ≤ 1 - a ↔ 0 ≤ q.2.val := by
  classical
  intro f bc eps qS a ha haeps
  let eta : ℝ := min a (eps - a) / 2
  have hm : 0 < min a (eps - a) := lt_min ha (sub_pos.mpr haeps)
  have heta : 0 < eta := by dsimp only [eta]; linarith
  have hetaA : eta < a := by
    have h := min_le_left a (eps - a)
    dsimp only [eta]
    linarith
  have hetaE : eta < eps - a := by
    have h := min_le_right a (eps - a)
    dsimp only [eta]
    linarith
  refine ⟨eta, heta, hetaA, hetaE, ?_⟩
  intro T U
  let _ : Fact (0 < eps) := ⟨(collarWidth_spec f bc).1⟩
  let _ := nativeBoundaryChartedSpace (S := S.core.carrier)
  let _ := nativeTopstripChartedSpace f bc
  obtain ⟨d, _hzero, hvalue, hambient, hcurve, _hlevel, _hretained⟩ :=
    Task0304OriginalSurfaceActualCurveCutProduct.original_surface_actual_curve_cut_product S
  let C := Circle × ↥(Icc (0 : ℝ) eps)
  let IC := (𝓡 1).prod (𝓘(ℝ))
  let ICclosed := (𝓡 1).prod (𝓡∂ 1)
  have hshift_mem (q : Circle × ↥T) : 0 ≤ a + q.2.val ∧ a + q.2.val ≤ eps := by
    have hq : -eta < q.2.val ∧ q.2.val < eta := q.2.property
    constructor <;> linarith [hq.1, hq.2]
  let time : Circle × ↥T → ↥(Icc (0 : ℝ) eps) :=
    fun q => ⟨a + q.2.val, hshift_mem q⟩
  let g : Circle × ↥T → C := fun q => (q.1, time q)
  have htime_real : ContMDiff IC 𝓘(ℝ) ∞ (fun q : Circle × ↥T => a + q.2.val) := by
    have hs : ContMDiff IC 𝓘(ℝ) ∞ (fun q : Circle × ↥T => q.2.val) :=
      (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := T)).comp contMDiff_snd
    exact (contMDiff_const : ContMDiff IC 𝓘(ℝ) ∞ (fun _ : Circle × ↥T => a)).add hs
  have htime_smooth : ContMDiff IC (𝓡∂ 1) ∞ time := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    refine ⟨?_, ?_⟩
    · exact htime_real.continuous.subtype_mk (fun q => hshift_mem q)
    · exact htime_real
  have hg_smooth : ContMDiff IC ICclosed ∞ g :=
    contMDiff_fst.prodMk htime_smooth
  have hforward_mem (q : Circle × ↥T) : |(1 - f (d (g q)).val) - a| < eta := by
    rw [hvalue (g q)]
    change |(1 - (1 - (a + q.2.val))) - a| < eta
    have he : (1 - (1 - (a + q.2.val))) - a = q.2.val := by ring
    rw [he]
    exact abs_lt.mpr q.2.property
  let forward : Circle × ↥T → ↥U := fun q => ⟨(d (g q)).val, hforward_mem q⟩
  let lift : ↥U → OriginalTopstrip f bc := fun p => ⟨p.val, by
    change 1 - eps ≤ f p.val ∧ f p.val ≤ 1
    have hp : |(1 - f p.val) - a| < eta := p.property
    have hb := abs_lt.mp hp
    constructor <;> linarith [hb.1, hb.2]⟩
  have htime (r : OriginalTopstrip f bc) :
      (d.symm r).2.val = 1 - f r.val := by
    have hv : f r.val = 1 - (d.symm r).2.val :=
      (congrArg (fun r' : OriginalTopstrip f bc => f r'.val)
        (d.apply_symm_apply r)).symm.trans (hvalue (d.symm r))
    linarith only [hv]
  have hinverse_mem (p : ↥U) :
      -eta < (d.symm (lift p)).2.val - a ∧ (d.symm (lift p)).2.val - a < eta := by
    rw [htime (lift p)]
    exact abs_lt.mp p.property
  let inverse : ↥U → Circle × ↥T := fun p =>
    ((d.symm (lift p)).1, ⟨(d.symm (lift p)).2.val - a, hinverse_mem p⟩)
  have hleft : LeftInverse inverse forward := by
    intro q
    have hlift : lift (forward q) = d (g q) := by
      apply Subtype.ext
      rfl
    have hr : d.symm (lift (forward q)) = g q :=
      (congrArg (fun r : OriginalTopstrip f bc => d.symm r) hlift).trans
        (d.symm_apply_apply (g q))
    apply Prod.ext
    · change (d.symm (lift (forward q))).1 = q.1
      rw [hr]
    · apply Subtype.ext
      change (d.symm (lift (forward q))).2.val - a = q.2.val
      rw [hr]
      change (a + q.2.val) - a = q.2.val
      ring
  have hright : RightInverse inverse forward := by
    intro p
    have hg : g (inverse p) = d.symm (lift p) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change a + ((d.symm (lift p)).2.val - a) = (d.symm (lift p)).2.val
        ring
    apply Subtype.ext
    change (d (g (inverse p))).val = p.val
    rw [hg]
    exact congrArg (fun r : OriginalTopstrip f bc => r.val) (d.apply_symm_apply (lift p))
  have hforward_smooth : ContMDiff IC boundaryModel ∞ forward := by
    have hraw : ContMDiff IC boundaryModel ∞
        (fun q : Circle × ↥T => (d (g q)).val) := hambient.comp hg_smooth
    exact (ContMDiff.subtypeVal_comp_iff U forward).mp hraw
  have hlift_smooth : ContMDiff boundaryModel boundaryModel ∞ lift := by
    apply (nativeTopstrip_lift_contMDiff_iff_original f bc lift).mpr
    change ContMDiff boundaryModel boundaryModel ∞ (Subtype.val : ↥U → S.core.carrier)
    exact contMDiff_subtype_val
  have hdinverse : ContMDiff boundaryModel ICclosed ∞
      (fun p : ↥U => d.symm (lift p)) := d.symm.contMDiff.comp hlift_smooth
  have hfirst : ContMDiff boundaryModel (𝓡 1) ∞
      (fun p : ↥U => (d.symm (lift p)).1) := contMDiff_fst.comp hdinverse
  have hsecond : ContMDiff boundaryModel (𝓡∂ 1) ∞
      (fun p : ↥U => (d.symm (lift p)).2) := contMDiff_snd.comp hdinverse
  have hinverse_real : ContMDiff boundaryModel 𝓘(ℝ) ∞
      (fun p : ↥U => (d.symm (lift p)).2.val - a) :=
    (contMDiff_subtypeVal_Icc.comp hsecond).sub contMDiff_const
  have hinverse_time : ContMDiff boundaryModel 𝓘(ℝ) ∞
      (fun p : ↥U => (inverse p).2) := by
    apply (ContMDiff.subtypeVal_comp_iff T (fun p : ↥U => (inverse p).2)).mp
    exact hinverse_real
  have hinverse_smooth : ContMDiff boundaryModel IC ∞ inverse :=
    hfirst.prodMk hinverse_time
  let D : Diffeomorph IC boundaryModel (Circle × ↥T) ↥U ∞ :=
    { toEquiv :=
        { toFun := forward
          invFun := inverse
          left_inv := hleft
          right_inv := hright }
      contMDiff_toFun := hforward_smooth
      contMDiff_invFun := hinverse_smooth }
  refine ⟨D, ?_, ?_, ?_⟩
  · intro q
    change (d (g q)).val = curve f bc (qS q.1, a + q.2.val)
    exact hcurve (g q)
  · intro q
    change f (d (g q)).val = 1 - (a + q.2.val)
    exact hvalue (g q)
  · intro q
    change f (d (g q)).val ≤ 1 - a ↔ 0 ≤ q.2.val
    rw [hvalue (g q)]
    change 1 - (a + q.2.val) ≤ 1 - a ↔ 0 ≤ q.2.val
    constructor <;> intro h <;> linarith

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceTwoSidedCutCollar
