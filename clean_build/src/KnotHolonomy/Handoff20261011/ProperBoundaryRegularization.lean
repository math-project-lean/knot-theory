import KnotHolonomy.Handoff20261011.ClassicalGenusComparison
import KnotHolonomy.Geometry.SurfaceBoundaryDefiningFunction
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Actual boundary-fixed radial regularization of broad proper surface maps

The global defining function is the existing finite partition-of-unity
construction on the actual unchanged compact surface. No collar, defining
function, desired transversality, or regularized embedding is an input.
The explicit family exp(-ε ρ) • e fixes the entire boundary, remains in the
closed ball, and has the exact sphere preimage for every ε ≥ 0.

The strict negative inward radius derivative for ε > 0 is proved from actual
one-sided properness and the generated defining function. This source does
not yet claim that a positive-ε map is an embedding: compact-domain C1
embedding stability for this family is a separate remaining obligation.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
universe u

namespace KnotHolonomy.Handoff20261011.ProperBoundaryRegularization
open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceGenus SurfaceBoundaryDefiningFunction
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison

abbrev E4 := KnotHolonomy.Dots.SharedGeometry.E4

/-- The actual globally smooth defining function supplied by the finite PoU. -/
def definer (S : CompactOrientedSurface.{u}) :
    C^∞⟮boundaryModel, S.core.carrier; 𝓘(ℝ), ℝ⟯ :=
  boundaryDefiningFunction (S := S.core.carrier)

theorem definer_nonneg (S : CompactOrientedSurface.{u}) (p : S.core.carrier) :
    0 ≤ definer S p := boundaryDefiningFunction_nonneg p

theorem definer_zero_iff (S : CompactOrientedSurface.{u}) (p : S.core.carrier) :
    definer S p = 0 ↔ boundaryModel.IsBoundaryPoint p :=
  boundaryDefiningFunction_zero_iff p

theorem definer_inward_pos (S : CompactOrientedSurface.{u})
    (p : S.core.carrier) (hb : boundaryModel.IsBoundaryPoint p) :
    0 < mvfderiv boundaryModel (definer S) p (chartTangent p normalVector) :=
  (boundaryDefiningFunction_boundary_differential hb).1

def radialFactor (S : CompactOrientedSurface.{u}) (ε : ℝ) (p : S.core.carrier) : ℝ :=
  Real.exp (-ε * definer S p)

def radialMap {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (ε : ℝ) : S.core.carrier → E4 :=
  fun p => radialFactor S ε p • w.map p

def radiusSquared {S : CompactOrientedSurface.{u}} (f : S.core.carrier → E4) :
    S.core.carrier → ℝ := fun p => ‖f p‖ ^ 2

theorem radialFactor_pos (S : CompactOrientedSurface.{u}) (ε : ℝ) (p : S.core.carrier) :
    0 < radialFactor S ε p := Real.exp_pos _

theorem radialFactor_le_one (S : CompactOrientedSurface.{u}) (ε : ℝ) (hε : 0 ≤ ε)
    (p : S.core.carrier) : radialFactor S ε p ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hε (definer_nonneg S p))

theorem radialFactor_contMDiff (S : CompactOrientedSurface.{u}) (ε : ℝ) :
    ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ (radialFactor S ε) :=
  Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (definer S).contMDiff)

theorem radialMap_contMDiff {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (ε : ℝ) :
    ContMDiff boundaryModel 𝓘(ℝ, E4) ∞ (radialMap w ε) :=
  (radialFactor_contMDiff S ε).smul w.smoothEmbedding.contMDiff

/-- Joint smoothness in the actual real parameter and unchanged source carrier. -/
theorem radialMap_joint_contMDiff {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) :
    ContMDiff (𝓘(ℝ, ℝ).prod boundaryModel) 𝓘(ℝ, E4) ∞
      (fun q : ℝ × S.core.carrier => radialMap w q.1 q.2) := by
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod boundaryModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × S.core.carrier => definer S q.2) :=
    (definer S).contMDiff.comp contMDiff_snd
  have hε : ContMDiff (𝓘(ℝ, ℝ).prod boundaryModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × S.core.carrier => -q.1) := contMDiff_fst.neg
  exact (Real.contDiff_exp.contMDiff.comp (hε.mul hρ)).smul
    (w.smoothEmbedding.contMDiff.comp contMDiff_snd)

theorem radiusSquared_contMDiff {S : CompactOrientedSurface.{u}}
    {f : S.core.carrier → E4} (hf : ContMDiff boundaryModel 𝓘(ℝ, E4) ∞ f) :
    ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ (radiusSquared f) :=
  (contDiff_norm_sq ℝ).contMDiff.comp hf

@[simp] theorem radialMap_zero {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) : radialMap w 0 = w.map := by
  funext p
  simp [radialMap, radialFactor]

theorem radialMap_boundary_value {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (ε : ℝ) (p : S.core.carrier)
    (hb : boundaryModel.IsBoundaryPoint p) : radialMap w ε p = w.map p := by
  simp [radialMap, radialFactor, (definer_zero_iff S p).mpr hb]

theorem radialMap_boundary_eq {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (ε : ℝ) (z : Circle) :
    radialMap w ε (S.boundary.map z) = KnotHolonomy.Dots.SharedGeometry.ambientKnot K z := by
  rw [radialMap_boundary_value w ε _ ?_, w.boundary_eq]
  change S.boundary.map z ∈ boundaryModel.boundary S.core.carrier
  rw [← S.boundary.wholeBoundary]
  exact ⟨z, rfl⟩

theorem radialMap_norm {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (ε : ℝ) (p : S.core.carrier) :
    ‖radialMap w ε p‖ = radialFactor S ε p * ‖w.map p‖ := by
  simp [radialMap, norm_smul, Real.norm_of_nonneg (radialFactor_pos S ε p).le]

theorem radialMap_norm_le_original {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (ε : ℝ) (hε : 0 ≤ ε) (p : S.core.carrier) :
    ‖radialMap w ε p‖ ≤ ‖w.map p‖ := by
  rw [radialMap_norm]
  simpa using mul_le_mul_of_nonneg_right (radialFactor_le_one S ε hε p) (norm_nonneg _)

theorem radialMap_closedBall {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (ε : ℝ) (hε : 0 ≤ ε) (p : S.core.carrier) :
    ‖radialMap w ε p‖ ≤ 1 :=
  (radialMap_norm_le_original w ε hε p).trans (w.closedBall p)

theorem radialMap_interior_mem {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (ε : ℝ) (hε : 0 ≤ ε)
    (p : S.core.carrier) (hp : boundaryModel.IsInteriorPoint p) :
    ‖radialMap w ε p‖ < 1 :=
  (radialMap_norm_le_original w ε hε p).trans_lt (w.interior_mem p hp)

theorem radialMap_spherePreimage {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (ε : ℝ) (hε : 0 ≤ ε) :
    {p | ‖radialMap w ε p‖ = 1} = boundaryModel.boundary S.core.carrier := by
  ext p
  constructor
  · intro hp
    apply (boundaryModel.isBoundaryPoint_iff_not_isInteriorPoint p).mpr
    intro hi
    exact (ne_of_lt (radialMap_interior_mem w ε hε p hi)) hp
  · intro hb
    change ‖radialMap w ε p‖ = 1
    rw [radialMap_boundary_value w ε p hb]
    exact w.boundary_mem p hb

/-- The old actual proper map has a nonpositive one-sided inward radius derivative.
This uses the real positive tangent cone, and does not assert old neatness. -/
theorem original_radius_inward_nonpos {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (p : S.core.carrier)
    (hb : boundaryModel.IsBoundaryPoint p) :
    mvfderiv boundaryModel (radiusSquared w.map) p (chartTangent p normalVector) ≤ 0 := by
  let x : Plane := extChartAt boundaryModel p p
  let F : Plane → ℝ := writtenInExtChartAt boundaryModel 𝓘(ℝ, ℝ) p (radiusSquared w.map)
  have hx : x 0 = 0 :=
    (chartNormal_zero_iff p (mem_chart_source HalfPlane p)).mpr hb
  have hbase : F x = 1 := by
    change (extChartAt 𝓘(ℝ, ℝ) (radiusSquared w.map p))
      (radiusSquared w.map ((extChartAt boundaryModel p).symm (extChartAt boundaryModel p p))) = 1
    rw [extChartAt_model_space_eq_id]
    change radiusSquared w.map ((extChartAt boundaryModel p).symm (extChartAt boundaryModel p p)) = 1
    rw [preferredChart_inverse_at_base]
    simp only [radiusSquared, w.boundary_mem p hb, one_pow]
  have hmax : IsLocalMaxOn F (range boundaryModel) x := by
    filter_upwards with y
    rw [hbase]
    change ‖w.map ((extChartAt boundaryModel p).symm y)‖ ^ 2 ≤ 1
    nlinarith [w.closedBall ((extChartAt boundaryModel p).symm y),
      norm_nonneg (w.map ((extChartAt boundaryModel p).symm y))]
  have hnormal := hmax.fderivWithin_nonpos
    (mem_posTangentConeAt_halfPlane self_mem_nhdsWithin hx (by simp : 0 ≤ normalVector 0))
  have hd := ((radiusSquared_contMDiff w.smoothEmbedding.contMDiff).contMDiffAt (x := p)).mdifferentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  rw [hd.mvfderiv]
  rw [chartTangent, mfderivWithin_range_extChartAt_symm]
  exact hnormal

/-- Scalar chain rule in the actual native source tangent, with real target coordinates. -/
theorem mvfderiv_exp_apply {S : CompactOrientedSurface.{u}} {f : S.core.carrier → ℝ}
    (p : S.core.carrier) (hf : MDifferentiableAt boundaryModel 𝓘(ℝ, ℝ) f p)
    (v : TangentSpace boundaryModel p) :
    mvfderiv boundaryModel (Real.exp ∘ f) p v =
      Real.exp (f p) * mvfderiv boundaryModel f p v := by
  rw [mvfderiv_comp_apply p
    (Real.contDiff_exp.contMDiff.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)) hf,
    mvfderiv_eq_fderiv, (Real.hasDerivAt_exp (f p)).hasFDerivAt.fderiv]
  simp [mvfderiv, ContinuousLinearMap.comp_apply, mul_comm]

theorem radialMap_radiusSquared_formula {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (ε : ℝ) :
    radiusSquared (radialMap w ε) =
      fun p => Real.exp (-2 * ε * definer S p) * radiusSquared w.map p := by
  funext p
  rw [radiusSquared, radialMap_norm, mul_pow]
  have he : (Real.exp (-ε * definer S p)) ^ 2 = Real.exp (-2 * ε * definer S p) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [radialFactor, he]
  rfl

/-- The actual new covector equals the old radius covector minus 2ε dρ at the boundary. -/
theorem radialMap_boundary_radius_derivative {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (ε : ℝ) (p : S.core.carrier)
    (hb : boundaryModel.IsBoundaryPoint p) (v : TangentSpace boundaryModel p) :
    mvfderiv boundaryModel (radiusSquared (radialMap w ε)) p v =
      mvfderiv boundaryModel (radiusSquared w.map) p v -
        2 * ε * mvfderiv boundaryModel (definer S) p v := by
  let g : S.core.carrier → ℝ := fun q => -2 * ε * definer S q
  have hρ := ((definer S).contMDiff p).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hc : MDifferentiableAt boundaryModel 𝓘(ℝ, ℝ) (fun _ : S.core.carrier => -2 * ε) p :=
    mdifferentiableAt_const
  have hg : MDifferentiableAt boundaryModel 𝓘(ℝ, ℝ) g p := hc.mul hρ
  have hq := ((radiusSquared_contMDiff w.smoothEmbedding.contMDiff).contMDiffAt (x := p)).mdifferentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hexp := Real.contDiff_exp.contMDiff.contMDiffAt.mdifferentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0) |>.comp p hg
  rw [radialMap_radiusSquared_formula]
  change mvfderiv boundaryModel ((Real.exp ∘ g) * radiusSquared w.map) p v = _
  rw [mvfderiv_mul hexp hq]
  simp only [add_apply, smul_apply,
    smul_eq_mul, mvfderiv_exp_apply p hg v, Function.comp_apply]
  have hgv : mvfderiv boundaryModel g p v =
      -2 * ε * mvfderiv boundaryModel (definer S) p v := by
    change mvfderiv boundaryModel ((fun _ : S.core.carrier => -2 * ε) * (definer S : S.core.carrier → ℝ)) p v = _
    rw [mvfderiv_mul hc hρ, mvfderiv_const]
    simp
  rw [hgv]
  simp [g, (definer_zero_iff S p).mpr hb, radiusSquared, w.boundary_mem p hb]
  ring

/-- Every positive parameter gives strict inward transversality of the actual map. -/
theorem radialMap_inward_radius_neg {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (ε : ℝ) (hε : 0 < ε)
    (p : S.core.carrier) (hb : boundaryModel.IsBoundaryPoint p) :
    mvfderiv boundaryModel (radiusSquared (radialMap w ε)) p (chartTangent p normalVector) < 0 := by
  rw [radialMap_boundary_radius_derivative w ε p hb]
  have ho := original_radius_inward_nonpos w p hb
  have hρ := definer_inward_pos S p hb
  nlinarith

theorem radialMap_boundary_mfderiv_ne_zero {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) (ε : ℝ) (hε : 0 < ε)
    (p : S.core.carrier) (hb : boundaryModel.IsBoundaryPoint p) :
    mfderiv boundaryModel 𝓘(ℝ, ℝ) (radiusSquared (radialMap w ε)) p ≠ 0 := by
  intro hz
  have hn := radialMap_inward_radius_neg w ε hε p hb
  simp [mvfderiv, hz] at hn

end KnotHolonomy.Handoff20261011.ProperBoundaryRegularization
