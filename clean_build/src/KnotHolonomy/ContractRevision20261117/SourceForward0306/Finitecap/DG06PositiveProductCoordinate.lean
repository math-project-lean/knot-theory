import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG06FactorStarsInOrientationWindows
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11SignedNormalizedStar
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC03
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem product_star_in_eight {Y : Type*} (D : (E × E) ≃L[ℝ] Coord 8)
    (A B : Set Y) (f g : Y → E) (a : StarConvex ℝ 0 (f '' A)) (b : StarConvex ℝ 0 (g '' B)) :
    StarConvex ℝ 0 ((fun z : Y × Y => D (f z.1,g z.2)) '' (A ×ˢ B)) := by
  intro z hz α β hα hβ hab
  obtain ⟨w,hw,rfl⟩ := hz
  obtain ⟨u,hu,eu⟩ := a (mem_image_of_mem f hw.1) hα hβ hab
  obtain ⟨v,hv,ev⟩ := b (mem_image_of_mem g hw.2) hα hβ hab
  refine ⟨(u,v),⟨hu,hv⟩,?_⟩
  change D (f u,g v) = _
  rw [eu,ev]
  simp only [smul_zero,zero_add]
  change D (β • (f w.1,g w.2)) = _
  rw [map_smul]
theorem positive_product_jacobian [Nontrivial E] (f g : E → E) (u v : E) (s t : ℝ)
    (a : 0 < (fderiv ℝ f u).det * s) (b : 0 < (fderiv ℝ g v).det * t) :
    0 < (fderiv ℝ (Prod.map f g) (u,v)).det * (s*t) := by
  have df : DifferentiableAt ℝ f u := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at a
    simp [ContinuousLinearMap.det,zero_pow (Module.finrank_pos (R:=ℝ) (M:=E)).ne'] at a
  have dg : DifferentiableAt ℝ g v := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at b
    simp [ContinuousLinearMap.det,zero_pow (Module.finrank_pos (R:=ℝ) (M:=E)).ne'] at b
  have h := (HasFDerivAt.prodMap (u,v) df.hasFDerivAt dg.hasFDerivAt).fderiv
  rw [h]
  change 0 < LinearMap.det ((fderiv ℝ f u).toLinearMap.prodMap (fderiv ℝ g v).toLinearMap) * _
  rw [LinearMap.det_prodMap]
  change 0 < (fderiv ℝ f u).det * (fderiv ℝ g v).det * (s*t)
  nlinarith [mul_pos a b]
#print axioms product_star_in_eight
#print axioms positive_product_jacobian
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
