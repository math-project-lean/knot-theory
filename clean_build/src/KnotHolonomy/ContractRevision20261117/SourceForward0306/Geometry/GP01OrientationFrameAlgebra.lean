import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01ActualAttachmentParameterOrientation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local instance : Fact (Module.finrank ℝ V4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩

/-- On the full unit sphere (including both knot/divisor loci) choose an
outward-first positive orthogonal frame for testing the ordinary orientation. -/
theorem physicalSphere_exists_positiveFrame (p : S3) :
    ∃ v : Fin 3 → V3, 0 < physicalFourVolume
      (Fin.cons (p : V4) (fun j => sphereAmbientTangent p (v j))) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let f := sphereAmbientTangent p
  let w : Fin 3 → V4 := f ∘ b
  have hf : Function.Injective f := mfderiv_coe_sphere_injective (n := 3) p
  have hw : LinearIndependent ℝ w := b.linearIndependent.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr hf)
  have hspan : Submodule.span ℝ (range w) ≤ (ℝ ∙ (p : V4))ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [← range_mfderiv_coe_sphere (n := 3) p]
    exact ⟨b i,rfl⟩
  have hp : ‖(p : V4)‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  have hn : (p : V4) ∉ Submodule.span ℝ (range w) := by
    intro h
    have hzero := (Submodule.mem_orthogonal _ _).mp (hspan h) _ (Submodule.mem_span_singleton_self (p : V4))
    rw [real_inner_self_eq_norm_sq,hp] at hzero
    norm_num at hzero
  let u : Fin 4 → V4 := Fin.cons (p : V4) w
  have hu : LinearIndependent ℝ u := hw.finCons hn
  let e := basisOfLinearIndependentOfCardEqFinrank hu (by simp [KnotHolonomy.Dots.SharedGeometry.E4])
  have he : (e : Fin 4 → V4) = u := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hstd : physicalFourVolume (fun i => EuclideanSpace.single (i : Fin 4) (1 : ℝ)) = 1 := by
    rw [physicalFourVolume_apply]
    have H : (fun i j : Fin 4 => (EuclideanSpace.single j (1 : ℝ)).ofLp i) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j
      by_cases h : i = j
      · subst j; simp [Matrix.one_apply]
      · simp [Matrix.one_apply,EuclideanSpace.single_apply,h,Ne.symm h]
    rw [H, Matrix.det_one]
  have hvol : physicalFourVolume u ≠ 0 := by
    intro hz
    have H := physicalFourVolume.toAlternatingMap.eq_smul_basis_det e
    rw [he] at H
    change physicalFourVolume.toAlternatingMap u = 0 at hz
    rw [hz,zero_smul] at H
    have K := congrArg (fun A => A (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ))) H
    change physicalFourVolume (fun i => EuclideanSpace.single (i : Fin 4) (1 : ℝ)) = 0 at K
    rw [hstd] at K
    exact one_ne_zero K
  by_cases h : 0 < physicalFourVolume u
  · exact ⟨b,h⟩
  · refine ⟨fun i => -b i,?_⟩
    have hneg : physicalFourVolume u < 0 := lt_of_le_of_ne (le_of_not_gt h) hvol
    have Hv := physicalFourVolume_radial_spatial_smul (p : V4) w 1 (-1)
    change 0 < physicalFourVolume (Fin.cons (p : V4) (fun i => f (- b i)))
    simp only [map_neg]
    change 0 < physicalFourVolume (Fin.cons (p : V4) (fun i => -w i))
    simp only [one_smul,neg_one_smul,one_mul] at Hv
    rw [Hv]
    change 0 < (-1 : ℝ) ^ 3 * physicalFourVolume u
    norm_num
    exact hneg

/-- Two pullback top forms giving the same nonzero sign on one full frame
give the same positive orientation on every frame, with a positive ratio. -/
theorem topForms_ratio_of_same_basis_sign {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (A B : E [⋀^Fin 4]→L[ℝ] ℝ)
    (v : Fin 4 → E) (hv : LinearIndependent ℝ v) (hAB : 0 < A v * B v) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 4 → E, A w = c * B w := by
  let b := basisOfLinearIndependentOfCardEqFinrank hv (by simp [hdim])
  have hb : (b : Fin 4 → E) = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hform (F : E [⋀^Fin 4]→L[ℝ] ℝ) (w : Fin 4 → E) : F w = F v * b.det w := by
    have H := F.toAlternatingMap.eq_smul_basis_det b
    have He := congrArg (fun L => L w) H
    change F.toAlternatingMap w = F.toAlternatingMap v * b.det w
    simpa only [AlternatingMap.smul_apply,smul_eq_mul,hb] using He
  have hB : B v ≠ 0 := by intro hz; rw [hz,mul_zero] at hAB; exact (lt_irrefl _) hAB
  refine ⟨A v / B v,?_,?_⟩
  · rcases mul_pos_iff.mp hAB with h | h
    · exact div_pos h.1 h.2
    · exact div_pos_of_neg_of_neg h.1 h.2
  · intro w
    rw [hform A w,hform B w,←mul_assoc,div_mul_cancel₀ _ hB]

#print axioms physicalSphere_exists_positiveFrame
#print axioms topForms_ratio_of_same_basis_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
