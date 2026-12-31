import KnotHolonomy.Geometry.SurfaceGenus
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open scoped Manifold ContDiff
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BoundaryReparametrizationTangent

private theorem circle_reparametrized_deriv
    (e : _root_.Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ _root_.Circle) (z : _root_.Circle)
    (F : _root_.Circle → Plane)
    (hF : MDifferentiableAt (𝓡 1) ordinaryModel F (e z)) :
    deriv (fun t : ℝ => F (e (z * _root_.Circle.exp t))) 0 =
      ((starRingEnd ℂ) (e z : ℂ) *
        deriv (fun t : ℝ => (e (z * _root_.Circle.exp t) : ℂ)) 0).im •
          deriv (fun t : ℝ => F (e z * _root_.Circle.exp t)) 0 := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let c : _root_.Circle → ℂ := Subtype.val
  have hC : MDifferentiable (𝓡 1) 𝓘(ℝ, ℂ) c :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)
  have hvelocity (q : _root_.Circle) (gamma : ℝ → _root_.Circle)
      (hbase : gamma 0 = q)
      (hgamma : MDifferentiableAt 𝓘(ℝ) (𝓡 1) gamma 0)
      (hFq : MDifferentiableAt (𝓡 1) ordinaryModel F q) :
      ∃ v : TangentSpace (𝓡 1) q,
        mvfderiv (𝓡 1) c q v = deriv (fun t : ℝ => (gamma t : ℂ)) 0 ∧
        mvfderiv (𝓡 1) F q v = deriv (fun t : ℝ => F (gamma t)) 0 := by
    subst q
    let u0 := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm (1 : ℝ)
    refine ⟨mfderiv 𝓘(ℝ) (𝓡 1) gamma 0 u0, ?_, ?_⟩
    · have hh := mvfderiv_comp_apply (0 : ℝ) (hC (gamma 0)) hgamma u0
      rw [mvfderiv_eq_fderiv] at hh
      change (fderiv ℝ (fun t : ℝ => (gamma t : ℂ)) 0)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) =
            mvfderiv (𝓡 1) c (gamma 0)
              (mfderiv 𝓘(ℝ) (𝓡 1) gamma 0 u0) at hh
      rw [ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] at hh
      exact hh.symm
    · have hh := mvfderiv_comp_apply (0 : ℝ) hFq hgamma u0
      rw [mvfderiv_eq_fderiv] at hh
      change (fderiv ℝ (fun t : ℝ => F (gamma t)) 0)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) =
            mvfderiv (𝓡 1) F (gamma 0)
              (mfderiv 𝓘(ℝ) (𝓡 1) gamma 0 u0) at hh
      rw [ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] at hh
      exact hh.symm
  let gamma0 : ℝ → _root_.Circle := fun t => e z * _root_.Circle.exp t
  let gamma1 : ℝ → _root_.Circle := fun t => e (z * _root_.Circle.exp t)
  have hgamma0 : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ gamma0 :=
    contMDiff_const.mul (contMDiff_circleExp (m := ∞))
  have hgamma1 : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ gamma1 :=
    e.contMDiff.comp (contMDiff_const.mul (contMDiff_circleExp (m := ∞)))
  obtain ⟨v0, hv0c, hv0F⟩ := hvelocity (e z) gamma0 (by simp [gamma0])
    (hgamma0.mdifferentiableAt (by simp)) hF
  obtain ⟨v1, hv1c, hv1F⟩ := hvelocity (e z) gamma1 (by simp [gamma1])
    (hgamma1.mdifferentiableAt (by simp)) hF
  let V : ℂ := deriv (fun t : ℝ => (gamma1 t : ℂ)) 0
  let a : ℝ := ((starRingEnd ℂ) (e z : ℂ) * V).im
  have horth : V ∈ (ℝ ∙ (e z : ℂ))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 1) (e z)]
    exact ⟨v1, hv1c⟩
  have hre : ((starRingEnd ℂ) (e z : ℂ) * V).re = 0 := by
    have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp horth
    simpa only [Complex.inner, mul_comm] using hi
  have hw : (starRingEnd ℂ) (e z : ℂ) * V = (a : ℂ) * Complex.I := by
    have hh := Complex.re_add_im ((starRingEnd ℂ) (e z : ℂ) * V)
    rw [hre, Complex.ofReal_zero, zero_add] at hh
    exact hh.symm
  have hqq : (e z : ℂ) * (starRingEnd ℂ) (e z : ℂ) = 1 := by
    simpa only [_root_.Circle.normSq_coe, Complex.ofReal_one] using Complex.mul_conj (e z : ℂ)
  have hfactor : V = a • ((e z : ℂ) * Complex.I) := by
    calc
      V = (e z : ℂ) * ((starRingEnd ℂ) (e z : ℂ) * V) := by
        rw [← mul_assoc, hqq, one_mul]
      _ = (e z : ℂ) * ((a : ℂ) * Complex.I) := by rw [hw]
      _ = a • ((e z : ℂ) * Complex.I) := by rw [Complex.real_smul]; ring
  have hcanonical : deriv (fun t : ℝ => (gamma0 t : ℂ)) 0 =
      (e z : ℂ) * Complex.I := by
    have hExp : HasDerivAt (fun t : ℝ => (_root_.Circle.exp t : ℂ)) Complex.I 0 := by
      simpa only [_root_.Circle.coe_exp, id_eq, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, Complex.ofReal_one, one_mul] using
        (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp
    simpa only [gamma0, _root_.Circle.coe_mul] using (hExp.const_mul (e z : ℂ)).deriv
  have hv : v1 = a • v0 := by
    apply injective_mvfderiv_subtypeVal_sphere (e z)
    change mvfderiv (𝓡 1) c (e z) v1 = mvfderiv (𝓡 1) c (e z) (a • v0)
    calc
      _ = V := hv1c
      _ = a • ((e z : ℂ) * Complex.I) := hfactor
      _ = a • mvfderiv (𝓡 1) c (e z) v0 := by rw [hv0c, hcanonical]
      _ = mvfderiv (𝓡 1) c (e z) (a • v0) :=
        ((mvfderiv (𝓡 1) c (e z)).map_smul a v0).symm
  change deriv (fun t : ℝ => F (gamma1 t)) 0 =
    a • deriv (fun t : ℝ => F (gamma0 t)) 0
  calc
    _ = mvfderiv (𝓡 1) F (e z) v1 := hv1F.symm
    _ = mvfderiv (𝓡 1) F (e z) (a • v0) := by rw [hv]
    _ = a • mvfderiv (𝓡 1) F (e z) v0 := (mvfderiv (𝓡 1) F (e z)).map_smul a v0
    _ = a • deriv (fun t : ℝ => F (gamma0 t)) 0 := by rw [hv0F]

/-- The actual original boundary clock chain rule in an original oriented chart. -/
theorem boundary_reparametrization_tangent
    (S : CompactOrientedSurface.{u})
    (e : _root_.Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ _root_.Circle) (z : _root_.Circle)
    (E : OpenPartialHomeomorph S.core.carrier HalfPlane)
    (hE : E ∈ S.core.orientation.charts)
    (hp : S.boundary.map (e z) ∈ E.source) :
    boundaryWrittenTangent E (fun w => S.boundary.map (e w)) z =
      ((starRingEnd ℂ) (e z : ℂ) *
        deriv (fun t : ℝ => (e (z * _root_.Circle.exp t) : ℂ)) 0).im •
          boundaryWrittenTangent E S.boundary.map (e z) := by
  let F : _root_.Circle → Plane := fun w => E.extend boundaryModel (S.boundary.map w)
  have hF : ContMDiffAt (𝓡 1) ordinaryModel ∞ F (e z) :=
    (E.contMDiffAt_extend (S.core.orientation.smooth hE) hp).comp (e z)
      S.boundary.map.contMDiff.contMDiffAt
  have hh := circle_reparametrized_deriv e z F (hF.mdifferentiableAt (by simp))
  simpa only [boundaryWrittenTangent, fderiv_apply_one_eq_deriv, F] using hh

end KnotHolonomy.ProofExecution20261021.Task0304BoundaryReparametrizationTangent
