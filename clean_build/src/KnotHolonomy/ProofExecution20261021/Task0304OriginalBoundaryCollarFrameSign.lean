import KnotHolonomy.ProofExecution20261021.Task0304CircleDiffeomorphAngularSign
import KnotHolonomy.ProofExecution20261021.Task0304BoundaryReparametrizationTangent
import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition
import KnotHolonomy.Geometry.SurfaceOuterCollarField
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

noncomputable section
open scoped Manifold ContDiff Topology
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalBoundaryCollarFrameSign

private theorem original_boundary_tangent_normal_zero
    (S : CompactOrientedSurface.{u}) (q : _root_.Circle)
    (E : OpenPartialHomeomorph S.core.carrier HalfPlane)
    (hE : E ∈ S.core.orientation.charts)
    (hp : S.boundary.map q ∈ E.source) :
    boundaryWrittenTangent E S.boundary.map q 0 = 0 := by
  let gamma : ℝ → S.core.carrier := fun t => S.boundary.map (q * _root_.Circle.exp t)
  have hgamma : ContMDiff 𝓘(ℝ) boundaryModel ∞ gamma :=
    S.boundary.map.contMDiff.comp
      (contMDiff_const.mul (contMDiff_circleExp (m := ∞)))
  have hsource0 : gamma 0 ∈ E.source := by
    simpa only [gamma, _root_.Circle.exp_zero, mul_one] using hp
  have hsource : ∀ᶠ t in 𝓝 (0 : ℝ), gamma t ∈ E.source :=
    hgamma.continuous.continuousAt.eventually (E.open_source.mem_nhds hsource0)
  let G : ℝ → Plane := fun t => E.extend boundaryModel (gamma t)
  have hzero : (fun t : ℝ => G t 0) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    exact hsource.mono fun t ht => by
      have hb : boundaryModel.IsBoundaryPoint (gamma t) := by
        change gamma t ∈ boundaryModel.boundary S.core.carrier
        rw [← S.boundary.wholeBoundary]
        exact ⟨q * _root_.Circle.exp t, rfl⟩
      exact (maximalChart_boundary_iff E (S.core.orientation.smooth hE) ht).mp hb
  have hG : ContDiffAt ℝ ∞ G 0 :=
    ((E.contMDiffAt_extend (S.core.orientation.smooth hE) hsource0).comp (0 : ℝ)
      hgamma.contMDiffAt).contDiffAt
  have hproj : HasDerivAt (fun t : ℝ => G t 0) ((deriv G 0) 0) 0 :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hG.differentiableAt (by simp)).hasDerivAt
  have hzeroDeriv : deriv (fun t : ℝ => G t 0) 0 = 0 := by
    simpa only [deriv_const] using hzero.deriv_eq
  have hnormal : (deriv G 0) 0 = 0 := hproj.deriv.symm.trans hzeroDeriv
  simpa only [boundaryWrittenTangent, fderiv_apply_one_eq_deriv, G, gamma] using hnormal

/-- A single global phase makes the actual angle--inward boundary frame positive.
The original surface, boundary clock and normalized native field are retained. -/
theorem original_boundary_collar_frame_sign
    (S : CompactOrientedSurface.{u})
    (e : _root_.Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ _root_.Circle) :
    ∃ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) ∧
      ∀ (z : _root_.Circle) (E : OpenPartialHomeomorph S.core.carrier HalfPlane),
        E ∈ S.core.orientation.charts → S.boundary.map (e z) ∈ E.source →
        let p := S.boundary.map (e z)
        let f := SurfaceRelativeMorse.initialRelativeFunction (S := S.core.carrier)
        let bc := SurfaceNativeDiskRecognition.core_boundary_conditions S.core
        let nu := mvfderiv boundaryModel (E.extend boundaryModel) p
          (SurfaceOuterCollarField.normalizedInwardField f bc p)
        let bt := boundaryWrittenTangent E (fun w => S.boundary.map (e w)) z
        0 < epsilon * LinearMap.det
          ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight bt +
            (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight nu).toLinearMap := by
  let a : _root_.Circle → ℝ := fun z =>
    ((starRingEnd ℂ) (e z : ℂ) *
      deriv (fun t : ℝ => (e (z * _root_.Circle.exp t) : ℂ)) 0).im
  have hphase : ∃ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) ∧
      ∀ z : _root_.Circle, 0 < epsilon * a z := by
    rcases Task0304CircleDiffeomorphAngularSign.circle_diffeomorph_global_angular_sign e with
      hpos | hneg
    · refine ⟨1, Or.inl rfl, ?_⟩
      intro z
      simpa only [one_mul] using hpos z
    · refine ⟨-1, Or.inr rfl, ?_⟩
      intro z
      simpa only [neg_one_mul] using (neg_pos.mpr (hneg z))
  obtain ⟨epsilon, hepsilon, hphase⟩ := hphase
  refine ⟨epsilon, hepsilon, ?_⟩
  intro z E hE hp
  let p := S.boundary.map (e z)
  let f := SurfaceRelativeMorse.initialRelativeFunction (S := S.core.carrier)
  let bc := SurfaceNativeDiskRecognition.core_boundary_conditions S.core
  let nu : Plane := mvfderiv boundaryModel (E.extend boundaryModel) p
    (SurfaceOuterCollarField.normalizedInwardField f bc p)
  let b : Plane := boundaryWrittenTangent E S.boundary.map (e z)
  let bt : Plane := boundaryWrittenTangent E (fun w => S.boundary.map (e w)) z
  let L : Plane →L[ℝ] Plane :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight bt +
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight nu
  change 0 < epsilon * LinearMap.det L.toLinearMap
  have hb : boundaryModel.IsBoundaryPoint p := by
    change p ∈ boundaryModel.boundary S.core.carrier
    rw [← S.boundary.wholeBoundary]
    exact ⟨e z, rfl⟩
  have hnu : 0 < nu 0 :=
    SurfaceOuterCollarField.normalizedInwardField_chart_normal_pos f bc E
      (S.core.orientation.smooth hE) hp hb
  have hbzero : b 0 = 0 := original_boundary_tangent_normal_zero S (e z) E hE hp
  have hchain : bt = a z • b :=
    Task0304BoundaryReparametrizationTangent.boundary_reparametrization_tangent S e z E hE hp
  have hOutN : outwardFirstFrame E S.boundary.map (e z) normalVector = -normalVector := by
    change normalVector 0 • (-normalVector) + normalVector 1 • b = -normalVector
    simp only [normalVector_apply_zero, normalVector_apply_one, one_smul, zero_smul, add_zero]
  have hOutT : outwardFirstFrame E S.boundary.map (e z) tangentVector = b := by
    change tangentVector 0 • (-normalVector) + tangentVector 1 • b = b
    simp only [tangentVector_apply_zero, tangentVector_apply_one, zero_smul, one_smul, zero_add]
  have hbneg : 0 < -b 1 := by
    have hh := S.boundary.outwardFirst (e z) E hE hp
    rw [det_eq_coordinate_formula, hOutN, hOutT] at hh
    change 0 < -(normalVector 0) * b 1 - b 0 * -(normalVector 1) at hh
    simpa only [normalVector_apply_zero, normalVector_apply_one, neg_one_mul,
      neg_zero, mul_zero, sub_zero] using hh
  have hLN : L normalVector = bt := by
    change normalVector 0 • bt + normalVector 1 • nu = bt
    simp only [normalVector_apply_zero, normalVector_apply_one, one_smul, zero_smul, add_zero]
  have hLT : L tangentVector = nu := by
    change tangentVector 0 • bt + tangentVector 1 • nu = nu
    simp only [tangentVector_apply_zero, tangentVector_apply_one, zero_smul, one_smul, zero_add]
  have hdet : epsilon * LinearMap.det L.toLinearMap =
      ((epsilon * a z) * (-b 1)) * nu 0 := by
    rw [det_eq_coordinate_formula, hLN, hLT, hchain]
    change epsilon * ((a z * b 0) * nu 1 - nu 0 * (a z * b 1)) =
      ((epsilon * a z) * (-b 1)) * nu 0
    rw [hbzero]
    ring
  rw [hdet]
  exact mul_pos (mul_pos (hphase z) hbneg) hnu

end KnotHolonomy.ProofExecution20261021.Task0304OriginalBoundaryCollarFrameSign
