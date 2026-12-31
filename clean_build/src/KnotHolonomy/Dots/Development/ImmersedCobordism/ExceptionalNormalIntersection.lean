import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalFiberTranslation
import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSphereOrientation

/-! # A unique actual negatively oriented transverse exceptional intersection

This computes an actual perturbed sphere and actual local tangent frames. It
makes no abstract Euler-class or global homological self-intersection assertion.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- Sum of the exceptional tangent and perturbed-sphere tangent in the actual south chart. -/
def exceptionalTangentSum (ε : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    (exceptionalPerturbationDifferential ε).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem exceptionalTangentSum_apply (ε : ℝ) (v : ℂ × ℂ) :
    exceptionalTangentSum ε v = (v.1 + v.2, ε • conj v.2) := by
  simp [exceptionalTangentSum, exceptionalPerturbationDifferential]

/-- An actual inverse calculation proves that the two tangent planes span the ambient tangent space. -/
theorem exceptionalTangentSum_bijective (ε : ℝ) (hε : ε ≠ 0) :
    Bijective (exceptionalTangentSum ε) := by
  have hc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  constructor
  · intro a b h
    rw [exceptionalTangentSum_apply, exceptionalTangentSum_apply] at h
    have h2 := congrArg Prod.snd h
    change (ε : ℂ) * conj a.2 = (ε : ℂ) * conj b.2 at h2
    have hab : a.2 = b.2 := Complex.conjCLE.injective (mul_left_cancel₀ hc h2)
    have h1 := congrArg Prod.fst h
    change a.1 + a.2 = b.1 + b.2 at h1
    rw [hab] at h1
    exact Prod.ext (add_right_cancel h1) hab
  · intro p
    refine ⟨(p.1 - conj (p.2 / (ε : ℂ)), conj (p.2 / (ε : ℂ))), ?_⟩
    rw [exceptionalTangentSum_apply]
    apply Prod.ext
    · change p.1 - conj (p.2 / (ε : ℂ)) + conj (p.2 / (ε : ℂ)) = p.1
      abel
    · change (ε : ℂ) * conj (conj (p.2 / (ε : ℂ))) = p.2
      rw [Complex.conj_conj]
      field_simp

/-- The displayed inverse makes the actual tangent-sum map a continuous linear equivalence. -/
def exceptionalTangentEquiv (ε : ℝ) (hε : ε ≠ 0) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  (LinearEquiv.ofBijective (exceptionalTangentSum ε).toLinearMap (exceptionalTangentSum_bijective ε hε)).toContinuousLinearEquiv

/-- The tangent-sum calculation uses the actual derivatives of both actual surface maps. -/
theorem exceptionalTangentSum_actual_derivatives (ε : ℝ) (v : ℂ × ℂ) :
    exceptionalTangentSum ε v =
      (fderiv ℝ (fun z => southBlowupChart (southExceptionalPatch z)) 0) v.1 +
      (fderiv ℝ (fun z => southBlowupChart (exceptionalPerturbation ε (southSphere z))) 0) v.2 := by
  rw [southExceptionalPatch_chart_fderiv, (exceptionalPerturbation_south_chart_hasFDerivAt ε).fderiv]
  rfl

/-- Surface-first, exceptional-second determinant in the fixed ordered chart basis. -/
theorem exceptionalPerturbation_frame_det (ε : ℝ) :
    surfaceExceptionalFrameDet (exceptionalPerturbationDifferential ε) (ContinuousLinearMap.inl ℝ ℂ ℂ) = -(ε ^ 2) := by
  simp [surfaceExceptionalFrameDet, ambientFrameDet, Module.Basis.det_apply, Module.Basis.toMatrix_apply,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ, complexFour_coordinates, exceptionalPerturbationDifferential,
    show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = (3 : Fin 4) from rfl]
  ring

/-- Reversing the two real two-dimensional surface frames gives the same negative sign. -/
theorem exceptionalPerturbation_frame_det_reversed (ε : ℝ) :
    surfaceExceptionalFrameDet (ContinuousLinearMap.inl ℝ ℂ ℂ) (exceptionalPerturbationDifferential ε) = -(ε ^ 2) := by
  simp [surfaceExceptionalFrameDet, ambientFrameDet, Module.Basis.det_apply, Module.Basis.toMatrix_apply,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ, complexFour_coordinates, exceptionalPerturbationDifferential]
  ring

theorem exceptionalPerturbation_actual_frame_det (ε : ℝ) :
    surfaceExceptionalFrameDet
      (fderiv ℝ (fun z => southBlowupChart (exceptionalPerturbation ε (southSphere z))) 0)
      (fderiv ℝ (fun z => southBlowupChart (southExceptionalPatch z)) 0) = -(ε ^ 2) := by
  rw [(exceptionalPerturbation_south_chart_hasFDerivAt ε).fderiv, southExceptionalPatch_chart_fderiv,
    exceptionalPerturbation_frame_det]

theorem exceptionalPerturbation_actual_frame_negative (ε : ℝ) (hε : ε ≠ 0) :
    surfaceExceptionalFrameDet
      (fderiv ℝ (fun z => southBlowupChart (exceptionalPerturbation ε (southSphere z))) 0)
      (fderiv ℝ (fun z => southBlowupChart (southExceptionalPatch z)) 0) < 0 := by
  rw [exceptionalPerturbation_actual_frame_det]
  exact neg_neg_of_pos (sq_pos_of_ne_zero hε)

/-- Both maps and their actual common point lie in the chart used for the derivative calculation. -/
theorem exceptionalPerturbation_south_source (ε : ℝ) (z : ℂ) :
    exceptionalPerturbation ε (southSphere z) ∈ southBlowupChart.source := southSphere_height_ne_one z

/-- Any strictly positive physical radius contains such a small embedded perturbation. -/
theorem exists_small_exceptional_perturbation (r : ℝ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧
      IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (exceptionalPerturbation ε) ∧
      (∀ s : BlowupSphere, ‖realBlowdown (exceptionalPerturbation ε s)‖ < r) ∧
      range (exceptionalPerturbation ε) ∩ exceptionalFiber = {exceptionalPoint (southSphere 0)} ∧
      Bijective (exceptionalTangentSum ε) ∧
      surfaceExceptionalFrameDet
        (fderiv ℝ (fun z => southBlowupChart (exceptionalPerturbation ε (southSphere z))) 0)
        (fderiv ℝ (fun z => southBlowupChart (southExceptionalPatch z)) 0) < 0 := by
  refine ⟨r / 2, by linarith, by linarith, exceptionalPerturbation_isSmoothEmbedding _, ?_,
    exceptionalPerturbation_inter_exceptional _ (by linarith),
    exceptionalTangentSum_bijective _ (by linarith),
    exceptionalPerturbation_actual_frame_negative _ (by linarith)⟩
  intro s
  have h := exceptionalPerturbation_radius_bound (r / 2) s
  rw [abs_of_pos (by linarith : 0 < r / 2)] at h
  linarith

end KnotHolonomy.Dots.Development.ImmersedCobordism
