import KnotHolonomy.Family.KnotTubeOrientation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Actual zero-section inverse normal differential

The inverse is the existing actual tubular homeomorphism. Its normal differential
is computed from the proved orthonormal frame, and the actual ambient determinant
is compared with the literal two-dimensional normal-coordinate determinant.
This file supplies no winding or peripheral group identification as an input.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Family.KnotTubeInverseNormalDifferential
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotNormalFrame KnotNormalTwoFrame KnotNormalOrientation
open KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Actual normal coordinates obtained from the existing tube inverse. -/
def normalInverse (K : Representative) (y : S3) : E2 :=
  ((tubularHomeomorph K).symm y).2

/-- Orthogonal projection onto the two actual normal-frame coordinates. -/
def normalProjection (K : Representative) (s : Circle) : E4 →L[ℝ] E2 :=
  (normalDirectionsCLM K s).adjoint

private theorem inner_two (u v : E2) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  ring

@[simp] theorem normalProjection_zero_coordinate (K : Representative) (s : Circle) (v : E4) :
    normalProjection K s v 0 = ⟪unitNormal K s, v⟫_ℝ := by
  have h := ContinuousLinearMap.adjoint_inner_left (normalDirectionsCLM K s) normalBasisZero v
  simpa [normalProjection, inner_two, normalBasisZero, normalDirectionsCLM, real_inner_comm] using h

@[simp] theorem normalProjection_one_coordinate (K : Representative) (s : Circle) (v : E4) :
    normalProjection K s v 1 = ⟪secondNormal K s, v⟫_ℝ := by
  have h := ContinuousLinearMap.adjoint_inner_left (normalDirectionsCLM K s) normalBasisOne v
  simpa [normalProjection, inner_two, normalBasisOne, normalDirectionsCLM, real_inner_comm] using h

@[simp] theorem normalProjection_normalDirections (K : Representative) (s : Circle) (v : E2) :
    normalProjection K s (normalDirections K s v) = v := by
  apply ext_inner_right ℝ
  intro w
  rw [normalProjection, ContinuousLinearMap.adjoint_inner_left]
  exact normalDirectionsCLM_inner K s v w

@[simp] theorem normalProjection_angularTangent (K : Representative) (s : Circle) :
    normalProjection K s (angularTangent K s) = 0 := by
  ext i
  fin_cases i <;> simp [real_inner_comm, unitNormal_inner_tangent]

/-- The actual forward tube differential recovers the literal normal source component. -/
theorem normalProjection_ambientTube_zero (K : Representative) (s : Circle)
    (w : TangentSpace sourceModel (s, (0 : E2))) :
    normalProjection K s (mvfderiv sourceModel (ambientTube K) (s, (0 : E2)) w) = w.2 := by
  rw [ambientTube_mvfderiv_zero]
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one
    (by change Module.finrank ℝ E1 = 1; simp [E1])
    (DiagramReparametrization.angularDirection_ne_zero s) w.1
  rw [← ha, map_smul, ← angularTangent_eq_mvfderiv, map_add, map_smul]
  simp only [normalProjection_angularTangent, smul_zero, zero_add, normalProjection_normalDirections]

@[simp] theorem normalInverse_tube_zero (K : Representative) (s : Circle) :
    normalInverse K (tubeMap K (s, (0 : E2))) = 0 := by
  have hx : (s, (0 : E2)) ∈ (tubularHomeomorph K).source := by
    change ‖(0 : E2)‖ < tubeRadius K
    simpa using tubeRadius_pos K
  exact congrArg Prod.snd ((tubularHomeomorph K).left_inv hx)

/-- Actual smoothness of the actual inverse normal coordinates on the actual open tube. -/
theorem normalInverse_contMDiffOn (K : Representative) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, E2) ∞ (normalInverse K) (tubularHomeomorph K).target :=
  contMDiff_snd.comp_contMDiffOn (tubularHomeomorph_contMDiffOn_symm K)

/-- The inverse differential is the normal projection of the actual sphere ambient differential. -/
theorem normalInverse_mvfderiv_zero (K : Representative) (s : Circle)
    (v : TangentSpace (𝓡 3) (tubeMap K (s, (0 : E2)))) :
    mvfderiv (𝓡 3) (normalInverse K) (tubeMap K (s, (0 : E2))) v =
      normalProjection K s
        (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (tubeMap K (s, (0 : E2))) v) := by
  let H := tubularHomeomorph K
  have hx : (s, (0 : E2)) ∈ H.source := by
    change ‖(0 : E2)‖ < tubeRadius K
    simpa using tubeRadius_pos K
  have hH : H.MDifferentiable sourceModel (𝓡 3) :=
    ⟨(tubeMap_contMDiff K).contMDiffOn.mdifferentiableOn (by simp),
      (tubularHomeomorph_contMDiffOn_symm K).mdifferentiableOn (by simp)⟩
  obtain ⟨w, rfl⟩ := (tubeMap_mfderiv_zero_bijective K s).surjective v
  have hi := hH.symm_comp_deriv hx
  have hnormal : mvfderiv (𝓡 3) (normalInverse K) (tubeMap K (s, (0 : E2)))
      (mfderiv sourceModel (𝓡 3) (tubeMap K) (s, (0 : E2)) w) = w.2 := by
    change (mfderiv (𝓡 3) 𝓘(ℝ, E2) (Prod.snd ∘ H.symm) (H (s, (0 : E2))))
      (mfderiv sourceModel (𝓡 3) H (s, (0 : E2)) w) = w.2
    rw [mfderiv_comp _ mdifferentiableAt_snd (hH.mdifferentiableAt_symm (H.map_source hx)),
      mfderiv_snd]
    change (mfderiv (𝓡 3) sourceModel H.symm (H (s, (0 : E2)))
      (mfderiv sourceModel (𝓡 3) H (s, (0 : E2)) w)).2 = w.2
    exact congrArg Prod.snd (congrArg (fun L => L w) hi)
  rw [hnormal]
  have ha := mvfderiv_comp (s, (0 : E2))
    ((contMDiff_coe_sphere (m := ∞) (tubeMap K (s, 0))).mdifferentiableAt (by simp))
    ((tubeMap_contMDiff K (s, 0)).mdifferentiableAt (by simp))
  have hav := congrArg (fun L => L w) ha
  change mvfderiv sourceModel (ambientTube K) (s, (0 : E2)) w =
    mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (tubeMap K (s, (0 : E2)))
      (mfderiv sourceModel (𝓡 3) (tubeMap K) (s, (0 : E2)) w) at hav
  exact (normalProjection_ambientTube_zero K s w).symm.trans
    (congrArg (normalProjection K s) hav)

/-- Actual inverse-normal differentiation after any actual smooth disk through the zero section. -/
theorem normalInverse_comp_fderiv (K : Representative) (s : Circle) (f : ℂ → S3)
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f 0)
    (hzero : f 0 = tubeMap K (s, (0 : E2))) :
    fderiv ℝ (normalInverse K ∘ f) 0 =
      (normalProjection K s).comp (fderiv ℝ ((Subtype.val : S3 → E4) ∘ f) 0) := by
  have hx : (s, (0 : E2)) ∈ (tubularHomeomorph K).source := by
    change ‖(0 : E2)‖ < tubeRadius K
    simpa using tubeRadius_pos K
  have hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E2) (normalInverse K)
      (tubeMap K (s, (0 : E2))) :=
    ((normalInverse_contMDiffOn K).contMDiffAt
      ((tubularHomeomorph K).open_target.mem_nhds
        ((tubularHomeomorph K).map_source hx))).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4)
      (tubeMap K (s, (0 : E2))) :=
    (contMDiff_coe_sphere (m := ∞) _).mdifferentiableAt (by simp)
  ext v
  have hn := mvfderiv_comp_apply_of_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℂ)) 0
    hi (hf.mdifferentiableAt (by simp)) hzero v
  have ha := mvfderiv_comp_apply_of_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℂ)) 0
    hs (hf.mdifferentiableAt (by simp)) hzero v
  rw [mvfderiv_eq_fderiv] at hn ha
  change fderiv ℝ (normalInverse K ∘ f) 0 v =
    mvfderiv (𝓡 3) (normalInverse K) (tubeMap K (s, (0 : E2)))
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f 0 v) at hn
  change fderiv ℝ ((Subtype.val : S3 → E4) ∘ f) 0 v =
    mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (tubeMap K (s, (0 : E2)))
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f 0 v) at ha
  rw [hn, normalInverse_mvfderiv_zero, ← ha]
  rfl
/-- The actual two normal-coordinate columns of two ambient disk directions. -/
def normalMinor (K : Representative) (s : Circle) (y z : E4) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![normalProjection K s y 0, normalProjection K s z 0;
     normalProjection K s y 1, normalProjection K s z 1]

private theorem unitTangent_normalMinor_det (K : Representative) (s : Circle) (y z : E4) :
    (rowFrame (ambientPosition K s) (unitTangent K s) y z).det = (normalMinor K s y z).det := by
  let F := rowFrame (ambientPosition K s) (unitTangent K s) (unitNormal K s) (secondNormal K s)
  let M := rowFrame (ambientPosition K s) (unitTangent K s) y z
  let C : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       ⟪ambientPosition K s, y⟫_ℝ, ⟪unitTangent K s, y⟫_ℝ,
         ⟪unitNormal K s, y⟫_ℝ, ⟪secondNormal K s, y⟫_ℝ;
       ⟪ambientPosition K s, z⟫_ℝ, ⟪unitTangent K s, z⟫_ℝ,
         ⟪unitNormal K s, z⟫_ℝ, ⟪secondNormal K s, z⟫_ℝ]
  have hentry (i j : Fin 4) : (M * F.transpose) i j =
      ⟪fourFrame K s j, ![ambientPosition K s, unitTangent K s, y, z] i⟫_ℝ := by
    simp only [M, F, rowFrame, fourFrame, Matrix.mul_apply, Matrix.transpose_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
    fin_cases i <;> fin_cases j <;> simp
  have hmul : M * F.transpose = C := by
    ext i j
    rw [hentry]
    fin_cases i <;> fin_cases j <;>
      simp [C, fourFrame,
        inner_position_unitTangent, unitNormal_inner_position, inner_position_secondNormal,
        real_inner_comm]
    all_goals rw [real_inner_comm]
    all_goals first | exact inner_unitTangent_firstNormal K s | exact inner_unitTangent_secondNormal K s
  have hdet : M.det = C.det := by
    have hh := congrArg Matrix.det hmul
    simpa only [Matrix.det_mul, Matrix.det_transpose, unitFrame_det, mul_one, F] using hh
  rw [hdet]
  rw [Matrix.det_succ_row C (0 : Fin 4)]
  simp [C, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    normalMinor, Matrix.det_fin_two]
  ring

/-- Exact ambient-to-normal determinant comparison with the actual positive angular speed. -/
theorem ambientFrame_normalMinor_det (K : Representative) (s : Circle) (y z : E4) :
    (rowFrame (ambientPosition K s) (angularTangent K s) y z).det =
      ‖angularTangent K s‖ * (normalMinor K s y z).det := by
  conv_lhs => rw [angularTangent_eq_norm_smul_unitTangent K s]
  rw [det_rowFrame, cofactorCross_smul_middle, real_inner_smul_left, ← det_rowFrame,
    unitTangent_normalMinor_det]

end KnotHolonomy.Family.KnotTubeInverseNormalDifferential





