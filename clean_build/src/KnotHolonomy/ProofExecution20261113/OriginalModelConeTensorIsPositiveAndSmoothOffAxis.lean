import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalModelConeTensorIsPositiveAndSmoothOffAxis

private abbrev O : Set (Model 4) := {z | ¬ (z 2 = 0 ∧ z 3 = 0)}

private def coord (i : Fin 4) : Model 4 →L[ℝ] ℝ := EuclideanSpace.proj i

private def base : Model 4 →L[ℝ] Model 2 :=
  (coord 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (coord 1).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private theorem base_eval (z : Model 4) : base z = baseCoordinates z := rfl

private theorem base_smooth : ContDiff ℝ ∞ baseCoordinates := base.contDiff

private theorem coord_smooth (i : Fin 4) :
    ContDiff ℝ ∞ (fun z : Model 4 => z i) := (coord i).contDiff

private theorem norm_sq_pos (z : Model 4) (hz : z ∈ O) :
    0 < (z 2)^2 + (z 3)^2 := by
  by_cases h : z 2 = 0
  · have h' : z 3 ≠ 0 := fun hh => hz ⟨h, hh⟩
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

private theorem radius_pos (z : Model 4) (hz : z ∈ O) :
    0 < normalRadius z := Real.sqrt_pos.mpr (norm_sq_pos z hz)

private theorem norm_sq_smooth :
    ContDiffOn ℝ ∞ (fun z : Model 4 => (z 2)^2 + (z 3)^2) O :=
  (((coord_smooth 2).pow 2).add ((coord_smooth 3).pow 2)).contDiffOn

private theorem radius_smooth : ContDiffOn ℝ ∞ normalRadius O :=
  norm_sq_smooth.sqrt (fun z hz => (norm_sq_pos z hz).ne')

private def dr (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  (normalRadius z)⁻¹ • (z 2 • coord 2 + z 3 • coord 3)

private def dθ (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  ((z 2)^2 + (z 3)^2)⁻¹ • (z 2 • coord 3 - z 3 • coord 2)

private theorem dr_eval (z u : Model 4) : dr z u = radialCoefficient z u := by
  change (normalRadius z)⁻¹ * (z 2 * u 2 + z 3 * u 3) = _
  rw [radialCoefficient, div_eq_mul_inv, mul_comm]

private theorem dθ_eval (z u : Model 4) : dθ z u = angularCoefficient z u := by
  change ((z 2)^2 + (z 3)^2)⁻¹ * (z 2 * u 3 - z 3 * u 2) = _
  rw [angularCoefficient, div_eq_mul_inv, mul_comm]

private theorem radial_smooth (u : Model 4) :
    ContDiffOn ℝ ∞ (fun z => radialCoefficient z u) O :=
  (((coord_smooth 2).mul (contDiff_const (c := u 2))).add
    ((coord_smooth 3).mul (contDiff_const (c := u 3)))).contDiffOn.div
      radius_smooth (fun z hz => (radius_pos z hz).ne')

private theorem angular_smooth (u : Model 4) :
    ContDiffOn ℝ ∞ (fun z => angularCoefficient z u) O :=
  (((coord_smooth 2).mul (contDiff_const (c := u 3))).sub
    ((coord_smooth 3).mul (contDiff_const (c := u 2)))).contDiffOn.div
      norm_sq_smooth (fun z hz => (norm_sq_pos z hz).ne')

private def corrected (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  dθ z + (A (baseCoordinates z)).comp base

private theorem corrected_eval (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u : Model 4) :
    corrected A z u = angularCoefficient z u + A (baseCoordinates z) (baseCoordinates u) := by
  change dθ z u + A (baseCoordinates z) (base u) = _
  rw [dθ_eval, base_eval]

private theorem corrected_smooth (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (hA : ContDiff ℝ ∞ A) : ContDiffOn ℝ ∞ (corrected A) O := by
  apply contDiffOn_clm_apply.mpr
  intro u
  simp only [corrected_eval]
  exact (angular_smooth u).add
    (((hA.comp base_smooth).clm_apply (contDiff_const (c := baseCoordinates u))).contDiffOn)

-- Read the plane metric through its original chart coefficients.
private def plane (b : SmoothMetric (n := 2) (Model 2)) (y : Model 2) :
    Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ := b.tensor y

private theorem frame_eval (y : Model 2) (i : Fin 2) :
    chartFrame (n := 2) (0 : Model 2) y i =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
        (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  change mfderiv 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) (id : Model 2 → Model 2) y v = v
  rw [mfderiv_id]
  rfl

set_option maxHeartbeats 900000 in
private theorem coeff_smooth (b : SmoothMetric (n := 2) (Model 2)) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun y => plane b y (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ j)) := by
  rw [← contDiffOn_univ]
  have h := b.coefficients_smooth (0 : Model 2) i j
  have ht : (extChartAt (𝓡 2) (0 : Model 2)).target = univ := by
    ext y
    simp [extChartAt]
  rw [ht] at h
  apply h.congr
  intro y _
  rw [frame_eval, frame_eval]
  rfl

set_option maxHeartbeats 900000 in
private theorem horizontal_smooth (b : SmoothMetric (n := 2) (Model 2))
    (u v : Model 4) :
    ContDiff ℝ ∞ (fun z => plane b (baseCoordinates z) (baseCoordinates u)
      (baseCoordinates v)) := by
  have hh (i j : Fin 2) : ContDiff ℝ ∞ (fun z => plane b (baseCoordinates z)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j)) :=
    (coeff_smooth b i j).comp base_smooth
  have hrow (i : Fin 2) : ContDiff ℝ ∞ (fun z => plane b (baseCoordinates z)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (baseCoordinates v)) := by
    have he : baseCoordinates v = v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := rfl
    simp only [he, map_add, map_smul]
    exact ((contDiff_const (c := v 0)).smul (hh i 0)).add ((contDiff_const (c := v 1)).smul (hh i 1))
  have he : baseCoordinates u = u 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      u 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := rfl
  simp only [he, map_add, map_smul, add_apply,
    smul_apply]
  exact ((contDiff_const (c := u 0)).smul (hrow 0)).add ((contDiff_const (c := u 1)).smul (hrow 1))


private def metric (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
  (plane b (baseCoordinates z)).bilinearComp base base +
    (dr z).smulRight (dr z) +
    ((normalRadius z)^2 / (ν : ℝ)^2) • (corrected A z).smulRight (corrected A z)

private theorem metric_formula (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) :
    metric ν b A z u v =
      plane b (baseCoordinates z) (baseCoordinates u) (baseCoordinates v) +
      radialCoefficient z u * radialCoefficient z v +
      ((normalRadius z)^2 / (ν : ℝ)^2) * (corrected A z u * corrected A z v) := by
  rw [← dr_eval, ← dr_eval]
  rfl

private theorem metric_eval (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) :
    metric ν b A z u v = coneTensor ν b A z u v := by
  rw [metric_formula, corrected_eval, corrected_eval, ← mul_assoc]
  rfl

private theorem metric_symm (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) :
    metric ν b A z u v = metric ν b A z v u := by
  have hs : plane b (baseCoordinates z) (baseCoordinates u) (baseCoordinates v) =
      plane b (baseCoordinates z) (baseCoordinates v) (baseCoordinates u) :=
    b.symmetric (baseCoordinates z) (baseCoordinates u) (baseCoordinates v)
  rw [metric_formula, metric_formula, hs, mul_comm (radialCoefficient z u),
    mul_comm (corrected A z u)]

private theorem metric_smooth (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (hA : ContDiff ℝ ∞ A) :
    ContDiffOn ℝ ∞ (metric ν b A) O := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  simp only [metric_formula]
  have hη := contDiffOn_clm_apply.mp (corrected_smooth A hA)
  have hw : ContDiffOn ℝ ∞ (fun z => (normalRadius z)^2 / (ν : ℝ)^2) O := by
    simp only [div_eq_mul_inv]
    exact (radius_smooth.pow 2).mul contDiffOn_const
  exact ((horizontal_smooth b u v).contDiffOn.add
    ((radial_smooth u).mul (radial_smooth v))).add (hw.mul ((hη u).mul (hη v)))

-- Solve the radial and angular equations simultaneously.  The determinant
-- is the squared radius and does not involve the cone order.
private theorem normal_zero (z u : Model 4) (hz : z ∈ O)
    (hr : radialCoefficient z u = 0) (ha : angularCoefficient z u = 0) :
    u 2 = 0 ∧ u 3 = 0 := by
  have hd := (norm_sq_pos z hz).ne'
  have h₁ : z 2 * u 2 + z 3 * u 3 = 0 := by
    simpa using (div_eq_iff (radius_pos z hz).ne').mp hr
  have h₂ : z 2 * u 3 - z 3 * u 2 = 0 := by
    simpa using (div_eq_iff hd).mp ha
  constructor
  · apply (mul_eq_zero.mp (show ((z 2)^2 + (z 3)^2) * u 2 = 0 by
      linear_combination z 2 * h₁ - z 3 * h₂)).resolve_left hd
  · apply (mul_eq_zero.mp (show ((z 2)^2 + (z 3)^2) * u 3 = 0 by
      linear_combination z 3 * h₁ + z 2 * h₂)).resolve_left hd

private theorem base_zero (u : Model 4) (h : baseCoordinates u = 0) :
    u 0 = 0 ∧ u 1 = 0 := by
  constructor
  · have h₀ := congrArg (fun y : Model 2 => y 0) h
    simpa [baseCoordinates, EuclideanSpace.basisFun_apply]
      using h₀
  · have h₁ := congrArg (fun y : Model 2 => y 1) h
    simpa [baseCoordinates, EuclideanSpace.basisFun_apply]
      using h₁

private theorem joint_zero (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u : Model 4) (hz : z ∈ O)
    (hb : baseCoordinates u = 0) (hr : radialCoefficient z u = 0)
    (hη : corrected A z u = 0) : u = 0 := by
  rw [corrected_eval, hb, map_zero, add_zero] at hη
  obtain ⟨h₀, h₁⟩ := base_zero u hb
  obtain ⟨h₂, h₃⟩ := normal_zero z u hz hr hη
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

private theorem plane_pos (b : SmoothMetric (n := 2) (Model 2))
    (y v : Model 2) (hv : v ≠ 0) : 0 < plane b y v v := by
  let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
  have he : e v ≠ 0 := fun h => hv (e.injective (h.trans (map_zero e).symm))
  exact b.positive y (e v) he

private theorem metric_pos (ν : ℕ) (hν : 0 < ν)
    (b : SmoothMetric (n := 2) (Model 2)) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) (hz : z ∈ O) (u : Model 4) (hu : u ≠ 0) :
    0 < metric ν b A z u u := by
  rw [metric_formula, ← sq, ← sq]
  have hν' : 0 < (ν : ℝ) := by exact_mod_cast hν
  have hw : 0 < (normalRadius z)^2 / (ν : ℝ)^2 :=
    div_pos (pow_pos (radius_pos z hz) _) (pow_pos hν' _)
  by_cases hb : baseCoordinates u = 0
  · rw [hb, map_zero, zero_add]
    by_cases hr : radialCoefficient z u = 0
    · have hη : corrected A z u ≠ 0 := fun h => hu (joint_zero A z u hz hb hr h)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hw (sq_pos_of_ne_zero hη))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr)
        (mul_nonneg hw.le (sq_nonneg _))
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (plane_pos b _ _ hb) (sq_nonneg _))
      (mul_nonneg hw.le (sq_nonneg _))


set_option maxHeartbeats 900000 in
theorem model_cone_tensor_is_positive_and_smooth_off_axis :
∀ (ν : ℕ), 0 < ν →
  ∀ (b : SmoothMetric (n := 2) (Model 2)) (A : Model 2 → Model 2 →L[ℝ] ℝ),
    ContDiff ℝ ∞ A →
    let U : Set (Model 4) := {z | ¬ (z 2 = 0 ∧ z 3 = 0)}
    ∃ (B : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
      (η : Model 4 → Model 4 →L[ℝ] ℝ),
      (∀ z u v, B z u v = coneTensor ν b A z u v) ∧
      (∀ z u, η z u = angularCoefficient z u + A (baseCoordinates z) (baseCoordinates u)) ∧
      (∀ z u v, B z u v = B z v u) ∧
      (∀ z ∈ U, ∀ u, u ≠ 0 → 0 < B z u u) ∧
      ContDiffOn ℝ ∞ B U ∧ ContDiffOn ℝ ∞ η U ∧ ContDiffOn ℝ ∞ normalRadius U := by
  intro ν hν b A hA
  exact ⟨metric ν b A, corrected A, metric_eval ν b A, corrected_eval A,
    metric_symm ν b A, metric_pos ν hν b A, metric_smooth ν b A hA,
    corrected_smooth A hA, radius_smooth⟩

private theorem checkedExpected :
  ∀ (ν : ℕ), 0 < ν →
  ∀ (b : SmoothMetric (n := 2) (Model 2)) (A : Model 2 → Model 2 →L[ℝ] ℝ),
    ContDiff ℝ ∞ A →
    let U : Set (Model 4) := {z | ¬ (z 2 = 0 ∧ z 3 = 0)}
    ∃ (B : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
      (η : Model 4 → Model 4 →L[ℝ] ℝ),
      (∀ z u v, B z u v = coneTensor ν b A z u v) ∧
      (∀ z u, η z u = angularCoefficient z u + A (baseCoordinates z) (baseCoordinates u)) ∧
      (∀ z u v, B z u v = B z v u) ∧
      (∀ z ∈ U, ∀ u, u ≠ 0 → 0 < B z u u) ∧
      ContDiffOn ℝ ∞ B U ∧ ContDiffOn ℝ ∞ η U ∧ ContDiffOn ℝ ∞ normalRadius U := model_cone_tensor_is_positive_and_smooth_off_axis

end KnotHolonomy.ProofExecution20261113.OriginalModelConeTensorIsPositiveAndSmoothOffAxis
