import KnotHolonomy.Family.KnotNormalOrientation
import KnotHolonomy.Family.KnotBoundaryTorus
import KnotHolonomy.Family.KnotExteriorCollar
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Actual tube orientation and actual polar boundary signs

All frame vectors are actual derivatives of the literal tube map. The
ambient coordinate determinant is positive throughout the proved closed
radius, propagated from its actual zero-section sign without an assumed
orientation instance or any preferred-longitude claim.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Family.KnotTubeOrientation
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotNormalFrame
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotNormalOrientation
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotExteriorCollar

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Literal first and second actual normal-plane coordinate directions. -/
def normalBasisZero : E2 := WithLp.toLp 2 ![1, 0]
def normalBasisOne : E2 := WithLp.toLp 2 ![0, 1]

/-- Literal angular source coordinates, with the actual source circle rotation. -/
def angularSource (s : Circle) (q : ℝ × E2) : Source :=
  (DiagramReparametrization.angularCurve s q.1, q.2)

@[simp] theorem angularSource_zero (s : Circle) (v : E2) : angularSource s ((0 : ℝ), v) = (s, v) := by
  simp [angularSource]

theorem angularSource_contMDiff (s : Circle) :
    ContMDiff 𝓘(ℝ, ℝ × E2) sourceModel ∞ (angularSource s) :=
  ((DiagramReparametrization.angularCurve_contMDiff s).comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff

/-- The actual angular source differential in literal angular/normal coordinates. -/
theorem angularSource_mfderiv (s : Circle) (v : E2) (a : ℝ) (w : E2) :
    mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (angularSource s) ((0 : ℝ), v) (a, w) =
      (a • DiagramReparametrization.angularDirection s, w) := by
  have hfirst := ((DiagramReparametrization.angularCurve_contMDiff s).comp
    (contDiff_fst.contMDiff : ContMDiff 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, ℝ) ∞ Prod.fst)).mdifferentiableAt
      (x := ((0 : ℝ), v)) (by simp)
  have hsecond := (contDiff_snd.contMDiff :
    ContMDiff 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, E2) ∞ Prod.snd).mdifferentiableAt (x := ((0 : ℝ), v)) (by simp)
  change (mfderiv 𝓘(ℝ, ℝ × E2) sourceModel
    (fun q : ℝ × E2 => ((DiagramReparametrization.angularCurve s ∘ Prod.fst) q, Prod.snd q))
      ((0 : ℝ), v)) (a, w) = _
  erw [mfderiv_prodMk hfirst hsecond]
  change ((mfderiv 𝓘(ℝ, ℝ × E2) (𝓡 1)
    (DiagramReparametrization.angularCurve s ∘ Prod.fst) ((0 : ℝ), v)) (a, w),
      (mfderiv 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, E2) Prod.snd ((0 : ℝ), v)) (a, w)) = _
  apply Prod.ext
  · have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ × E2)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 1) ((0 : ℝ), v)
      ((DiagramReparametrization.angularCurve_contMDiff s 0).mdifferentiableAt (by simp))
      ((contDiff_fst.contMDiff : ContMDiff 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, ℝ) ∞ Prod.fst).mdifferentiableAt (x := ((0 : ℝ), v)) (by simp))
    have hh : mfderiv 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, ℝ) Prod.fst ((0 : ℝ), v) (a, w) = a := by
      rw [mfderiv_eq_fderiv, fderiv_fst]
      rfl
    rw [hc]
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (DiagramReparametrization.angularCurve s) 0
      (mfderiv 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, ℝ) Prod.fst ((0 : ℝ), v) (a, w)) = _
    rw [hh]
    have ha : a = a • (1 : ℝ) := by simp
    conv_lhs => rw [ha, map_smul]
    rfl
  · rw [mfderiv_eq_fderiv, fderiv_snd]
    rfl

/-- The literal actual ambient tube read in actual angular/normal real coordinates. -/
def angularAmbient (K : Representative) (s : Circle) : ℝ × E2 → E4 :=
  ambientTube K ∘ angularSource s

theorem angularAmbient_contDiff (K : Representative) (s : Circle) :
    ContDiff ℝ ∞ (angularAmbient K s) :=
  ((ambientTube_contMDiff K).comp (angularSource_contMDiff s)).contDiff

/-- The actual ordinary total differential, evaluated at the actual angular source point. -/
def angularDifferential (K : Representative) (s : Circle) (v : E2) : (ℝ × E2) →L[ℝ] E4 :=
  fderiv ℝ (angularAmbient K s) ((0 : ℝ), v)

/-- The ordinary actual differential is the actual tube manifold derivative in angular coordinates. -/
theorem angularDifferential_apply (K : Representative) (s : Circle) (v : E2) (a : ℝ) (w : E2) :
    angularDifferential K s v (a, w) =
      mvfderiv sourceModel (ambientTube K) (s, v)
        (a • DiagramReparametrization.angularDirection s, w) := by
  have h := mvfderiv_comp_apply_of_eq (I := sourceModel) (I' := 𝓘(ℝ, ℝ × E2)) ((0 : ℝ), v)
    ((ambientTube_contMDiff K (s, v)).mdifferentiableAt (by simp))
      ((angularSource_contMDiff s ((0 : ℝ), v)).mdifferentiableAt (by simp))
        (angularSource_zero s v) (a, w)
  rw [mvfderiv_eq_fderiv] at h
  change angularDifferential K s v (a, w) =
    mvfderiv sourceModel (ambientTube K) (s, v)
      (mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (angularSource s) ((0 : ℝ), v) (a, w)) at h
  rw [angularSource_mfderiv] at h
  exact h

/-- Actual ambient tube differentials are tangent to the actual sphere position. -/
theorem inner_ambientTube_differential (K : Representative) (s : Circle) (v : E2)
    (a : ℝ) (w : E2) :
    ⟪ambientTube K (s, v), angularDifferential K s v (a, w)⟫_ℝ = 0 := by
  rw [angularDifferential_apply]
  have h := mvfderiv_comp (s, v)
    ((contMDiff_coe_sphere (m := ∞) (tubeMap K (s, v))).mdifferentiableAt (by simp))
      ((tubeMap_contMDiff K (s, v)).mdifferentiableAt (by simp))
  have ht : mvfderiv sourceModel (ambientTube K) (s, v)
      (a • DiagramReparametrization.angularDirection s, w) ∈
        (ℝ ∙ (tubeMap K (s, v) : E4))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 3) (tubeMap K (s, v))]
    refine ⟨mfderiv sourceModel (𝓡 3) (tubeMap K) (s, v)
      (a • DiagramReparametrization.angularDirection s, w), ?_⟩
    exact (congrArg (fun L => L (a • DiagramReparametrization.angularDirection s, w)) h).symm
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp ht

/-- Actual local diffeomorphism regularity makes the actual angular differential injective. -/
theorem angularDifferential_injective (K : Representative) (s : Circle) (v : E2)
    (hv : ‖v‖ ≤ tubeRadius K) : Injective (angularDifferential K s v) := by
  have hi : Injective (mvfderiv sourceModel (ambientTube K) (s, v)) := by
    change Injective (mvfderiv sourceModel ((Subtype.val : S3 → E4) ∘ tubeMap K) (s, v))
    rw [mvfderiv_comp (s, v)
      ((contMDiff_coe_sphere (m := ∞) (tubeMap K (s, v))).mdifferentiableAt (by simp))
        ((tubeMap_contMDiff K (s, v)).mdifferentiableAt (by simp))]
    apply (injective_mvfderiv_subtypeVal_sphere (n := 3) (tubeMap K (s, v))).comp
    exact ((tubeMap_isLocalDiffeomorphOn_closed K ⟨(s, v), hv⟩).mfderivToContinuousLinearEquiv (by simp)).injective
  intro x y hxy
  rw [angularDifferential_apply, angularDifferential_apply] at hxy
  have he := hi hxy
  have hfirst := congrArg Prod.fst he
  have hsecond := congrArg Prod.snd he
  exact Prod.ext ((smul_left_injective ℝ
    (DiagramReparametrization.angularDirection_ne_zero s)) hfirst) hsecond

/-- Linearity in the literal three angular/normal coordinates. -/
theorem differential_coordinate_expansion (D : (ℝ × E2) →L[ℝ] E4) (a b c : ℝ) :
    D (a, WithLp.toLp 2 ![b, c]) =
      a • D (1, 0) + b • D ((0 : ℝ), normalBasisZero) + c • D ((0 : ℝ), normalBasisOne) := by
  have he : (a, WithLp.toLp 2 ![b, c]) =
      a • (1, (0 : E2)) + b • ((0 : ℝ), normalBasisZero) + c • ((0 : ℝ), normalBasisOne) := by
    apply Prod.ext
    · simp
    · ext i; fin_cases i <;> simp [normalBasisZero, normalBasisOne]
  rw [he, map_add, map_add, map_smul, map_smul, map_smul]

/-- Injective sphere-tangent differentials give nonzero actual augmented determinant. -/
theorem augmented_differential_det_ne_zero (p : E4) (D : (ℝ × E2) →L[ℝ] E4)
    (hp : ⟪p, p⟫_ℝ = 1) (hi : Injective D) (ho : ∀ x, ⟪p, D x⟫_ℝ = 0) :
    (rowFrame p (D (1, 0)) (D ((0 : ℝ), normalBasisZero)) (D ((0 : ℝ), normalBasisOne))).det ≠ 0 := by
  let M := rowFrame p (D (1, 0)) (D ((0 : ℝ), normalBasisZero)) (D ((0 : ℝ), normalBasisOne))
  have hz : ∀ c : Fin 4 → ℝ, M.vecMul c = 0 → c = 0 := by
    intro c hc
    have he : c 0 • p + D (c 1, WithLp.toLp 2 ![c 2, c 3]) = 0 := by
      rw [differential_coordinate_expansion]
      ext j
      have hj := congrArg (fun f : Fin 4 → ℝ => f j) hc
      simpa [M, rowFrame, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, add_assoc] using hj
    have hc0 := congrArg (fun y : E4 => ⟪p, y⟫_ℝ) he
    simp only [inner_add_right, inner_smul_right, hp, mul_one, ho, add_zero, inner_zero_right] at hc0
    have hd : D (c 1, WithLp.toLp 2 ![c 2, c 3]) = D 0 := by
      simpa [hc0] using he
    have ht := hi hd
    have hc1 : c 1 = 0 := congrArg Prod.fst ht
    have hc2 : c 2 = 0 := congrArg (fun x : ℝ × E2 => x.2 0) ht
    have hc3 : c 3 = 0 := congrArg (fun x : ℝ × E2 => x.2 1) ht
    ext i
    fin_cases i <;> assumption
  have hinj : Injective M.vecMul := by
    intro u v huv
    have he : M.vecMul (u - v) = 0 := by simpa only [Matrix.sub_vecMul, sub_eq_zero] using huv
    exact sub_eq_zero.mp (hz (u - v) he)
  exact (M.isUnit_iff_isUnit_det.mp (Matrix.vecMul_injective_iff_isUnit.mp hinj)).ne_zero

/-- The actual augmented angular/normal tube determinant. -/
def tubeFrameDet (K : Representative) (s : Circle) (v : E2) : ℝ :=
  (rowFrame (ambientTube K (s, v)) (angularDifferential K s v (1, 0))
    (angularDifferential K s v ((0 : ℝ), normalBasisZero))
      (angularDifferential K s v ((0 : ℝ), normalBasisOne))).det

/-- The actual tube determinant is nonzero at every point of the proved closed radius. -/
theorem tubeFrameDet_ne_zero (K : Representative) (s : Circle) (v : E2)
    (hv : ‖v‖ ≤ tubeRadius K) : tubeFrameDet K s v ≠ 0 := by
  apply augmented_differential_det_ne_zero
  · rw [real_inner_self_eq_norm_sq, ambientTube_norm]
    norm_num
  · exact angularDifferential_injective K s v hv
  · intro x
    exact inner_ambientTube_differential K s v x.1 x.2

/-- At the actual knot, the actual tube determinant is the frozen positive angular speed. -/
theorem tubeFrameDet_zero (K : Representative) (s : Circle) :
    tubeFrameDet K s 0 = ‖angularTangent K s‖ := by
  have h1 : angularDifferential K s 0 (1, 0) = angularTangent K s := by
    rw [angularDifferential_apply, ambientTube_mvfderiv_zero]
    simp [← angularTangent_eq_mvfderiv]
  have h0 : angularDifferential K s 0 ((0 : ℝ), normalBasisZero) = unitNormal K s := by
    rw [angularDifferential_apply, ambientTube_mvfderiv_zero]
    simp [normalBasisZero]
  have h2 : angularDifferential K s 0 ((0 : ℝ), normalBasisOne) = secondNormal K s := by
    rw [angularDifferential_apply, ambientTube_mvfderiv_zero]
    simp [normalBasisOne]
  rw [tubeFrameDet, ambientTube_zero, h1, h0, h2, tangentFrame_det]

/-- Actual determinant continuity follows from actual smooth ordinary derivatives. -/
theorem tubeFrameDet_continuous (K : Representative) (s : Circle) : Continuous (tubeFrameDet K s) := by
  have hD : Continuous (angularDifferential K s) :=
    ((angularAmbient_contDiff K s).continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)
  have hP : Continuous (fun v : E2 => ambientTube K (s, v)) :=
    (ambientTube_contMDiff K).continuous.comp (continuous_const.prodMk continuous_id)
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> simp only [rowFrame]
  · exact (PiLp.continuous_apply 2 _ j).comp hP
  all_goals exact (PiLp.continuous_apply 2 _ j).comp (hD.clm_apply continuous_const)

/-- The actual tubular angular/normal frame has positive E4 determinant throughout the proved closed tube. -/
theorem tubeFrameDet_pos (K : Representative) (s : Circle) (v : E2)
    (hv : ‖v‖ ≤ tubeRadius K) : 0 < tubeFrameDet K s v := by
  let f : ℝ → ℝ := fun t => tubeFrameDet K s (t • v)
  have hf : Continuous f := (tubeFrameDet_continuous K s).comp (continuous_id.smul continuous_const)
  have h0 : 0 < f 0 := by
    simp only [f, zero_smul, tubeFrameDet_zero]
    exact norm_pos_iff.mpr (angularTangent_ne_zero K s)
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht
    apply tubeFrameDet_ne_zero
    calc
      ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
      _ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v) ht.2
      _ ≤ tubeRadius K := hv
  by_contra hp
  have h1 : f 1 ≤ 0 := by simpa only [f, one_smul] using le_of_not_gt hp
  obtain ⟨t, ht, he⟩ := isPreconnected_Icc.intermediate_value
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, le_rfl⟩)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, by norm_num⟩)
      hf.continuousOn (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨h1, h0.le⟩)
  exact hn t ht he
/-- The actual angular derivative of the literal real/imaginary normal-circle coordinates. -/
def circleAngularCoordinates (z : Circle) : E2 :=
  Complex.orthonormalBasisOneI.repr ((z : ℂ) * Complex.I)

/-- The actual positive circle rotation has derivative (-imaginary, real). -/
theorem circleAngularCoordinates_eq (z : Circle) :
    circleAngularCoordinates z = WithLp.toLp 2 ![-circleCoordinates z 1, circleCoordinates z 0] := by
  rw [circleCoordinates_eq_re_im]
  change Complex.orthonormalBasisOneI.repr ((z : ℂ) * Complex.I) = _
  rw [show Complex.orthonormalBasisOneI.repr ((z : ℂ) * Complex.I) =
    WithLp.toLp 2 ![((z : ℂ) * Complex.I).re, ((z : ℂ) * Complex.I).im] from
      congrArg (WithLp.toLp 2) (Complex.orthonormalBasisOneI_repr_apply _)]
  simp

/-- The actual circle has unit squared radius in the actual two normal coordinates. -/
theorem circleCoordinates_sq_sum (z : Circle) :
    (circleCoordinates z 0)^2 + (circleCoordinates z 1)^2 = 1 := by
  rw [circleCoordinates_eq_re_im]
  have h := Complex.normSq_eq_norm_sq (z : ℂ)
  simpa [Complex.normSq_apply, Circle.norm_coe, pow_two] using h

/-- Ordinary angular differentiation computes the literal normal-circle vector. -/
theorem circleCoordinates_angular_hasDerivAt (z : Circle) :
    HasDerivAt (fun t : ℝ => circleCoordinates (DiagramReparametrization.angularCurve z t))
      (circleAngularCoordinates z) 0 := by
  exact Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (DiagramReparametrization.angularCurve_coe_hasDerivAt z)

/-- The actual framed-longitude angular derivative of the actual torus in ambient E4. -/
def boundaryLongitudeDerivative (K : Representative) (s z : Circle) : E4 :=
  deriv (fun t : ℝ => (boundaryTorus K (DiagramReparametrization.angularCurve s t, z) : E4)) 0

/-- The actual meridian angular derivative of the actual torus in ambient E4. -/
def boundaryMeridianDerivative (K : Representative) (s z : Circle) : E4 :=
  deriv (fun t : ℝ => (boundaryTorus K (s, DiagramReparametrization.angularCurve z t) : E4)) 0

/-- The actual outward radial derivative from the closed tube, in ambient E4. -/
def boundaryRadialDerivative (K : Representative) (s z : Circle) : E4 :=
  deriv (fun r : ℝ => ambientTube K (s, r • circleCoordinates z)) (tubeRadius K)

/-- Actual longitude differentiation is the actual angular tube differential. -/
theorem boundaryLongitudeDerivative_eq (K : Representative) (s z : Circle) :
    boundaryLongitudeDerivative K s z =
      angularDifferential K s (tubeRadius K • circleCoordinates z) (1, 0) := by
  have hd := ((angularAmbient_contDiff K s).differentiable (by simp)
    ((0 : ℝ), tubeRadius K • circleCoordinates z)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (tubeRadius K • circleCoordinates z)))
  exact hd.deriv

/-- Actual meridian differentiation is the actual polar angular tube differential. -/
theorem boundaryMeridianDerivative_eq (K : Representative) (s z : Circle) :
    boundaryMeridianDerivative K s z = angularDifferential K s
      (tubeRadius K • circleCoordinates z) ((0 : ℝ), tubeRadius K • circleAngularCoordinates z) := by
  have hh : HasDerivAt (fun t : ℝ => ((0 : ℝ), tubeRadius K •
      circleCoordinates (DiagramReparametrization.angularCurve z t)))
        ((0 : ℝ), tubeRadius K • circleAngularCoordinates z) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((circleCoordinates_angular_hasDerivAt z).const_smul (tubeRadius K))
  have hd := ((angularAmbient_contDiff K s).differentiable (by simp)
    ((0 : ℝ), tubeRadius K • circleCoordinates z)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hh (by simp)
  simpa [Function.comp_def, angularAmbient, angularSource, boundaryMeridianDerivative, angularDifferential, boundaryTorus_apply, tubeMap_coe]
    using hd.deriv

/-- Actual radial differentiation is the actual polar radial tube differential. -/
theorem boundaryRadialDerivative_eq (K : Representative) (s z : Circle) :
    boundaryRadialDerivative K s z = angularDifferential K s
      (tubeRadius K • circleCoordinates z) ((0 : ℝ), circleCoordinates z) := by
  have hh : HasDerivAt (fun r : ℝ => ((0 : ℝ), r • circleCoordinates z))
      ((0 : ℝ), circleCoordinates z) (tubeRadius K) := by
    simpa using (hasDerivAt_const (tubeRadius K) (0 : ℝ)).prodMk
      ((hasDerivAt_id (tubeRadius K)).smul_const (circleCoordinates z))
  have hd := ((angularAmbient_contDiff K s).differentiable (by simp)
    ((0 : ℝ), tubeRadius K • circleCoordinates z)).hasFDerivAt.comp_hasDerivAt (tubeRadius K) hh
  simpa [Function.comp_def, angularAmbient, angularSource, boundaryRadialDerivative, angularDifferential] using hd.deriv

/-- Actual two-coordinate linearity, used to compute literal polar differential vectors. -/
theorem differential_normal_expansion (D : (ℝ × E2) →L[ℝ] E4) (w : E2) :
    D ((0 : ℝ), w) = w 0 • D ((0 : ℝ), normalBasisZero) + w 1 • D ((0 : ℝ), normalBasisOne) := by
  have he : w = WithLp.toLp 2 ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [he, differential_coordinate_expansion]
  simp

/-- The actual polar determinant with exterior outward normal has its exact positive radius factor. -/
theorem polarFrame_det (p a b c : E4) (u v r : ℝ) :
    (rowFrame p (-(u • b + v • c)) a (r • (-v • b + u • c))).det =
      r * (u^2 + v^2) * (rowFrame p a b c).det := by
  simp [det_rowFrame, cofactorCross, minor3, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  ring

/-- Exact actual polar boundary determinant, before using the proved tube-frame positivity. -/
theorem exteriorBoundaryFrame_det (K : Representative) (s z : Circle) :
    (rowFrame (boundaryTorus K (s, z) : E4) (-boundaryRadialDerivative K s z)
      (boundaryLongitudeDerivative K s z) (boundaryMeridianDerivative K s z)).det =
        tubeRadius K * tubeFrameDet K s (tubeRadius K • circleCoordinates z) := by
  rw [boundaryTorus_apply, tubeMap_coe, boundaryLongitudeDerivative_eq,
    boundaryMeridianDerivative_eq, boundaryRadialDerivative_eq]
  have hm : ((0 : ℝ), tubeRadius K • circleAngularCoordinates z) =
      tubeRadius K • ((0 : ℝ), circleAngularCoordinates z) := by simp
  rw [hm, map_smul]
  rw [differential_normal_expansion (angularDifferential K s (tubeRadius K • circleCoordinates z))
    (circleCoordinates z)]
  rw [differential_normal_expansion (angularDifferential K s (tubeRadius K • circleCoordinates z))
    (circleAngularCoordinates z)]
  rw [circleAngularCoordinates_eq]
  change (rowFrame (ambientTube K (s, tubeRadius K • circleCoordinates z))
    (-(circleCoordinates z 0 • angularDifferential K s (tubeRadius K • circleCoordinates z) ((0 : ℝ), normalBasisZero) +
      circleCoordinates z 1 • angularDifferential K s (tubeRadius K • circleCoordinates z) ((0 : ℝ), normalBasisOne)))
    (angularDifferential K s (tubeRadius K • circleCoordinates z) (1, 0))
    (tubeRadius K • (-(circleCoordinates z 1) • angularDifferential K s
      (tubeRadius K • circleCoordinates z) ((0 : ℝ), normalBasisZero) + circleCoordinates z 0 •
        angularDifferential K s (tubeRadius K • circleCoordinates z) ((0 : ℝ), normalBasisOne)))).det = _
  rw [polarFrame_det, circleCoordinates_sq_sum, mul_one]
  rfl

/-- Ordered (framed longitude, meridian) is positive for the actual exterior outward normal -∂r. -/
theorem exteriorBoundaryFrame_det_pos (K : Representative) (s z : Circle) :
    0 < (rowFrame (boundaryTorus K (s, z) : E4) (-boundaryRadialDerivative K s z)
      (boundaryLongitudeDerivative K s z) (boundaryMeridianDerivative K s z)).det := by
  rw [exteriorBoundaryFrame_det]
  apply mul_pos (tubeRadius_pos K)
  apply tubeFrameDet_pos
  simp [norm_smul, abs_of_pos (tubeRadius_pos K)]

/-- Negating the actual second frame vector reverses its literal coordinate determinant. -/
theorem rowFrame_det_neg_second (p a b c : E4) :
    (rowFrame p (-a) b c).det = -(rowFrame p a b c).det := by
  rw [det_rowFrame, det_rowFrame]
  simpa using congrArg (fun w : E4 => ⟪w, c⟫_ℝ) (cofactorCross_smul_middle (-1) p a b)

/-- Exchanging the actual two tangent vectors reverses the boundary determinant. -/
theorem rowFrame_det_swap_last (p a b c : E4) :
    (rowFrame p a c b).det = -(rowFrame p a b c).det := by
  simp [det_rowFrame, cofactorCross, minor3, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  ring

/-- Ordered (framed longitude, meridian) has the opposite sign on the actual tube boundary. -/
theorem tubeBoundaryFrame_det_neg (K : Representative) (s z : Circle) :
    (rowFrame (boundaryTorus K (s, z) : E4) (boundaryRadialDerivative K s z)
      (boundaryLongitudeDerivative K s z) (boundaryMeridianDerivative K s z)).det < 0 := by
  have h := exteriorBoundaryFrame_det_pos K s z
  rw [rowFrame_det_neg_second] at h
  linarith

/-- Ordered (meridian, framed longitude) is positive for the actual tube outward normal ∂r. -/
theorem tubeBoundaryMeridianLongitude_det_pos (K : Representative) (s z : Circle) :
    0 < (rowFrame (boundaryTorus K (s, z) : E4) (boundaryRadialDerivative K s z)
      (boundaryMeridianDerivative K s z) (boundaryLongitudeDerivative K s z)).det := by
  rw [rowFrame_det_swap_last]
  exact neg_pos.mpr (tubeBoundaryFrame_det_neg K s z)

/-- Ordered (meridian, framed longitude) has negative sign for the actual exterior outward normal. -/
theorem exteriorBoundaryMeridianLongitude_det_neg (K : Representative) (s z : Circle) :
    (rowFrame (boundaryTorus K (s, z) : E4) (-boundaryRadialDerivative K s z)
      (boundaryMeridianDerivative K s z) (boundaryLongitudeDerivative K s z)).det < 0 := by
  rw [rowFrame_det_swap_last]
  exact neg_neg_of_pos (exteriorBoundaryFrame_det_pos K s z)
/-- The literal radial curve on both sides of the existing actual boundary torus. -/
def boundaryRadialCurve (K : Representative) (s z : Circle) (t : ℝ) : S3 :=
  tubeMap K (s, (tubeRadius K + t) • circleCoordinates z)

@[simp] theorem boundaryRadialCurve_zero (K : Representative) (s z : Circle) :
    boundaryRadialCurve K s z 0 = boundaryTorus K (s, z) := by
  rw [boundaryRadialCurve, add_zero, boundaryTorus_apply]

/-- Positive radial time is genuinely inside the actual Exterior. -/
theorem boundaryRadialCurve_positive_mem_interior (K : Representative) (s z : Circle) (t : ℝ)
    (ht : 0 < t) (htw : t ≤ collarWidth K) :
    boundaryRadialCurve K s z t ∈ interior (exteriorSet K) :=
  collarAmbient_mem_interior K ((s, z), t) ⟨ht.le, htw⟩ ht

/-- Negative small radial time genuinely exits the Exterior into the actual open tube. -/
theorem boundaryRadialCurve_negative_mem_tube (K : Representative) (s z : Circle) (t : ℝ)
    (ht : t < 0) (htr : -tubeRadius K < t) :
    boundaryRadialCurve K s z t ∈ (tubeImageOpen K : Set S3) := by
  change tubeMap K (s, (tubeRadius K + t) • circleCoordinates z) ∈
    tubeMap K '' (tubeDomainOpen K : Set Source)
  refine ⟨(s, (tubeRadius K + t) • circleCoordinates z), ?_, rfl⟩
  change ‖(tubeRadius K + t) • circleCoordinates z‖ < tubeRadius K
  rw [norm_smul, circleCoordinates_norm, mul_one, Real.norm_of_nonneg (by linarith)]
  linarith

/-- The physical radial side curve has exactly the computed actual radial derivative. -/
theorem boundaryRadialCurve_hasDerivAt (K : Representative) (s z : Circle) :
    HasDerivAt (fun t : ℝ => (boundaryRadialCurve K s z t : E4))
      (boundaryRadialDerivative K s z) 0 := by
  have hh : HasDerivAt (fun t : ℝ => ((0 : ℝ), (tubeRadius K + t) • circleCoordinates z))
      ((0 : ℝ), circleCoordinates z) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (((hasDerivAt_const (0 : ℝ) (tubeRadius K)).add (hasDerivAt_id (0 : ℝ))).smul_const
        (circleCoordinates z))
  have hd := ((angularAmbient_contDiff K s).differentiable (by simp)
    ((0 : ℝ), tubeRadius K • circleCoordinates z)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hh (by simp)
  simpa [Function.comp_def, boundaryRadialCurve, angularAmbient, angularSource,
    boundaryRadialDerivative_eq, angularDifferential] using hd
end KnotHolonomy.Family.KnotTubeOrientation









