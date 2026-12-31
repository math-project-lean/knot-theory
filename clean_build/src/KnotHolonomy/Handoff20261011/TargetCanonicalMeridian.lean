import KnotHolonomy.Handoff20261011.TargetPeripheralTransport
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Convex.PathConnected

/-!
# Actual normal fibers for the canonical target-meridian comparison

This module compares the reflected source endpoint with the fixed literal
Tran target. The canonical source and target tube radii are retained. The
punctured fibers below land in the actual open knot complements by the
already proved native tube injectivity, not by a meridian-identification
certificate. The canonical reflected-positive-meridian identification below supplies its
explicit native two-annulus joining path and ordinary based homotopy.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff InnerProductSpace unitInterval
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace KnotHolonomy.Handoff20261011.TargetCanonicalMeridian

open KnotHolonomy.Unknotting
open KnotHolonomy.Family
open TargetConvention
open KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood

/-- Use a radius valid in both actual chosen endpoint normal tubes. -/
def commonMeridianRadius (m : ℕ) : ℝ :=
  min (tubeRadius (sourceEndpointRepresentative m)) (tubeRadius (targetRepresentative m))

/-- The common radius is positive without a new geometric hypothesis. -/
theorem commonMeridianRadius_pos (m : ℕ) : 0 < commonMeridianRadius m :=
  lt_min (tubeRadius_pos (sourceEndpointRepresentative m)) (tubeRadius_pos (targetRepresentative m))

theorem commonMeridianRadius_le_source (m : ℕ) :
    commonMeridianRadius m ≤ tubeRadius (sourceEndpointRepresentative m) := min_le_left _ _

theorem commonMeridianRadius_le_target (m : ℕ) :
    commonMeridianRadius m ≤ tubeRadius (targetRepresentative m) := min_le_right _ _

/-- Every nonzero vector in the actual closed tube radius maps outside the actual knot. -/
theorem tubeMap_not_mem_knotImage_of_nonzero (K : KnotType.Representative)
    (s : Circle) (v : E2) (hv : v ≠ 0) (hvr : ‖v‖ ≤ tubeRadius K) :
    tubeMap K (s, v) ∉ Set.range K := by
  rintro ⟨z, hz⟩
  have hzero : (z, (0 : E2)) ∈ closedRadialDomain (tubeRadius K) := by
    change ‖(0 : E2)‖ ≤ tubeRadius K
    simpa using (tubeRadius_pos K).le
  have hpoint : (s, v) ∈ closedRadialDomain (tubeRadius K) := hvr
  have heq : tubeMap K (s, v) = tubeMap K (z, (0 : E2)) := by
    rw [tubeMap_zero]
    exact hz.symm
  exact hv (congrArg Prod.snd (tubeMap_injOn_closed K hpoint hzero heq))

/-- A geometric normal-coordinate domain, using the original actual radius. -/
abbrev PuncturedFiberDomain (K : KnotType.Representative) : Type :=
  {v : E2 // v ≠ 0 ∧ ‖v‖ ≤ tubeRadius K}

/-- Actual native fiber map into the actual open complement, available for annular homotopies. -/
def puncturedNormalFiberMap (K : KnotType.Representative) (s : Circle) :
    C(PuncturedFiberDomain K, KnotComplement.Complement K) where
  toFun v := ⟨tubeMap K (s, (v : E2)), tubeMap_not_mem_knotImage_of_nonzero K s v v.property.1 v.property.2⟩
  continuous_toFun :=
    ((tubeMap_contMDiff K).continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

@[simp] theorem puncturedNormalFiberMap_apply_coe (K : KnotType.Representative)
    (s : Circle) (v : PuncturedFiberDomain K) :
    (puncturedNormalFiberMap K s v : KnotType.S3) = tubeMap K (s, (v : E2)) := rfl


/-- Actual positive radii up to the original chosen canonical tube radius. -/
abbrev PositiveTubeRadius (K : KnotType.Representative) : Type :=
  Set.Ioc (0 : ℝ) (tubeRadius K)

/-- The original canonical boundary radius as an actual annular point. -/
def canonicalTubeRadiusPoint (K : KnotType.Representative) : PositiveTubeRadius K :=
  ⟨tubeRadius K, tubeRadius_pos K, le_rfl⟩

/-- Concrete actual normal-circle coordinates on the punctured closed tube. -/
def normalAnnulusCoordinates (K : KnotType.Representative) :
    C(PositiveTubeRadius K × Circle, PuncturedFiberDomain K) where
  toFun p := ⟨(p.1 : ℝ) • KnotBoundaryTorus.circleCoordinates p.2, by
    constructor
    · apply smul_ne_zero p.1.property.1.ne'
      apply norm_ne_zero_iff.mp
      rw [KnotBoundaryTorus.circleCoordinates_norm]
      norm_num
    · rw [norm_smul, KnotBoundaryTorus.circleCoordinates_norm, mul_one,
        Real.norm_of_nonneg p.1.property.1.le]
      exact p.1.property.2⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_fst).smul
      (KnotBoundaryTorus.circleCoordinates_contMDiff.continuous.comp continuous_snd)).subtype_mk _

/-- The actual normal annulus maps into the actual open complement. -/
def normalAnnulusMap (K : KnotType.Representative) (s : Circle) :
    C(PositiveTubeRadius K × Circle, KnotComplement.Complement K) :=
  (puncturedNormalFiberMap K s).comp (normalAnnulusCoordinates K)

@[simp] theorem normalAnnulusMap_apply_coe (K : KnotType.Representative)
    (s : Circle) (r : PositiveTubeRadius K) (z : Circle) :
    (normalAnnulusMap K s (r, z) : KnotType.S3) =
      tubeMap K (s, (r : ℝ) • KnotBoundaryTorus.circleCoordinates z) := rfl

/-- At its original radius this annulus is exactly the existing canonical meridian map. -/
@[simp] theorem normalAnnulusMap_at_boundary (K : KnotType.Representative)
    (s z : Circle) :
    normalAnnulusMap K s (canonicalTubeRadiusPoint K, z) = KnotBoundaryTorus.meridian K s z := rfl

end KnotHolonomy.Handoff20261011.TargetCanonicalMeridian

namespace KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Frame

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame
open TargetConvention

local notation "M" => TwoTermRationalNumerator.ambientPlaneMirror

private theorem inner_two (u v : E2) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  ring

@[simp] theorem target_ambientPosition_mirror (m : ℕ) (z : Circle) :
    ambientPosition (targetRepresentative m) z =
      M (ambientPosition (sourceEndpointRepresentative m) z) := by
  exact congrArg Subtype.val (targetRepresentative_literal_mirror m z)

theorem target_angularTangent_mirror (m : ℕ) (z : Circle) :
    angularTangent (targetRepresentative m) z =
      M (angularTangent (sourceEndpointRepresentative m) z) := by
  have hp : ambientPosition (targetRepresentative m) =
      (M).toLinearIsometry.toContinuousLinearMap ∘ ambientPosition (sourceEndpointRepresentative m) := by
    funext z
    exact target_ambientPosition_mirror m z
  rw [angularTangent_eq_mvfderiv, hp,
    mvfderiv_comp z
      (((M).toLinearIsometry.toContinuousLinearMap.contMDiff (n := ∞) (ambientPosition (sourceEndpointRepresentative m) z)).mdifferentiableAt (by simp))
      ((ambientPosition_contMDiff (sourceEndpointRepresentative m) z).mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv, (M).toLinearIsometry.toContinuousLinearMap.fderiv]
  rw [angularTangent_eq_mvfderiv]
  rfl

@[simp] theorem target_angularTangent_norm (m : ℕ) (z : Circle) :
    ‖angularTangent (targetRepresentative m) z‖ =
      ‖angularTangent (sourceEndpointRepresentative m) z‖ := by
  rw [target_angularTangent_mirror, (M).norm_map]

@[simp] theorem target_unitTangent_mirror (m : ℕ) (z : Circle) :
    unitTangent (targetRepresentative m) z =
      M (unitTangent (sourceEndpointRepresentative m) z) := by
  rw [unitTangent, target_angularTangent_norm, target_angularTangent_mirror,
    unitTangent, map_smul]

theorem mirror_normalPlane_mem (m : ℕ) (z : Circle) (v : E4) :
    M v ∈ normalPlane (targetRepresentative m) z ↔
      v ∈ normalPlane (sourceEndpointRepresentative m) z := by
  rw [normalPlane_mem_iff, normalPlane_mem_iff,
    target_ambientPosition_mirror, target_angularTangent_mirror,
    (M).inner_map_map, (M).inner_map_map]

/-- The actual reflection restricted to the native normal planes. -/
def normalPlaneMirror (m : ℕ) (z : Circle) :
    normalPlane (sourceEndpointRepresentative m) z ≃ₗᵢ[ℝ]
      normalPlane (targetRepresentative m) z :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (M).toLinearEquiv.toLinearMap.domRestrict
          (normalPlane (sourceEndpointRepresentative m) z) |>.codRestrict
          (normalPlane (targetRepresentative m) z)
          (fun v => (mirror_normalPlane_mem m z v).mpr v.property)
      norm_map' := fun v => (M).norm_map v }
    (by
      intro w
      refine ⟨⟨(M).symm (w : E4), ?_⟩, ?_⟩
      · apply (mirror_normalPlane_mem m z ((M).symm (w : E4))).mp
        simp only [(M).apply_symm_apply]
        exact w.property
      · apply Subtype.ext
        exact (M).apply_symm_apply (w : E4))

@[simp] theorem normalPlaneMirror_apply_coe (m : ℕ) (z : Circle)
    (v : normalPlane (sourceEndpointRepresentative m) z) :
    (normalPlaneMirror m z v : E4) = M (v : E4) := rfl

/-- Native coordinates of the reflected actual source frame in the target's canonical frame. -/
def normalCoordinateTransition (m : ℕ) (z : Circle) : E2 ≃ₗᵢ[ℝ] E2 :=
  ((normalFrame (sourceEndpointRepresentative m) z).trans (normalPlaneMirror m z)).trans
    (normalFrame (targetRepresentative m) z).symm

/-- Applying the actual target normal directions recovers the reflected source vector. -/
theorem normalCoordinateTransition_commutes (m : ℕ) (z : Circle) (v : E2) :
    normalDirections (targetRepresentative m) z (normalCoordinateTransition m z v) =
      M (normalDirections (sourceEndpointRepresentative m) z v) := by
  have h := (normalFrame (targetRepresentative m) z).apply_symm_apply
    (normalPlaneMirror m z (normalFrame (sourceEndpointRepresentative m) z v))
  exact congrArg Subtype.val h


/-- Columns are the actual reflected source normals in native target normal coordinates. -/
def normalCoordinateMatrix (m : ℕ) (z : Circle) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => normalCoordinateTransition m z (PiLp.single 2 j 1) i

/-- Exact determinant change for the last two actual ambient frame vectors. -/
theorem rowFrame_two_normal_change_det (u v w d : E4) (a b c e : ℝ) :
    (KnotNormalOrientation.rowFrame u v (a • w + b • d) (c • w + e • d)).det =
      (a * e - b * c) * (KnotNormalOrientation.rowFrame u v w d).det := by
  simp only [KnotNormalOrientation.det_rowFrame]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
    cofactorCross, minor3]
  ring

/-- The native target-coordinate matrix is actually orthogonal. -/
theorem normalCoordinateMatrix_transpose_mul_self (m : ℕ) (z : Circle) :
    (normalCoordinateMatrix m z).transpose * normalCoordinateMatrix m z = 1 := by
  ext i j
  have h := (normalCoordinateTransition m z).inner_map_map
    (PiLp.single 2 i 1) (PiLp.single 2 j 1)
  rw [inner_two, inner_two] at h
  fin_cases i <;> fin_cases j <;>
    simpa [normalCoordinateMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_succ, PiLp.single_apply] using h

/-- Reflection reverses the actual normal-plane orientation in the target canonical frame. -/
theorem normalCoordinateMatrix_det (m : ℕ) (z : Circle) :
    (normalCoordinateMatrix m z).det = -1 := by
  have h0 := normalCoordinateTransition_commutes m z (PiLp.single 2 (0 : Fin 2) 1)
  have h1 := normalCoordinateTransition_commutes m z (PiLp.single 2 (1 : Fin 2) 1)
  simp only [normalDirections_apply, PiLp.single_apply] at h0 h1
  norm_num at h0 h1
  have hdet : (KnotNormalOrientation.rowFrame
      (ambientPosition (targetRepresentative m) z)
      (unitTangent (targetRepresentative m) z)
      (M (unitNormal (sourceEndpointRepresentative m) z))
      (M (secondNormal (sourceEndpointRepresentative m) z))).det = -1 := by
    rw [target_ambientPosition_mirror, target_unitTangent_mirror,
      TargetPeripheralTransport.mirror_rowFrame_det, KnotNormalOrientation.unitFrame_det]
  rw [← h0, ← h1, rowFrame_two_normal_change_det, KnotNormalOrientation.unitFrame_det,
    mul_one] at hdet
  simpa [normalCoordinateMatrix, Matrix.det_fin_two, mul_comm] using hdet

/-- The first reflected source normal's actual target coordinates. -/
def firstNormalCoordinates (m : ℕ) (z : Circle) : E2 :=
  normalCoordinateTransition m z (PiLp.single 2 (0 : Fin 2) 1)

@[simp] theorem firstNormalCoordinates_norm (m : ℕ) (z : Circle) :
    ‖firstNormalCoordinates m z‖ = 1 := by
  rw [firstNormalCoordinates, (normalCoordinateTransition m z).norm_map]
  simp [PiLp.norm_single]

/-- The actual first source normal, reflected into the canonical target frame. -/
theorem reflected_firstNormal_eq (m : ℕ) (z : Circle) :
    M (unitNormal (sourceEndpointRepresentative m) z) =
      (firstNormalCoordinates m z 0) • unitNormal (targetRepresentative m) z +
        (firstNormalCoordinates m z 1) • secondNormal (targetRepresentative m) z := by
  symm
  simpa [firstNormalCoordinates, normalDirections_apply, PiLp.single_apply] using
    normalCoordinateTransition_commutes m z (PiLp.single 2 (0 : Fin 2) 1)

/-- The second source normal has the exact orientation-reversing coordinates `(b,-a)`. -/
theorem secondNormalCoordinates_eq (m : ℕ) (z : Circle) :
    normalCoordinateTransition m z (PiLp.single 2 (1 : Fin 2) 1) =
      WithLp.toLp 2 ![firstNormalCoordinates m z 1, -(firstNormalCoordinates m z 0)] := by
  let e := firstNormalCoordinates m z
  let f := normalCoordinateTransition m z (PiLp.single 2 (1 : Fin 2) 1)
  have hu : e 0 * e 0 + e 1 * e 1 = 1 := by
    have h := (normalCoordinateTransition m z).inner_map_map
      (PiLp.single 2 (0 : Fin 2) 1) (PiLp.single 2 (0 : Fin 2) 1)
    rw [inner_two, inner_two] at h
    norm_num [PiLp.single_apply] at h
    simpa [e, firstNormalCoordinates] using h
  have ho : e 0 * f 0 + e 1 * f 1 = 0 := by
    have h := (normalCoordinateTransition m z).inner_map_map
      (PiLp.single 2 (0 : Fin 2) 1) (PiLp.single 2 (1 : Fin 2) 1)
    rw [inner_two, inner_two] at h
    norm_num [PiLp.single_apply] at h
    simpa [e, f, firstNormalCoordinates] using h
  have hd : e 0 * f 1 - e 1 * f 0 = -1 := by
    simpa [e, f, firstNormalCoordinates, normalCoordinateMatrix,
      Matrix.det_fin_two, mul_comm] using normalCoordinateMatrix_det m z
  have hf0 : f 0 = e 1 := by
    calc
      f 0 = (e 0 * e 0 + e 1 * e 1) * f 0 := by rw [hu, one_mul]
      _ = e 0 * (e 0 * f 0 + e 1 * f 1) - e 1 * (e 0 * f 1 - e 1 * f 0) := by ring
      _ = e 1 := by rw [ho, hd]; ring
  have hf1 : f 1 = -(e 0) := by
    calc
      f 1 = (e 0 * e 0 + e 1 * e 1) * f 1 := by rw [hu, one_mul]
      _ = e 1 * (e 0 * f 0 + e 1 * f 1) + e 0 * (e 0 * f 1 - e 1 * f 0) := by ring
      _ = -(e 0) := by rw [ho, hd]; ring
  ext i
  fin_cases i
  · exact hf0
  · exact hf1

/-- The reflected second source normal in the native canonical target frame. -/
theorem reflected_secondNormal_eq (m : ℕ) (z : Circle) :
    M (secondNormal (sourceEndpointRepresentative m) z) =
      (firstNormalCoordinates m z 1) • unitNormal (targetRepresentative m) z +
        (-(firstNormalCoordinates m z 0)) • secondNormal (targetRepresentative m) z := by
  have h := normalCoordinateTransition_commutes m z (PiLp.single 2 (1 : Fin 2) 1)
  rw [secondNormalCoordinates_eq] at h
  simpa [normalDirections_apply, PiLp.single_apply] using h.symm

/-- The complete actual normal-coordinate transition is anti-linear in real coordinates. -/
theorem normalCoordinateTransition_apply (m : ℕ) (z : Circle) (v : E2) :
    normalCoordinateTransition m z v =
      WithLp.toLp 2 ![firstNormalCoordinates m z 0 * v 0 + firstNormalCoordinates m z 1 * v 1,
        firstNormalCoordinates m z 1 * v 0 - firstNormalCoordinates m z 0 * v 1] := by
  have hv : v = v 0 • PiLp.single 2 (0 : Fin 2) 1 +
      v 1 • PiLp.single 2 (1 : Fin 2) 1 := by
    ext i
    fin_cases i <;> simp [PiLp.single_apply]
  rw [hv, map_add, map_smul, map_smul, secondNormalCoordinates_eq]
  ext i
  fin_cases i <;> simp [firstNormalCoordinates, PiLp.single_apply] <;> ring

/-- The phase comes from the actual first reflected source normal, hence is a genuine unit circle point. -/
def reflectionPhase (m : ℕ) (z : Circle) : Circle :=
  ⟨Complex.orthonormalBasisOneI.repr.symm (firstNormalCoordinates m z),
    mem_sphere_zero_iff_norm.mpr (by
      rw [Complex.orthonormalBasisOneI.repr.symm.norm_map, firstNormalCoordinates_norm])⟩

@[simp] theorem reflectionPhase_circleCoordinates (m : ℕ) (z : Circle) :
    KnotBoundaryTorus.circleCoordinates (reflectionPhase m z) = firstNormalCoordinates m z := by
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply _

@[simp] theorem reflectionPhase_re (m : ℕ) (z : Circle) :
    (reflectionPhase m z : ℂ).re = firstNormalCoordinates m z 0 := by
  have h := congrArg (fun v : E2 => v 0) (reflectionPhase_circleCoordinates m z)
  simpa [KnotBoundaryTorus.circleCoordinates_eq_re_im] using h

@[simp] theorem reflectionPhase_im (m : ℕ) (z : Circle) :
    (reflectionPhase m z : ℂ).im = firstNormalCoordinates m z 1 := by
  have h := congrArg (fun v : E2 => v 1) (reflectionPhase_circleCoordinates m z)
  simpa [KnotBoundaryTorus.circleCoordinates_eq_re_im] using h

/-- Actual unit-circle coordinates transform by phase times complex conjugation. -/
theorem normalCoordinateTransition_circleCoordinates (m : ℕ) (s z : Circle) :
    normalCoordinateTransition m s (KnotBoundaryTorus.circleCoordinates z) =
      KnotBoundaryTorus.circleCoordinates (reflectionPhase m s * z⁻¹) := by
  rw [normalCoordinateTransition_apply, KnotBoundaryTorus.circleCoordinates_eq_re_im,
    KnotBoundaryTorus.circleCoordinates_eq_re_im, Circle.coe_mul, Circle.coe_inv_eq_conj]
  ext i
  fin_cases i <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- The actual radial source normal circle becomes the target circle with the proved phase/conjugation. -/
theorem reflected_radial_normalDirections (m : ℕ) (s z : Circle) (r : ℝ) :
    M (normalDirections (sourceEndpointRepresentative m) s
      (r • KnotBoundaryTorus.circleCoordinates z)) =
      normalDirections (targetRepresentative m) s
        (r • KnotBoundaryTorus.circleCoordinates (reflectionPhase m s * z⁻¹)) := by
  rw [← normalCoordinateTransition_commutes, map_smul,
    normalCoordinateTransition_circleCoordinates]

end KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Frame

namespace KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Annular
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- Positive radii inside one proved closed tube radius. -/
abbrev AnnularRadius (R : ℝ) := ↥(Ioc (0 : ℝ) R)

/-- The literal straight radial joining path stays positive and within the radius. -/
def radialPath {R : ℝ} (r₀ r₁ : AnnularRadius R) : Path r₀ r₁ where
  toFun t := ⟨Path.segment (r₀ : ℝ) (r₁ : ℝ) t,
    (convex_Ioc (𝕜 := ℝ) 0 R).segment_subset r₀.property r₁.property
      (lineMap_mem_segment ℝ (r₀ : ℝ) (r₁ : ℝ) t.property)⟩
  continuous_toFun := (Path.segment (r₀ : ℝ) (r₁ : ℝ)).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment (r₀ : ℝ) (r₁ : ℝ)).source
  target' := Subtype.ext (Path.segment (r₀ : ℝ) (r₁ : ℝ)).target

/-- This is the literal unit phase and radius joining path, with no homotopy input. -/
def annularJoiningPath {R : ℝ} (r₀ r₁ : AnnularRadius R) (u : Circle) :
    Path (r₀, u) (r₁, (1 : Circle)) :=
  (radialPath r₀ r₁).prod (Circle.path u 1)

variable {R : ℝ} {X : Type*} [TopologicalSpace X]

/-- Normal-circle map reflected by conjugation and a fixed unit phase. -/
def phaseInverseCircleMap (f : C(AnnularRadius R × Circle, X))
    (r : AnnularRadius R) (u : Circle) : C(Circle, X) where
  toFun z := f (r, u * z⁻¹)
  continuous_toFun := f.continuous.comp (continuous_const.prodMk
    (continuous_const.mul continuous_inv))

/-- The explicit annulus homotopy rotates phase u to 1 and joins positive radii. -/
def phaseRadiusHomotopy (f : C(AnnularRadius R × Circle, X))
    (r₀ r₁ : AnnularRadius R) (u : Circle) :
    (phaseInverseCircleMap f r₀ u).Homotopy (phaseInverseCircleMap f r₁ 1) where
  toFun q := f (radialPath r₀ r₁ q.1, Circle.path u 1 q.1 * q.2⁻¹)
  continuous_toFun := f.continuous.comp
    (((radialPath r₀ r₁).continuous.comp continuous_fst).prodMk
      (((Circle.path u 1).continuous.comp continuous_fst).mul
        (continuous_snd.inv)))
  map_zero_left z := by simp [phaseInverseCircleMap]
  map_one_left z := by simp [phaseInverseCircleMap]

/-- The moving basepoint is the actual mapped annular joining path. -/
theorem phaseRadiusHomotopy_evalAt_one (f : C(AnnularRadius R × Circle, X))
    (r₀ r₁ : AnnularRadius R) (u : Circle) :
    ((phaseRadiusHomotopy f r₀ r₁ u).evalAt 1).cast
        (by simp [phaseInverseCircleMap]) (by simp [phaseInverseCircleMap]) =
      (annularJoiningPath r₀ r₁ u).map f.continuous := by
  ext t
  change f (radialPath r₀ r₁ t, Circle.path u 1 t * (1 : Circle)⁻¹) =
    f (radialPath r₀ r₁ t, Circle.path u 1 t)
  simp

/-- Conjugation is literally reversal of the frozen positive Circle loop. -/
theorem positiveLoop_inv_eq_symm (t : I) :
    (positiveLoop t)⁻¹ = positiveLoop.symm t := by
  change (Circle.exp (2 * Real.pi * (t : ℝ)))⁻¹ =
    Circle.exp (2 * Real.pi * (1 - (t : ℝ)))
  rw [← Circle.exp_neg]
  have he : 2 * Real.pi * (1 - (t : ℝ)) =
      -(2 * Real.pi * (t : ℝ)) + 2 * Real.pi := by ring
  rw [he, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- In the actual complex coordinates the inverse is actual conjugation. -/
theorem phase_inverse_coe (u z : Circle) :
    ((u * z⁻¹ : Circle) : ℂ) = (u : ℂ) * star (z : ℂ) := by
  rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
  rfl

/-- The unchanged positive circle mapped at one actual radius. -/
def radiusCircleMap (f : C(AnnularRadius R × Circle, X))
    (r : AnnularRadius R) : C(Circle, X) where
  toFun z := f (r, z)
  continuous_toFun := f.continuous.comp (continuous_const.prodMk continuous_id)

/-- The reflected literal annular loop starts at phase u. -/
def reflectedAnnularLoop (f : C(AnnularRadius R × Circle, X))
    (r : AnnularRadius R) (u : Circle) : Path (f (r, u)) (f (r, u)) :=
  (positiveLoop.map (phaseInverseCircleMap f r u).continuous).cast
    (by simp [phaseInverseCircleMap]) (by simp [phaseInverseCircleMap])

/-- The original positive loop at the target radius; it is not redefined by a source image. -/
def annularPositiveLoop (f : C(AnnularRadius R × Circle, X))
    (r : AnnularRadius R) : Path (f (r, (1 : Circle))) (f (r, (1 : Circle))) :=
  positiveLoop.map (radiusCircleMap f r).continuous

/-- The actual joining path, with the literal phase and radial formulas. -/
def mappedAnnularJoiningPath (f : C(AnnularRadius R × Circle, X))
    (r₀ r₁ : AnnularRadius R) (u : Circle) : Path (f (r₀, u)) (f (r₁, (1 : Circle))) :=
  (annularJoiningPath r₀ r₁ u).map f.continuous

/-- The terminal reflected circle is literally the reverse of the unchanged positive loop. -/
theorem reflectedAnnularLoop_one_eq_symm (f : C(AnnularRadius R × Circle, X))
    (r : AnnularRadius R) : reflectedAnnularLoop f r 1 = (annularPositiveLoop f r).symm := by
  ext t
  change f (r, (1 : Circle) * (positiveLoop t)⁻¹) = f (r, positiveLoop.symm t)
  rw [one_mul, positiveLoop_inv_eq_symm]

/-- Free homotopy produces conjugation by its actual moving basepoint path. -/
theorem free_homotopy_loop_conjugation
    {Y : Type*} [TopologicalSpace Y] {f g : C(Y, X)}
    (F : f.Homotopy g) {x : Y} (p : Path x x) :
    (p.map f.continuous).Homotopic
      (((F.evalAt x).trans (p.map g.continuous)).trans (F.evalAt x).symm) := by
  let α := F.evalAt x
  let ℓ₀ := p.map f.continuous
  have hcancel : ((ℓ₀.trans α).trans α.symm).Homotopic ℓ₀ :=
    ((Path.Homotopic.trans_assoc ℓ₀ α α.symm).trans
      ((Path.Homotopic.refl ℓ₀).hcomp (Path.Homotopic.trans_symm α))).trans
      (Path.Homotopic.trans_refl ℓ₀)
  exact hcancel.symm.trans
    ((Path.Homotopic.map_trans_evalAt F p).hcomp (Path.Homotopic.refl α.symm))

/-- Exact based annular conjugation to the inverse of the original positive loop. -/
theorem reflectedAnnularLoop_homotopic (f : C(AnnularRadius R × Circle, X))
    (r₀ r₁ : AnnularRadius R) (u : Circle) :
    (reflectedAnnularLoop f r₀ u).Homotopic
      (((mappedAnnularJoiningPath f r₀ r₁ u).trans (annularPositiveLoop f r₁).symm).trans
        (mappedAnnularJoiningPath f r₀ r₁ u).symm) := by
  let F := phaseRadiusHomotopy f r₀ r₁ u
  have h₀ : f (r₀, u) = phaseInverseCircleMap f r₀ u 1 := by simp [phaseInverseCircleMap]
  have h₁ : f (r₁, (1 : Circle)) = phaseInverseCircleMap f r₁ 1 1 := by simp [phaseInverseCircleMap]
  have h := (free_homotopy_loop_conjugation F positiveLoop).pathCast h₀ h₀
  rw [Path.cast_trans _ _ h₀ h₁ h₀,
    Path.cast_trans _ _ h₀ h₁ h₁, Path.cast_symm] at h
  have hα : (F.evalAt 1).cast h₀ h₁ = mappedAnnularJoiningPath f r₀ r₁ u :=
    phaseRadiusHomotopy_evalAt_one f r₀ r₁ u
  change (reflectedAnnularLoop f r₀ u).Homotopic
    ((((F.evalAt 1).cast h₀ h₁).trans (reflectedAnnularLoop f r₁ 1)).trans
      ((F.evalAt 1).cast h₀ h₁).symm) at h
  rw [hα, reflectedAnnularLoop_one_eq_symm] at h
  exact h

/-- The same literal annulus joins the original positive circles at two radii.
This is used before reflection to shrink the source to a common small radius. -/
theorem annularPositiveLoop_radius_homotopic (f : C(AnnularRadius R × Circle, X))
    (r₀ r₁ : AnnularRadius R) :
    (annularPositiveLoop f r₀).Homotopic
      (((mappedAnnularJoiningPath f r₀ r₁ 1).trans (annularPositiveLoop f r₁)).trans
        (mappedAnnularJoiningPath f r₀ r₁ 1).symm) := by
  have h := (reflectedAnnularLoop_homotopic f r₀ r₁ 1).symm₂
  rw [reflectedAnnularLoop_one_eq_symm, Path.symm_symm] at h
  simp only [Path.trans_symm, Path.symm_symm] at h
  exact h.trans (Path.Homotopic.trans_assoc _ _ _).symm


/-- General quotient consumer; the annulus producer below supplies h without any certificate input. -/
theorem fundamental_group_transport_of_conjugation
    {x₀ x₁ : X} (α : Path x₀ x₁) (ℓ₀ : Path x₀ x₀) (ℓ₁ : Path x₁ x₁)
    (h : ℓ₀.Homotopic ((α.trans ℓ₁).trans α.symm)) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath α
      (FundamentalGroup.fromPath ⟦ℓ₀⟧) = FundamentalGroup.fromPath ⟦ℓ₁⟧ := by
  change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk α.symm)
    (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk ℓ₀)
      (Path.Homotopic.Quotient.mk α)) = Path.Homotopic.Quotient.mk ℓ₁
  have hclass : Path.Homotopic.Quotient.mk ℓ₀ =
      Path.Homotopic.Quotient.mk ((α.trans ℓ₁).trans α.symm) :=
    Path.Homotopic.Quotient.eq.mpr h
  rw [hclass]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk α)
      (Path.Homotopic.Quotient.mk ℓ₁))
    (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk α))
    (Path.Homotopic.Quotient.mk α)]
  simp only [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc]
  simp only [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]


/-- The exact annulus producer identifies the transported reflected loop with the inverse class. -/
theorem reflectedAnnularLoop_groupTransport (f : C(AnnularRadius R × Circle, X))
    (r₀ r₁ : AnnularRadius R) (u : Circle) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (mappedAnnularJoiningPath f r₀ r₁ u)
      (FundamentalGroup.fromPath ⟦reflectedAnnularLoop f r₀ u⟧) =
      (FundamentalGroup.fromPath ⟦annularPositiveLoop f r₁⟧)⁻¹ := by
  change FundamentalGroup.fundamentalGroupMulEquivOfPath (mappedAnnularJoiningPath f r₀ r₁ u)
      (FundamentalGroup.fromPath ⟦reflectedAnnularLoop f r₀ u⟧) =
      FundamentalGroup.fromPath ⟦(annularPositiveLoop f r₁).symm⟧
  exact fundamental_group_transport_of_conjugation _ _ _
    (reflectedAnnularLoop_homotopic f r₀ r₁ u)

/-- Source shrinking identifies the two unchanged positive loop classes after exact path transport. -/
theorem annularPositiveLoop_groupTransport (f : C(AnnularRadius R × Circle, X))
    (r₀ r₁ : AnnularRadius R) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (mappedAnnularJoiningPath f r₀ r₁ 1)
      (FundamentalGroup.fromPath ⟦annularPositiveLoop f r₀⟧) =
      FundamentalGroup.fromPath ⟦annularPositiveLoop f r₁⟧ :=
  fundamental_group_transport_of_conjugation _ _ _
    (annularPositiveLoop_radius_homotopic f r₀ r₁)


end KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Annular




namespace KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
open KnotHolonomy.Unknotting
open KnotHolonomy.Family
open TargetConvention
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood
open KnotExteriorPeripheralLoops
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Frame Annular

/-- The actual normalized source tube circle reflects to phase times the inverse target circle. -/
theorem tube_circle_mirror (m : ℕ) (s z : Circle) (r : ℝ) :
    tubeMap (targetRepresentative m)
      (s, r • KnotBoundaryTorus.circleCoordinates (reflectionPhase m s * z⁻¹)) =
    TwoTermRationalNumerator.spherePlaneMirror
      (tubeMap (sourceEndpointRepresentative m) (s, r • KnotBoundaryTorus.circleCoordinates z)) := by
  apply Subtype.ext
  change scale (r • KnotBoundaryTorus.circleCoordinates (reflectionPhase m s * z⁻¹)) •
      (ambientPosition (targetRepresentative m) s +
        normalDirections (targetRepresentative m) s
          (r • KnotBoundaryTorus.circleCoordinates (reflectionPhase m s * z⁻¹))) =
    TwoTermRationalNumerator.ambientPlaneMirror
      (scale (r • KnotBoundaryTorus.circleCoordinates z) •
        (ambientPosition (sourceEndpointRepresentative m) s +
          normalDirections (sourceEndpointRepresentative m) s
            (r • KnotBoundaryTorus.circleCoordinates z)))
  have hs : scale (r • KnotBoundaryTorus.circleCoordinates (reflectionPhase m s * z⁻¹)) =
      scale (r • KnotBoundaryTorus.circleCoordinates z) := by
    simp [scale, denominator, norm_smul]
  rw [hs, target_ambientPosition_mirror, ← reflected_radial_normalDirections]
  simp only [map_smul, map_add]

/-- Source's genuine annulus, mapped by the native literal reflection into the target complement. -/
def reflectedSourceAnnulus (m : ℕ) :
    C(PositiveTubeRadius (sourceEndpointRepresentative m) × Circle,
      KnotComplement.Complement (targetRepresentative m)) :=
  ⟨fun p => sourceEndpointTargetComplementDiffeomorph m
      (normalAnnulusMap (sourceEndpointRepresentative m) 1 p),
    (sourceEndpointTargetComplementDiffeomorph m).toHomeomorph.continuous.comp
      (normalAnnulusMap (sourceEndpointRepresentative m) 1).continuous⟩

def sourceCommonRadiusPoint (m : ℕ) : PositiveTubeRadius (sourceEndpointRepresentative m) :=
  ⟨commonMeridianRadius m, commonMeridianRadius_pos m, commonMeridianRadius_le_source m⟩

def targetCommonRadiusPoint (m : ℕ) : PositiveTubeRadius (targetRepresentative m) :=
  ⟨commonMeridianRadius m, commonMeridianRadius_pos m, commonMeridianRadius_le_target m⟩

/-- Exact common-radius bridge between the two different native normal frames. -/
theorem common_radius_reflection (m : ℕ) (z : Circle) :
    reflectedSourceAnnulus m (sourceCommonRadiusPoint m, z) =
      normalAnnulusMap (targetRepresentative m) 1
        (targetCommonRadiusPoint m, reflectionPhase m 1 * z⁻¹) := by
  apply Subtype.ext
  exact (tube_circle_mirror m 1 z (commonMeridianRadius m)).symm

/-- The original annular boundary loop is the existing canonical positive meridian, literally. -/
theorem annular_boundaryLoop_eq_canonical (K : KnotType.Representative) :
    annularPositiveLoop (normalAnnulusMap K 1) (canonicalTubeRadiusPoint K) =
      complementMeridianLoop K := by
  ext t
  rfl

/-- The full native source boundary loop, reflected by the genuine complement diffeomorphism. -/
theorem reflected_boundaryLoop_eq_map (m : ℕ) :
    annularPositiveLoop (reflectedSourceAnnulus m)
      (canonicalTubeRadiusPoint (sourceEndpointRepresentative m)) =
      (complementMeridianLoop (sourceEndpointRepresentative m)).map
        (sourceEndpointTargetComplementDiffeomorph m).toHomeomorph.continuous := by
  ext t
  rfl

/-- The common-radius ordinary source image loop is the actual phase-inverse target loop. -/
theorem common_radius_loop_bridge (m : ℕ) :
    annularPositiveLoop (reflectedSourceAnnulus m) (sourceCommonRadiusPoint m) =
      (reflectedAnnularLoop (normalAnnulusMap (targetRepresentative m) 1)
        (targetCommonRadiusPoint m) (reflectionPhase m 1)).cast
        (by simpa using common_radius_reflection m 1)
        (by simpa using common_radius_reflection m 1) := by
  apply Path.ext
  funext t
  exact common_radius_reflection m (KnotHolonomy.Topology.CircleFundamentalGroup.positiveLoop t)

end KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
namespace KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Family
open TargetConvention KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood
open KnotExteriorPeripheralLoops KnotExterior
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Frame Annular

/-- Glue two actual basepoint paths, preserving based homotopies and their concatenation order. -/
theorem glue_conjugation_homotopies
    {X : Type*} [TopologicalSpace X] {x y z : X}
    (α : Path x y) (β : Path y z)
    (ℓ₀ : Path x x) (ℓmid : Path y y) (ℓ₁ : Path z z)
    (h₀ : ℓ₀.Homotopic ((α.trans ℓmid).trans α.symm))
    (h₁ : ℓmid.Homotopic ((β.trans ℓ₁).trans β.symm)) :
    ℓ₀.Homotopic (((α.trans β).trans ℓ₁).trans (α.trans β).symm) := by
  have hins := ((Path.Homotopic.refl α).hcomp h₁).hcomp (Path.Homotopic.refl α.symm)
  have hassoc₁ := (Path.Homotopic.trans_assoc α (β.trans ℓ₁) β.symm).symm.hcomp
    (Path.Homotopic.refl α.symm)
  have hassoc₂ := ((Path.Homotopic.trans_assoc α β ℓ₁).symm.hcomp
    (Path.Homotopic.refl β.symm)).hcomp (Path.Homotopic.refl α.symm)
  have hassoc₃ := Path.Homotopic.trans_assoc ((α.trans β).trans ℓ₁) β.symm α.symm
  simpa only [Path.trans_symm] using
    h₀.trans (hins.trans (hassoc₁.trans (hassoc₂.trans hassoc₃)))

/-- The exact common-radius basepoint equality supplied by the actual normal-frame reflection. -/
theorem common_radius_basepoint_eq (m : ℕ) :
    reflectedSourceAnnulus m (sourceCommonRadiusPoint m, (1 : Circle)) =
      normalAnnulusMap (targetRepresentative m) 1
        (targetCommonRadiusPoint m, reflectionPhase m 1) := by
  simpa using common_radius_reflection m 1

/-- First actual annular leg: shrink the native source radius, then reflect this path. -/
def reflectedSourceRadialPath (m : ℕ) :
    Path (reflectedSourceAnnulus m (canonicalTubeRadiusPoint (sourceEndpointRepresentative m), 1))
      (reflectedSourceAnnulus m (sourceCommonRadiusPoint m, 1)) :=
  mappedAnnularJoiningPath (reflectedSourceAnnulus m)
    (canonicalTubeRadiusPoint (sourceEndpointRepresentative m)) (sourceCommonRadiusPoint m) 1

/-- Second actual annular leg: join the proved reflected phase to 1 inside the target's own tube. -/
def targetPhaseRadialPath (m : ℕ) :
    Path (reflectedSourceAnnulus m (sourceCommonRadiusPoint m, 1))
      (exteriorInclusion (targetRepresentative m) (boundaryPoint (targetRepresentative m))) :=
  (mappedAnnularJoiningPath (normalAnnulusMap (targetRepresentative m) 1)
    (targetCommonRadiusPoint m) (canonicalTubeRadiusPoint (targetRepresentative m))
      (reflectionPhase m 1)).cast (common_radius_basepoint_eq m) rfl

/-- The precise two-annulus joining path between reflected-source and unchanged target canonical basepoints. -/
def canonicalMeridianJoiningPath (m : ℕ) :
    Path (sourceEndpointTargetComplementDiffeomorph m
      (exteriorInclusion (sourceEndpointRepresentative m) (boundaryPoint (sourceEndpointRepresentative m))))
      (exteriorInclusion (targetRepresentative m) (boundaryPoint (targetRepresentative m))) :=
  (reflectedSourceRadialPath m).trans (targetPhaseRadialPath m)

/-- The actual phase-inverse common-radius loop joins the native target canonical inverse meridian. -/
theorem common_radius_target_homotopic (m : ℕ) :
    (annularPositiveLoop (reflectedSourceAnnulus m) (sourceCommonRadiusPoint m)).Homotopic
      (((targetPhaseRadialPath m).trans (complementMeridianLoop (targetRepresentative m)).symm).trans
        (targetPhaseRadialPath m).symm) := by
  have h := (reflectedAnnularLoop_homotopic (normalAnnulusMap (targetRepresentative m) 1)
    (targetCommonRadiusPoint m) (canonicalTubeRadiusPoint (targetRepresentative m))
      (reflectionPhase m 1)).pathCast (common_radius_basepoint_eq m) (common_radius_basepoint_eq m)
  rw [Path.cast_trans _ _ (common_radius_basepoint_eq m) rfl (common_radius_basepoint_eq m),
    Path.cast_trans _ _ (common_radius_basepoint_eq m) rfl rfl, Path.cast_symm] at h
  change ((reflectedAnnularLoop (normalAnnulusMap (targetRepresentative m) 1)
      (targetCommonRadiusPoint m) (reflectionPhase m 1)).cast
        (common_radius_basepoint_eq m) (common_radius_basepoint_eq m)).Homotopic
    (((targetPhaseRadialPath m).trans
      (annularPositiveLoop (normalAnnulusMap (targetRepresentative m) 1)
        (canonicalTubeRadiusPoint (targetRepresentative m))).symm).trans
      (targetPhaseRadialPath m).symm) at h
  rw [← common_radius_loop_bridge, annular_boundaryLoop_eq_canonical] at h
  exact h

/-- Native ordinary-loop identification with its actual explicit annular joining path.
No homotopy, orientation-calibration, or desired meridian equality is assumed. -/
theorem canonical_reflected_meridian_homotopic (m : ℕ) :
    ((complementMeridianLoop (sourceEndpointRepresentative m)).map
      (sourceEndpointTargetComplementDiffeomorph m).toHomeomorph.continuous).Homotopic
      (((canonicalMeridianJoiningPath m).trans (complementMeridianLoop (targetRepresentative m)).symm).trans
        (canonicalMeridianJoiningPath m).symm) := by
  have h₀ := annularPositiveLoop_radius_homotopic (reflectedSourceAnnulus m)
    (canonicalTubeRadiusPoint (sourceEndpointRepresentative m)) (sourceCommonRadiusPoint m)
  have h := glue_conjugation_homotopies (reflectedSourceRadialPath m) (targetPhaseRadialPath m)
    _ _ (complementMeridianLoop (targetRepresentative m)).symm h₀ (common_radius_target_homotopic m)
  rw [reflected_boundaryLoop_eq_map] at h
  exact h

/-- The canonical source endpoint meridian maps to the inverse unchanged target meridian class,
after transport along exactly the two-annulus joining path proved above. -/
theorem canonical_reflected_meridian_groupTransport (m : ℕ) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (canonicalMeridianJoiningPath m)
      (FundamentalGroup.fromPath ⟦(complementMeridianLoop (sourceEndpointRepresentative m)).map
        (sourceEndpointTargetComplementDiffeomorph m).toHomeomorph.continuous⟧) =
      (complementMeridian (targetRepresentative m))⁻¹ := by
  change FundamentalGroup.fundamentalGroupMulEquivOfPath (canonicalMeridianJoiningPath m)
      (FundamentalGroup.fromPath ⟦(complementMeridianLoop (sourceEndpointRepresentative m)).map
        (sourceEndpointTargetComplementDiffeomorph m).toHomeomorph.continuous⟧) =
      FundamentalGroup.fromPath ⟦(complementMeridianLoop (targetRepresentative m)).symm⟧
  exact fundamental_group_transport_of_conjugation _ _ _ (canonical_reflected_meridian_homotopic m)

end KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
namespace KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
open KnotHolonomy.Family TargetConvention KnotExteriorPeripheralLoops KnotExterior

/-- Native complement-induced equivalence followed by the exact canonical-meridian annular path.
Its domain and codomain retain both existing canonical peripheral basepoints. -/
def canonicalEndpointTargetGroupEquiv (m : ℕ) :
    ComplementGroup (sourceEndpointRepresentative m) ≃* ComplementGroup (targetRepresentative m) :=
  (KnotComplement.groupEquivOfHomeomorph
    (sourceEndpointTargetComplementDiffeomorph m).toHomeomorph
      (exteriorInclusion (sourceEndpointRepresentative m) (boundaryPoint (sourceEndpointRepresentative m)))).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (canonicalMeridianJoiningPath m))

/-- Exact canonical positive-meridian sign comparison for the literal source endpoint reflection.
No arbitrary joining path or transported replacement meridian defines the target. -/
theorem canonicalEndpointTargetGroupEquiv_meridian (m : ℕ) :
    canonicalEndpointTargetGroupEquiv m (complementMeridian (sourceEndpointRepresentative m)) =
      (complementMeridian (targetRepresentative m))⁻¹ := by
  change FundamentalGroup.fundamentalGroupMulEquivOfPath (canonicalMeridianJoiningPath m)
      (FundamentalGroup.fromPath ⟦(complementMeridianLoop (sourceEndpointRepresentative m)).map
        (sourceEndpointTargetComplementDiffeomorph m).toHomeomorph.continuous⟧) =
      (complementMeridian (targetRepresentative m))⁻¹
  exact canonical_reflected_meridian_groupTransport m

end KnotHolonomy.Handoff20261011.TargetCanonicalMeridian