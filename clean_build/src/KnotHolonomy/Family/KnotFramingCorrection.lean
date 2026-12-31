import KnotHolonomy.Family.KnotExteriorPeripheralLoops
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Actual integer framing rotations and actual boundary slopes

The common source order remains (longitude, meridian). Integer correction n is
literally z -> (z,z^(-n)). Actual normal rotations preserve the existing radius
and tube image; no zero-framing or preferred-longitude assertion is made here.
-/
noncomputable section
open Set Function Filter Topology Manifold CategoryTheory
open scoped unitInterval Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
namespace KnotHolonomy.Family.KnotFramingCorrection
open KnotHolonomy.Unknotting.KnotType
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood
open KnotBoundaryTorus KnotExterior KnotExteriorRetraction KnotExteriorPeripheralLoops KnotNormalOrientation
open KnotHolonomy.Topology.CircleFundamentalGroup

local instance : ChartedSpace (KnotTubeMap.E1 × E2) Source :=
  inferInstanceAs (ChartedSpace (ModelProd KnotTubeMap.E1 E2) Source)

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The literal actual normal-plane rotation in the existing (1,I) coordinates. -/
def normalRotate (u : Circle) (v : E2) : E2 :=
  Complex.orthonormalBasisOneI.repr ((u : ℂ) * Complex.orthonormalBasisOneI.repr.symm v)

@[simp] theorem normalRotate_one (v : E2) : normalRotate 1 v = v := by
  rw [normalRotate, Circle.coe_one, one_mul]
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply v
@[simp] theorem normalRotate_zero (u : Circle) : normalRotate u 0 = 0 := by simp [normalRotate]

theorem normalRotate_mul (u w : Circle) (v : E2) :
    normalRotate u (normalRotate w v) = normalRotate (u * w) v := by
  simp [normalRotate, mul_assoc]

theorem normalRotate_smul (u : Circle) (a : ℝ) (v : E2) :
    normalRotate u (a • v) = a • normalRotate u v := by
  unfold normalRotate
  rw [map_smul, mul_smul_comm, map_smul]

@[simp] theorem normalRotate_norm (u : Circle) (v : E2) : ‖normalRotate u v‖ = ‖v‖ := by
  rw [normalRotate, Complex.orthonormalBasisOneI.repr.norm_map, norm_mul,
    Circle.norm_coe, one_mul, Complex.orthonormalBasisOneI.repr.symm.norm_map]

theorem normalRotate_coordinates (u : Circle) (v : E2) :
    normalRotate u v = WithLp.toLp 2
      ![(u : ℂ).re * v 0 - (u : ℂ).im * v 1,
        (u : ℂ).im * v 0 + (u : ℂ).re * v 1] := by
  ext i
  fin_cases i <;> simp [normalRotate, Complex.orthonormalBasisOneI_repr_symm_apply]
  all_goals ring

/-- The literal rotation is an actual real linear isometry. -/
def normalRotationIsometry (u : Circle) : E2 →ₗᵢ[ℝ] E2 where
  toFun := normalRotate u
  map_add' v w := by simp [normalRotate, map_add, mul_add]
  map_smul' a v := normalRotate_smul u a v
  norm_map' v := normalRotate_norm u v

theorem normalRotate_inner (u : Circle) (v w : E2) :
    ⟪normalRotate u v, normalRotate u w⟫_ℝ = ⟪v, w⟫_ℝ :=
  (normalRotationIsometry u).inner_map_map v w
/-- The literal real rotation matrix, whose orientation is actually computed. -/
def normalRotationMatrix (u : Circle) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(u : ℂ).re, -(u : ℂ).im; (u : ℂ).im, (u : ℂ).re]

theorem normalRotationMatrix_det (u : Circle) : (normalRotationMatrix u).det = 1 := by
  have hu := Circle.normSq_coe u
  simp only [Complex.normSq_apply] at hu
  simp [normalRotationMatrix, Matrix.det_fin_two]
  nlinarith [hu]

theorem circle_zpow_contMDiff (d : ℤ) : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun s : Circle => s ^ d) := by
  cases d with
  | ofNat k => simpa using (contMDiff_id.pow k : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun s : Circle => s ^ k))
  | negSucc k => simpa [zpow_negSucc] using
      ((contMDiff_id.pow (k + 1)).inv : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun s : Circle => (s ^ (k + 1))⁻¹))

theorem normalRotate_contMDiff : ContMDiff sourceModel 𝓘(ℝ, E2) ∞
    (fun p : Source => normalRotate p.1 p.2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp
    ((contDiff_mul : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2)).contMDiff.comp
      (((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp contMDiff_fst).prodMk_space
        (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp contMDiff_snd)))

/-- Smoothness is proved on the literal source formula before bundling it. -/
theorem framingShearFunction_contMDiff (d : ℤ) :
    ContMDiff sourceModel sourceModel ∞ (fun p : Source => (p.1, normalRotate (p.1 ^ d) p.2)) := by
  have hfst : ContMDiff sourceModel (𝓡 1) ∞ (Prod.fst : Source → Circle) := contMDiff_fst
  have hsnd : ContMDiff sourceModel 𝓘(ℝ, E2) ∞ (Prod.snd : Source → E2) := contMDiff_snd
  have hp := ((circle_zpow_contMDiff d).comp hfst).prodMk hsnd
  have hn := normalRotate_contMDiff.comp hp
  simpa only [Function.comp_def] using hfst.prodMk hn
/-- Actual integer twist of the existing complete tube source. -/
def framingShear (d : ℤ) : Source ≃ₜ Source where
  toFun p := (p.1, normalRotate (p.1 ^ d) p.2)
  invFun p := (p.1, normalRotate (p.1 ^ (-d)) p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · simp only [normalRotate_mul, zpow_neg, inv_mul_cancel, normalRotate_one]
  right_inv p := by
    apply Prod.ext
    · rfl
    · simp only [normalRotate_mul, zpow_neg, mul_inv_cancel, normalRotate_one]
  continuous_toFun := (framingShearFunction_contMDiff d).continuous
  continuous_invFun := (framingShearFunction_contMDiff (-d)).continuous

@[simp] theorem framingShear_apply (d : ℤ) (p : Source) :
    framingShear d p = (p.1, normalRotate (p.1 ^ d) p.2) := rfl

@[simp] theorem framingShear_symm_apply (d : ℤ) (p : Source) :
    (framingShear d).symm p = (p.1, normalRotate (p.1 ^ (-d)) p.2) := rfl

@[simp] theorem framingShear_norm (d : ℤ) (p : Source) : ‖(framingShear d p).2‖ = ‖p.2‖ :=
  normalRotate_norm _ _

theorem framingShear_contMDiff (d : ℤ) : ContMDiff sourceModel sourceModel ∞ (framingShear d) :=
  framingShearFunction_contMDiff d

theorem framingShear_symm_contMDiff (d : ℤ) : ContMDiff sourceModel sourceModel ∞ (framingShear d).symm :=
  framingShearFunction_contMDiff (-d)
/-- The actual source diffeomorphism is bundled only after proving both smooth maps. -/
def framingDiffeomorph (d : ℤ) : Diffeomorph sourceModel sourceModel Source Source ∞ where
  toEquiv := (framingShear d).toEquiv
  contMDiff_toFun := framingShear_contMDiff d
  contMDiff_invFun := framingShear_symm_contMDiff d

/-- Literal source shear preserves every actual open radial domain. -/
theorem framingShear_mem_open (K : Representative) (d : ℤ) (p : Source) :
    framingShear d p ∈ (tubeDomainOpen K : Set Source) ↔ p ∈ (tubeDomainOpen K : Set Source) := by
  change ‖(framingShear d p).2‖ < tubeRadius K ↔ ‖p.2‖ < tubeRadius K
  rw [framingShear_norm]

theorem framingShear_mem_closed (K : Representative) (d : ℤ) (p : Source) :
    framingShear d p ∈ closedRadialDomain (tubeRadius K) ↔ p ∈ closedRadialDomain (tubeRadius K) := by
  change ‖(framingShear d p).2‖ ≤ tubeRadius K ↔ ‖p.2‖ ≤ tubeRadius K
  rw [framingShear_norm]

/-- The actual rotated tube map uses the frozen original radius and original actual tube. -/
def rotatedTubeMap (K : Representative) (d : ℤ) : Source → S3 := tubeMap K ∘ framingShear d

theorem rotatedTubeMap_contMDiff (K : Representative) (d : ℤ) :
    ContMDiff sourceModel (𝓡 3) ∞ (rotatedTubeMap K d) :=
  (tubeMap_contMDiff K).comp (framingShear_contMDiff d)

/-- Actual normal-frame directions, not new fields of the common knot data. -/
def rotatedNormalDirections (K : Representative) (d : ℤ) (s : Circle) (v : E2) : E4 :=
  normalDirections K s (normalRotate (s ^ d) v)

/-- The rotated actual normal frame still gives a genuine normal-plane linear isometry. -/
def rotatedNormalIsometry (K : Representative) (d : ℤ) (s : Circle) : E2 →ₗᵢ[ℝ] E4 :=
  (normalDirections K s).comp (normalRotationIsometry (s ^ d))

theorem rotatedNormalDirections_inner (K : Representative) (d : ℤ) (s : Circle) (v w : E2) :
    ⟪rotatedNormalDirections K d s v, rotatedNormalDirections K d s w⟫_ℝ = ⟪v, w⟫_ℝ :=
  (rotatedNormalIsometry K d s).inner_map_map v w

theorem rotatedNormalDirections_mem (K : Representative) (d : ℤ) (s : Circle) (v : E2) :
    rotatedNormalDirections K d s v ∈ normalPlane K s :=
  normalDirections_mem K s _
theorem rotatedTubeMap_ambient_formula (K : Representative) (d : ℤ) (p : Source) :
    (rotatedTubeMap K d p : E4) =
      scale p.2 • (ambientPosition K p.1 + rotatedNormalDirections K d p.1 p.2) := by
  change scale (normalRotate (p.1 ^ d) p.2) • _ = _
  simp only [scale, denominator, normalRotate_norm]
  rfl

theorem rotatedTubeMap_image_open (K : Representative) (d : ℤ) :
    rotatedTubeMap K d '' (tubeDomainOpen K : Set Source) = (tubeImageOpen K : Set S3) := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨framingShear d p, (framingShear_mem_open K d p).mpr hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(framingShear d).symm p, ?_, ?_⟩
    · apply (framingShear_mem_open K d _).mp
      rw [(framingShear d).apply_symm_apply]
      exact hp
    · exact congrArg (tubeMap K) ((framingShear d).apply_symm_apply p)

theorem rotatedTubeMap_image_closed (K : Representative) (d : ℤ) :
    rotatedTubeMap K d '' closedRadialDomain (tubeRadius K) = closedTube K := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨framingShear d p, (framingShear_mem_closed K d p).mpr hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(framingShear d).symm p, ?_, ?_⟩
    · apply (framingShear_mem_closed K d _).mp
      rw [(framingShear d).apply_symm_apply]
      exact hp
    · exact congrArg (tubeMap K) ((framingShear d).apply_symm_apply p)

/-- The actual boundary shear respects the fixed source order (longitude,meridian). -/
def torusFramingShear (d : ℤ) : TorusSource ≃ₜ TorusSource where
  toFun p := (p.1, p.1 ^ d * p.2)
  invFun p := (p.1, p.1 ^ (-d) * p.2)
  left_inv p := by ext <;> simp [zpow_neg]
  right_inv p := by ext <;> simp [zpow_neg]
  continuous_toFun := continuous_fst.prodMk ((continuous_fst.zpow d).mul continuous_snd)
  continuous_invFun := continuous_fst.prodMk ((continuous_fst.zpow (-d)).mul continuous_snd)

@[simp] theorem torusFramingShear_apply (d : ℤ) (p : TorusSource) :
    torusFramingShear d p = (p.1, p.1 ^ d * p.2) := rfl

@[simp] theorem torusFramingShear_base (d : ℤ) : torusFramingShear d (1, 1) = (1, 1) := by simp

theorem torusFramingShear_contMDiff (d : ℤ) : ContMDiff torusModel torusModel ∞ (torusFramingShear d) :=
  contMDiff_fst.prodMk (((circle_zpow_contMDiff d).comp contMDiff_fst).mul contMDiff_snd)

/-- A literal normal rotation on the actual boundary circle. -/
theorem normalRotate_circleCoordinates (u z : Circle) :
    normalRotate u (circleCoordinates z) = circleCoordinates (u * z) := by
  simp [normalRotate, circleCoordinates]

/-- The two actual source shears agree at the frozen actual boundary radius. -/
theorem framingShear_boundarySource (K : Representative) (d : ℤ) (p : TorusSource) :
    framingShear d (boundarySource K p) = boundarySource K (torusFramingShear d p) := by
  apply Prod.ext
  · rfl
  · change normalRotate (p.1 ^ d) (tubeRadius K • circleCoordinates p.2) =
      tubeRadius K • circleCoordinates (p.1 ^ d * p.2)
    rw [normalRotate_smul, normalRotate_circleCoordinates]

/-- Literal +d normal framing gives +d meridian turns on its source longitude. -/
theorem rotatedTubeMap_boundary (K : Representative) (d : ℤ) (p : TorusSource) :
    rotatedTubeMap K d (boundarySource K p) = boundaryTorus K (torusFramingShear d p) := by
  unfold rotatedTubeMap boundaryTorus
  rw [Function.comp_apply, framingShear_boundarySource]

/-- Literal negative correction in the existing source order. -/
def correctedSlope (n : ℤ) (z : Circle) : TorusSource := (z, z ^ (-n))

def correctedSlopeMap (n : ℤ) : C(Circle, TorusSource) := ⟨correctedSlope n, continuous_id.prodMk (continuous_zpow (-n))⟩

@[simp] theorem correctedSlope_one (n : ℤ) : correctedSlope n 1 = (1, 1) := by simp [correctedSlope]

theorem correctedSlope_contMDiff (n : ℤ) : ContMDiff (𝓡 1) torusModel ∞ (correctedSlope n) :=
  contMDiff_id.prodMk (circle_zpow_contMDiff (-n))

theorem correctedSlope_injective (n : ℤ) : Injective (correctedSlope n) :=
  fun _ _ h => congrArg Prod.fst h

theorem correctedSlope_isClosedEmbedding (n : ℤ) : IsClosedEmbedding (correctedSlope n) :=
  (correctedSlopeMap n).continuous.isClosedEmbedding (correctedSlope_injective n)

/-- The slope is realized by the actual -n rotated framing, with normal phase1. -/
theorem rotatedTubeMap_correctedLongitude (K : Representative) (n : ℤ) (z : Circle) :
    rotatedTubeMap K (-n) (z, tubeRadius K • circleCoordinates 1) = boundaryTorus K (correctedSlope n z) := by
  have h := rotatedTubeMap_boundary K (-n) (z, 1)
  simpa [correctedSlope, boundarySource, radialCoordinates_apply] using h

/-- Actual smooth embedded boundary curve in the common sphere. -/
def correctedSphereCurve (K : Representative) (n : ℤ) : Circle → S3 := boundaryTorus K ∘ correctedSlope n

theorem correctedSphereCurve_contMDiff (K : Representative) (n : ℤ) :
    ContMDiff (𝓡 1) (𝓡 3) ∞ (correctedSphereCurve K n) :=
  (boundaryTorus_contMDiff K).comp (correctedSlope_contMDiff n)

theorem correctedSphereCurve_isClosedEmbedding (K : Representative) (n : ℤ) :
    IsClosedEmbedding (correctedSphereCurve K n) :=
  (boundaryTorus_isClosedEmbedding K).comp (correctedSlope_isClosedEmbedding n)

def correctedExteriorMap (K : Representative) (n : ℤ) : C(Circle, Exterior K) :=
  (boundaryExteriorMap K).comp (correctedSlopeMap n)

def correctedComplementMap (K : Representative) (n : ℤ) : C(Circle, KnotComplement.Complement K) :=
  (boundaryComplementMap K).comp (correctedSlopeMap n)

@[simp] theorem correctedExteriorMap_base (K : Representative) (n : ℤ) : correctedExteriorMap K n 1 = boundaryPoint K := by
  change boundaryToExterior K (correctedSlope n 1) = boundaryPoint K
  rw [correctedSlope_one]
  rfl

@[simp] theorem correctedComplementMap_base (K : Representative) (n : ℤ) :
    correctedComplementMap K n 1 = exteriorInclusion K (boundaryPoint K) := by
  change boundaryToComplement K (correctedSlope n 1) = exteriorInclusion K (boundaryPoint K)
  rw [correctedSlope_one]
  rfl

theorem correctedExteriorMap_isClosedEmbedding (K : Representative) (n : ℤ) : IsClosedEmbedding (correctedExteriorMap K n) :=
  (correctedExteriorMap K n).continuous.isClosedEmbedding (by
    intro z w h
    apply correctedSlope_injective n
    apply boundaryTorus_injective K
    exact congrArg Subtype.val h)

theorem correctedComplementMap_isClosedEmbedding (K : Representative) (n : ℤ) : IsClosedEmbedding (correctedComplementMap K n) :=
  (correctedComplementMap K n).continuous.isClosedEmbedding (by
    intro z w h
    apply correctedSlope_injective n
    apply boundaryTorus_injective K
    exact congrArg Subtype.val h)


/-- The actual d-turn exponential loop, including negative integers. -/
def circlePowerLoop (d : ℤ) : Path (1 : Circle) 1 where
  toFun t := Circle.exp (d • (2 * Real.pi * (t : ℝ)))
  continuous_toFun := Circle.exp.continuous.comp ((continuous_const.mul continuous_subtype_val).zsmul d)
  source' := by simp
  target' := by simp

/-- Its genuine real lift, rather than an asserted winding value. -/
def circlePowerLift (d : ℤ) : Path (0 : ℝ) (d • (2 * Real.pi)) where
  toFun t := d • (2 * Real.pi * (t : ℝ))
  continuous_toFun := (continuous_const.mul continuous_subtype_val).zsmul d
  source' := by simp
  target' := by simp

def circlePowerFiber (d : ℤ) : Circle.exp ⁻¹' ({1} : Set Circle) :=
  ⟨d • (2 * Real.pi), by simp⟩

def circlePowerClass (d : ℤ) : CircleGroup := FundamentalGroup.fromPath ⟦circlePowerLoop d⟧

theorem circlePower_monodromy (d : ℤ) :
    Circle.isCoveringMap_exp.monodromy (circlePowerClass d) zeroFiber = circlePowerFiber d := by
  have hLift : (circlePowerLift d).toContinuousMap =
      Circle.isCoveringMap_exp.liftPath (circlePowerLoop d) 0 (by simp) := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr
    constructor
    · rfl
    · exact (circlePowerLift d).source
  apply Subtype.ext
  change Circle.isCoveringMap_exp.liftPath (circlePowerLoop d) 0 _ 1 = d • (2 * Real.pi)
  rw [← hLift]
  simp [circlePowerLift]

theorem circlePower_deck (d : ℤ) :
    fundamentalGroupEquivDeckOpp (circlePowerClass d) =
      MulOpposite.op (Multiplicative.ofAdd (intDeckEquiv d)) := by
  change Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite zeroFiber
      (circlePowerClass d) = _
  apply Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
  rw [circlePower_monodromy]
  change (intDeckEquiv d : ℝ) + 0 = d • (2 * Real.pi)
  simp

theorem circlePower_integer (d : ℤ) :
    circlePi1EquivInt (circlePowerClass d) = Multiplicative.ofAdd d := by
  simp [circlePi1EquivInt, circlePower_deck]

theorem circlePowerClass_eq (d : ℤ) : circlePowerClass d = positiveClass ^ d := by
  apply circlePi1EquivInt.injective
  rw [circlePower_integer, map_zpow, positive_generator_normalization]
  change Multiplicative.ofAdd d = Multiplicative.ofAdd (d • (1 : ℤ))
  simp

/-- Literal equality of corrected geometric slopes under an actual integer frame rotation. -/
theorem torusFramingShear_correctedSlope (d n : ℤ) (z : Circle) :
    torusFramingShear d (correctedSlope (n + d) z) = correctedSlope n z := by
  apply Prod.ext
  · rfl
  · change z ^ d * z ^ (-(n + d)) = z ^ (-n)
    rw [← zpow_add]
    congr 1
    omega

/-- The same literal corrected curve is realized in the actual rotated tube, at the unchanged radius. -/
theorem rotatedTubeMap_correctedSlope (K : Representative) (d n : ℤ) (z : Circle) :
    rotatedTubeMap K d (boundarySource K (correctedSlope (n + d) z)) = correctedSphereCurve K n z := by
  rw [rotatedTubeMap_boundary, torusFramingShear_correctedSlope]
  rfl
/-- An actual representative of the corrected slope at the frozen torus basepoint. -/
def correctedTorusLoop (n : ℤ) : Path ((1, 1) : TorusSource) (1, 1) :=
  positiveLoop.prod (circlePowerLoop (-n))

theorem correctedTorusLoop_apply (n : ℤ) (t : I) :
    correctedTorusLoop n t = correctedSlope n (positiveLoop t) := by
  apply Prod.ext
  · rfl
  · exact Circle.exp_zsmul _ _

def correctedTorusClass (n : ℤ) : TorusGroup := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (correctedTorusLoop n))

theorem correctedTorusClass_eq_product (n : ℤ) :
    correctedTorusClass n = torusProductEquiv (positiveClass, positiveClass ^ (-n)) := by
  rw [← circlePowerClass_eq]
  rfl

/-- The induced class is calculated from the literal actual smooth slope map. -/
theorem correctedSlopeMap_class (n : ℤ) :
    FundamentalGroup.mapOfEq (correctedSlopeMap n) (correctedSlope_one n) positiveClass =
      correctedTorusClass n := by
  rw [FundamentalGroup.mapOfEq_apply]
  change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk positiveLoop) (correctedSlopeMap n)).cast _ _ = _
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  exact (correctedTorusLoop_apply n t).symm

/-- Actual source order is longitude/meridian; the established deck order is meridian/longitude. -/
theorem correctedTorusClass_deck (n : ℤ) :
    torusDeckEquiv (correctedTorusClass n) = Multiplicative.ofAdd (-n, (1 : ℤ)) := by
  rw [correctedTorusClass_eq_product]
  simp only [torusDeckEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  change Multiplicative.ofAdd
    ((circlePi1EquivInt (positiveClass ^ (-n))).toAdd, (circlePi1EquivInt positiveClass).toAdd) = _
  rw [map_zpow, positive_generator_normalization]
  simp

/-- No framing integer is presumed zero: the actual boundary class has this computed slope. -/
theorem correctedTorusClass_eq (n : ℤ) :
    correctedTorusClass n = torusMeridianClass ^ (-n) * torusFramedLongitudeClass := by
  apply torusDeckEquiv.injective
  rw [correctedTorusClass_deck]
  simpa using (torusDeckEquiv_powers (-n) 1).symm

def correctedExteriorLongitude (K : Representative) (n : ℤ) : ExteriorGroup K :=
  boundaryExteriorHom K (correctedTorusClass n)

def correctedComplementLongitude (K : Representative) (n : ℤ) : ComplementGroup K :=
  boundaryComplementHom K (correctedTorusClass n)

theorem correctedExteriorLongitude_eq (K : Representative) (n : ℤ) :
    correctedExteriorLongitude K n = exteriorMeridian K ^ (-n) * exteriorFramedLongitude K := by
  rw [correctedExteriorLongitude, correctedTorusClass_eq, map_mul, map_zpow]
  rfl

theorem correctedComplementLongitude_eq (K : Representative) (n : ℤ) :
    correctedComplementLongitude K n = complementMeridian K ^ (-n) * complementFramedLongitude K := by
  rw [correctedComplementLongitude, correctedTorusClass_eq, map_mul, map_zpow]
  rfl

/-- The class is represented by the actual boundary curve included in the complement. -/
theorem correctedComplementMap_class (K : Representative) (n : ℤ) :
    FundamentalGroup.mapOfEq (correctedComplementMap K n) (correctedComplementMap_base K n) positiveClass =
      correctedComplementLongitude K n := by
  rw [FundamentalGroup.mapOfEq_apply]
  change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk positiveLoop) (correctedComplementMap K n)).cast _ _ =
    Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk (correctedTorusLoop n)) (boundaryComplementMap K)
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_map]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  exact congrArg (boundaryToComplement K) (correctedTorusLoop_apply n t).symm

/-- The frozen actual retraction equivalence respects the newly computed actual slope. -/
theorem correctedLongitude_exterior_complement (K : Representative) (n : ℤ) :
    boundaryGroupEquiv K (correctedExteriorLongitude K n) = correctedComplementLongitude K n :=
  boundaryGroupEquiv_intertwines K (correctedTorusClass n)

def torusFramingMap (d : ℤ) : C(TorusSource, TorusSource) := ⟨torusFramingShear d, (torusFramingShear d).continuous⟩

def torusFramingHom (d : ℤ) : TorusGroup →* TorusGroup :=
  FundamentalGroup.mapOfEq (torusFramingMap d) (torusFramingShear_base d)

/-- This actual shear fixes the literal positive meridian loop. -/
theorem torusFramingHom_meridian (d : ℤ) : torusFramingHom d torusMeridianClass = torusMeridianClass := by
  rw [torusFramingHom, FundamentalGroup.mapOfEq_apply]
  change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk torusMeridianLoop) (torusFramingMap d)).cast _ _ = (Path.Homotopic.Quotient.mk torusMeridianLoop)
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  change ((1 : Circle), 1 ^ d * positiveLoop t) = (1, positiveLoop t)
  simp

/-- This actual shear rotates the framed-longitude loop by the literal integer d. -/
theorem torusFramingHom_framedLongitude (d : ℤ) :
    torusFramingHom d torusFramedLongitudeClass = correctedTorusClass (-d) := by
  rw [torusFramingHom, FundamentalGroup.mapOfEq_apply]
  change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk torusFramedLongitudeLoop) (torusFramingMap d)).cast _ _ = (Path.Homotopic.Quotient.mk (correctedTorusLoop (-d)))
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  rw [correctedTorusLoop_apply]
  simp [torusFramingMap, torusFramingShear_apply, correctedSlope]

/-- Computed action of the actual framing shear in the frozen meridian-first deck coordinates. -/
theorem torusFramingHom_deck (d : ℤ) (p : TorusGroup) :
    torusDeckEquiv (torusFramingHom d p) = Multiplicative.ofAdd
      ((torusDeckEquiv p).toAdd.1 + d * (torusDeckEquiv p).toAdd.2, (torusDeckEquiv p).toAdd.2) := by
  conv_lhs => rw [torusClass_eq_generator_powers p]
  rw [map_mul, map_zpow, map_zpow, torusFramingHom_meridian, torusFramingHom_framedLongitude,
    map_mul, map_zpow, map_zpow, torusDeckEquiv_meridian, correctedTorusClass_deck]
  change Multiplicative.ofAdd
    ((torusDeckEquiv p).toAdd.1 • ((1 : ℤ), 0) +
      (torusDeckEquiv p).toAdd.2 • (-(-d), (1 : ℤ))) = _
  simp [mul_comm]

/-- The actual slope has rank one: its longitude projection is the identity. -/
theorem correctedSlope_mfderiv_injective (n : ℤ) (z : Circle) :
    Injective (mfderiv (𝓡 1) torusModel (correctedSlope n) z) := by
  have h : mfderiv (𝓡 1) (𝓡 1) (Prod.fst ∘ correctedSlope n) z =
      (mfderiv torusModel (𝓡 1) Prod.fst (correctedSlope n z)).comp
        (mfderiv (𝓡 1) torusModel (correctedSlope n) z) :=
    mfderiv_comp z mdifferentiableAt_fst ((correctedSlope_contMDiff n).mdifferentiable (by simp) z)
  have hid : Prod.fst ∘ correctedSlope n = id := rfl
  rw [hid, mfderiv_id] at h
  intro v w hvw
  have hh := congrArg (mfderiv torusModel (𝓡 1) Prod.fst (correctedSlope n z)) hvw
  change ((mfderiv torusModel (𝓡 1) Prod.fst (correctedSlope n z)).comp
    (mfderiv (𝓡 1) torusModel (correctedSlope n) z)) v =
    ((mfderiv torusModel (𝓡 1) Prod.fst (correctedSlope n z)).comp
    (mfderiv (𝓡 1) torusModel (correctedSlope n) z)) w at hh
  rw [← h] at hh
  exact hh

/-- The literal actual sphere boundary curve has an injective manifold differential. -/
theorem correctedSphereCurve_mfderiv_injective (K : Representative) (n : ℤ) (z : Circle) :
    Injective (mfderiv (𝓡 1) (𝓡 3) (correctedSphereCurve K n) z) := by
  rw [correctedSphereCurve, mfderiv_comp z
    ((boundaryTorus_contMDiff K).mdifferentiable (by simp) _)
    ((correctedSlope_contMDiff n).mdifferentiable (by simp) _)]
  exact ((boundaryTorus_isImmersion K).mfderiv_injective (by simp) _).comp
    (correctedSlope_mfderiv_injective n z)

end KnotHolonomy.Family.KnotFramingCorrection








