import KnotHolonomy.Family.KnotExteriorRetraction
import KnotHolonomy.Family.KnotTubeOrientation
import KnotHolonomy.Topology.CircleFundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product

/-!
# Actual based peripheral loops of the existing compact knot exterior

The frozen positive Circle loop and frozen boundary point are reused.
Actual product loops map by the actual torus inclusions to Exterior and
Complement, and the genuine torus fundamental group is identified with
meridian-first integer deck coordinates. Longitude always means the actual
framed parameter longitude here; no null-linking correction is asserted.
-/
noncomputable section
open Set Function Topology Manifold unitInterval
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotExteriorRetraction
open KnotHolonomy.Family.KnotTubeOrientation
open KnotHolonomy.Family.KnotNormalOrientation
open KnotHolonomy.Topology.CircleFundamentalGroup

abbrev CircleGroup := FundamentalGroup Circle (1 : Circle)
abbrev TorusGroup := FundamentalGroup TorusSource ((1, 1) : TorusSource)
abbrev ExteriorGroup (K : Representative) := FundamentalGroup (Exterior K) (boundaryPoint K)
abbrev ComplementGroup (K : Representative) :=
  FundamentalGroup (KnotHolonomy.Family.KnotComplement.Complement K)
    (exteriorInclusion K (boundaryPoint K))

/-- The existing canonical boundary basepoint is exactly the existing actual meridian basepoint. -/
theorem complement_basepoint_eq_meridian (K : Representative) :
    exteriorInclusion K (boundaryPoint K) = meridian K 1 1 := rfl

/-- It is also exactly the existing actual framed-longitude basepoint, without transport choices. -/
theorem complement_basepoint_eq_framedLongitude (K : Representative) :
    exteriorInclusion K (boundaryPoint K) = framedLongitude K 1 1 := rfl

/-- The actual positive meridian product loop; frozen source order is (framed longitude, meridian). -/
def torusMeridianLoop : Path ((1, 1) : TorusSource) (1, 1) :=
  (Path.refl (1 : Circle)).prod positiveLoop

/-- The actual positive framed-longitude product loop in the same source order. -/
def torusFramedLongitudeLoop : Path ((1, 1) : TorusSource) (1, 1) :=
  positiveLoop.prod (Path.refl (1 : Circle))

@[simp] theorem torusMeridianLoop_apply (t : I) :
    torusMeridianLoop t = (1, positiveLoop t) := rfl

@[simp] theorem torusFramedLongitudeLoop_apply (t : I) :
    torusFramedLongitudeLoop t = (positiveLoop t, 1) := rfl

def torusMeridianClass : TorusGroup := FundamentalGroup.fromPath ⟦torusMeridianLoop⟧
def torusFramedLongitudeClass : TorusGroup := FundamentalGroup.fromPath ⟦torusFramedLongitudeLoop⟧

/-- The actual product of based Circle loop classes, preserving Mathlib's group convention. -/
def torusProductHom : CircleGroup × CircleGroup →* TorusGroup :=
  (FundamentalGroupoidFunctor.prodToProdTop (TopCat.of Circle) (TopCat.of Circle)).mapEnd
    (FundamentalGroupoid.mk (1 : Circle), FundamentalGroupoid.mk (1 : Circle))

@[simp] theorem torusProductHom_apply (p q : CircleGroup) :
    torusProductHom (p, q) = Path.Homotopic.prod p.toPath q.toPath := rfl

/-- Actual product paths and actual projection paths give the genuine based torus group equivalence. -/
def torusProductEquiv : CircleGroup × CircleGroup ≃* TorusGroup where
  toFun := torusProductHom
  invFun p := (Path.Homotopic.projLeft p.toPath, Path.Homotopic.projRight p.toPath)
  left_inv p := by
    apply Prod.ext
    · exact Path.Homotopic.projLeft_prod p.1.toPath p.2.toPath
    · exact Path.Homotopic.projRight_prod p.1.toPath p.2.toPath
  right_inv p := Path.Homotopic.prod_projLeft_projRight p.toPath
  map_mul' := torusProductHom.map_mul

@[simp] theorem torusProductEquiv_apply (p q : CircleGroup) :
    torusProductEquiv (p, q) = torusProductHom (p, q) := rfl

theorem torusMeridianClass_eq_product :
    torusMeridianClass = torusProductEquiv (1, positiveClass) := rfl

theorem torusFramedLongitudeClass_eq_product :
    torusFramedLongitudeClass = torusProductEquiv (positiveClass, 1) := rfl

/-- The literal actual torus generators commute, as images of commuting product factors. -/
theorem torus_generators_commute : Commute torusMeridianClass torusFramedLongitudeClass := by
  rw [torusMeridianClass_eq_product, torusFramedLongitudeClass_eq_product]
  exact (show Commute ((1 : CircleGroup), positiveClass) (positiveClass, (1 : CircleGroup)) by
    change (1, positiveClass) * (positiveClass, 1) = (positiveClass, 1) * (1, positiveClass)
    simp).map torusProductEquiv.toMonoidHom

/-- The genuine based torus group in the existing meridian-first plane deck domain. -/
def torusDeckEquiv : TorusGroup ≃* Multiplicative (ℤ × ℤ) :=
  (torusProductEquiv.symm.trans (MulEquiv.prodCongr circlePi1EquivInt circlePi1EquivInt)).trans
    ((MulEquiv.prodComm : (Multiplicative ℤ × Multiplicative ℤ) ≃* (Multiplicative ℤ × Multiplicative ℤ)).trans
      (MulEquiv.prodMultiplicative ℤ ℤ).symm)

/-- Exact positive meridian normalization in the existing meridian-first deck coordinates. -/
@[simp] theorem torusDeckEquiv_meridian :
    torusDeckEquiv torusMeridianClass = Multiplicative.ofAdd ((1 : ℤ), 0) := by
  rw [torusMeridianClass_eq_product]
  simp only [torusDeckEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  change Multiplicative.ofAdd ((circlePi1EquivInt positiveClass).toAdd, (circlePi1EquivInt 1).toAdd) = _
  rw [positive_generator_normalization, map_one circlePi1EquivInt]
  rfl

/-- Exact positive framed-longitude normalization; no preferred longitude is supplied. -/
@[simp] theorem torusDeckEquiv_framedLongitude :
    torusDeckEquiv torusFramedLongitudeClass = Multiplicative.ofAdd ((0 : ℤ), 1) := by
  rw [torusFramedLongitudeClass_eq_product]
  simp only [torusDeckEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  change Multiplicative.ofAdd ((circlePi1EquivInt 1).toAdd, (circlePi1EquivInt positiveClass).toAdd) = _
  rw [positive_generator_normalization, map_one circlePi1EquivInt]
  rfl

/-- Actual powers of the two actual torus generator loops have the exact integer deck coordinates. -/
theorem torusDeckEquiv_powers (a b : ℤ) :
    torusDeckEquiv (torusMeridianClass ^ a * torusFramedLongitudeClass ^ b) =
      Multiplicative.ofAdd (a, b) := by
  rw [map_mul, map_zpow, map_zpow, torusDeckEquiv_meridian, torusDeckEquiv_framedLongitude]
  change Multiplicative.ofAdd (a • ((1 : ℤ), 0) + b • ((0 : ℤ), 1)) = Multiplicative.ofAdd (a, b)
  simp

/-- Every actual torus based loop class is exactly a product of the actual meridian/framed-longitude powers. -/
theorem torusClass_eq_generator_powers (p : TorusGroup) :
    p = torusMeridianClass ^ (torusDeckEquiv p).toAdd.1 *
      torusFramedLongitudeClass ^ (torusDeckEquiv p).toAdd.2 := by
  apply torusDeckEquiv.injective
  rw [torusDeckEquiv_powers]
  rfl
/-- The actual boundary inclusion into the existing compact Exterior, bundled without new geometry. -/
def boundaryExteriorMap (K : Representative) : C(TorusSource, Exterior K) :=
  ⟨boundaryToExterior K, boundaryToExterior_continuous K⟩

/-- The actual boundary inclusion into the existing Complement. -/
def boundaryComplementMap (K : Representative) :
    C(TorusSource, KnotHolonomy.Family.KnotComplement.Complement K) :=
  ⟨boundaryToComplement K, boundaryToComplement_continuous K⟩

/-- The two actual inclusion routes agree literally, including their actual basepoint. -/
theorem boundary_maps_comp (K : Representative) :
    (inclusionMap K).comp (boundaryExteriorMap K) = boundaryComplementMap K := rfl

/-- Actual inclusion-induced based group map from the actual torus to the actual compact exterior. -/
def boundaryExteriorHom (K : Representative) : TorusGroup →* ExteriorGroup K :=
  FundamentalGroup.map (boundaryExteriorMap K) (1, 1)

/-- Actual inclusion-induced based group map from the actual torus to the actual complement. -/
def boundaryComplementHom (K : Representative) : TorusGroup →* ComplementGroup K :=
  FundamentalGroup.map (boundaryComplementMap K) (1, 1)

/-- The frozen actual deformation-retraction equivalence intertwines these exact inclusion maps. -/
theorem boundaryGroupEquiv_intertwines (K : Representative) (p : TorusGroup) :
    boundaryGroupEquiv K (boundaryExteriorHom K p) = boundaryComplementHom K p := by
  rw [boundaryGroupEquiv, exteriorGroupEquiv_apply]
  change (p.toPath.map (boundaryExteriorMap K)).map (inclusionMap K) =
    p.toPath.map (boundaryComplementMap K)
  rw [← Path.Homotopic.Quotient.map_comp]
  rfl

/-- The actual meridian loop in the compact exterior, at the existing actual boundary point. -/
def exteriorMeridianLoop (K : Representative) : Path (boundaryPoint K) (boundaryPoint K) :=
  torusMeridianLoop.map (boundaryToExterior_continuous K)

/-- The actual framed-longitude loop in the compact exterior at exactly the same basepoint. -/
def exteriorFramedLongitudeLoop (K : Representative) : Path (boundaryPoint K) (boundaryPoint K) :=
  torusFramedLongitudeLoop.map (boundaryToExterior_continuous K)

/-- The actual meridian loop in the complement, at the frozen boundary inclusion basepoint. -/
def complementMeridianLoop (K : Representative) :
    Path (exteriorInclusion K (boundaryPoint K)) (exteriorInclusion K (boundaryPoint K)) :=
  torusMeridianLoop.map (boundaryToComplement_continuous K)

/-- The actual framed-longitude loop in the complement at exactly the same based point. -/
def complementFramedLongitudeLoop (K : Representative) :
    Path (exteriorInclusion K (boundaryPoint K)) (exteriorInclusion K (boundaryPoint K)) :=
  torusFramedLongitudeLoop.map (boundaryToComplement_continuous K)

@[simp] theorem complementMeridianLoop_apply (K : Representative) (t : I) :
    complementMeridianLoop K t = meridian K 1 (positiveLoop t) := rfl

@[simp] theorem complementFramedLongitudeLoop_apply (K : Representative) (t : I) :
    complementFramedLongitudeLoop K t = framedLongitude K 1 (positiveLoop t) := rfl

@[simp] theorem exteriorMeridianLoop_apply (K : Representative) (t : I) :
    exteriorMeridianLoop K t = boundaryToExterior K (1, positiveLoop t) := rfl

@[simp] theorem exteriorFramedLongitudeLoop_apply (K : Representative) (t : I) :
    exteriorFramedLongitudeLoop K t = boundaryToExterior K (positiveLoop t, 1) := rfl

/-- The actual based exterior meridian element is induced by the actual boundary inclusion. -/
def exteriorMeridian (K : Representative) : ExteriorGroup K := boundaryExteriorHom K torusMeridianClass

/-- The actual based exterior framed-longitude element. -/
def exteriorFramedLongitude (K : Representative) : ExteriorGroup K :=
  boundaryExteriorHom K torusFramedLongitudeClass

/-- The actual based complement meridian element. -/
def complementMeridian (K : Representative) : ComplementGroup K := boundaryComplementHom K torusMeridianClass

/-- The actual based complement framed-longitude element. -/
def complementFramedLongitude (K : Representative) : ComplementGroup K :=
  boundaryComplementHom K torusFramedLongitudeClass

@[simp] theorem exteriorMeridian_eq_pathClass (K : Representative) :
    exteriorMeridian K = FundamentalGroup.fromPath ⟦exteriorMeridianLoop K⟧ := rfl

@[simp] theorem exteriorFramedLongitude_eq_pathClass (K : Representative) :
    exteriorFramedLongitude K = FundamentalGroup.fromPath ⟦exteriorFramedLongitudeLoop K⟧ := rfl

@[simp] theorem complementMeridian_eq_pathClass (K : Representative) :
    complementMeridian K = FundamentalGroup.fromPath ⟦complementMeridianLoop K⟧ := rfl

@[simp] theorem complementFramedLongitude_eq_pathClass (K : Representative) :
    complementFramedLongitude K = FundamentalGroup.fromPath ⟦complementFramedLongitudeLoop K⟧ := rfl

@[simp] theorem boundaryGroupEquiv_meridian (K : Representative) :
    boundaryGroupEquiv K (exteriorMeridian K) = complementMeridian K :=
  boundaryGroupEquiv_intertwines K torusMeridianClass

@[simp] theorem boundaryGroupEquiv_framedLongitude (K : Representative) :
    boundaryGroupEquiv K (exteriorFramedLongitude K) = complementFramedLongitude K :=
  boundaryGroupEquiv_intertwines K torusFramedLongitudeClass

/-- The actual compact-exterior peripheral elements commute, with no presentation hypothesis. -/
theorem exterior_peripheral_commute (K : Representative) :
    Commute (exteriorMeridian K) (exteriorFramedLongitude K) :=
  torus_generators_commute.map (boundaryExteriorHom K)

/-- The actual complement peripheral elements commute, with no presentation hypothesis. -/
theorem complement_peripheral_commute (K : Representative) :
    Commute (complementMeridian K) (complementFramedLongitude K) :=
  torus_generators_commute.map (boundaryComplementHom K)

/-- Mathlib's exact reverse path-concatenation convention at this actual complement basepoint. -/
theorem complement_group_product_order (K : Representative) (p q : ComplementGroup K) :
    p * q = q.toPath.trans p.toPath := rfl

section RepresentationRestriction
variable {G : Type*} [Group G]

/-- Restrict any actual based complement representation along the actual boundary inclusion. -/
def complementBoundaryRestriction (K : Representative) (ρ : ComplementGroup K →* G) : TorusGroup →* G :=
  ρ.comp (boundaryComplementHom K)

/-- A representation at the actual basepoint has commuting actual peripheral holonomies. -/
theorem representation_peripheral_commute (K : Representative) (ρ : ComplementGroup K →* G) :
    Commute (ρ (complementMeridian K)) (ρ (complementFramedLongitude K)) :=
  (complement_peripheral_commute K).map ρ

/-- Actual torus restriction in the existing meridian-first integer deck domain. -/
def peripheralDeckRepresentation (K : Representative) (ρ : ComplementGroup K →* G) :
    Multiplicative (ℤ × ℤ) →* G :=
  (complementBoundaryRestriction K ρ).comp torusDeckEquiv.symm.toMonoidHom

@[simp] theorem peripheralDeckRepresentation_meridian (K : Representative) (ρ : ComplementGroup K →* G) :
    peripheralDeckRepresentation K ρ (Multiplicative.ofAdd ((1 : ℤ), 0)) = ρ (complementMeridian K) := by
  change (complementBoundaryRestriction K ρ) (torusDeckEquiv.symm (Multiplicative.ofAdd ((1 : ℤ), 0))) = _
  rw [← torusDeckEquiv_meridian, MulEquiv.symm_apply_apply]
  rfl

@[simp] theorem peripheralDeckRepresentation_framedLongitude (K : Representative) (ρ : ComplementGroup K →* G) :
    peripheralDeckRepresentation K ρ (Multiplicative.ofAdd ((0 : ℤ), 1)) = ρ (complementFramedLongitude K) := by
  change (complementBoundaryRestriction K ρ) (torusDeckEquiv.symm (Multiplicative.ofAdd ((0 : ℤ), 1))) = _
  rw [← torusDeckEquiv_framedLongitude, MulEquiv.symm_apply_apply]
  rfl

/-- Restriction through the frozen actual exterior group equivalence is exactly the same based representation. -/
theorem representation_restriction_transport (K : Representative) (ρ : ComplementGroup K →* G) :
    (ρ.comp (boundaryGroupEquiv K).toMonoidHom).comp (boundaryExteriorHom K) =
      complementBoundaryRestriction K ρ := by
  ext p
  exact congrArg ρ (boundaryGroupEquiv_intertwines K p)
end RepresentationRestriction

/-- Actual source order and actual meridian-first deck order have the proved exterior/tube boundary signs. -/
theorem canonical_peripheral_frame_sign (K : Representative) :
    0 < (rowFrame (boundaryTorus K (1, 1) : KnotHolonomy.Family.KnotNormalFrame.E4)
      (-boundaryRadialDerivative K 1 1) (boundaryLongitudeDerivative K 1 1)
        (boundaryMeridianDerivative K 1 1)).det ∧
    0 < (rowFrame (boundaryTorus K (1, 1) : KnotHolonomy.Family.KnotNormalFrame.E4)
      (boundaryRadialDerivative K 1 1) (boundaryMeridianDerivative K 1 1)
        (boundaryLongitudeDerivative K 1 1)).det :=
  ⟨exteriorBoundaryFrame_det_pos K 1 1, tubeBoundaryMeridianLongitude_det_pos K 1 1⟩

/-- The actual normalized meridian trace on real time, extending the frozen unit-interval loop. -/
def normalizedMeridianAmbient (K : Representative) (t : ℝ) : KnotHolonomy.Family.KnotNormalFrame.E4 :=
  boundaryTorus K (1, Circle.exp (2 * Real.pi * t))

/-- The actual normalized framed-longitude trace on real time, extending that actual based loop. -/
def normalizedFramedLongitudeAmbient (K : Representative) (t : ℝ) : KnotHolonomy.Family.KnotNormalFrame.E4 :=
  boundaryTorus K (Circle.exp (2 * Real.pi * t), 1)

@[simp] theorem normalizedMeridianAmbient_apply (K : Representative) (t : I) :
    normalizedMeridianAmbient K (t : ℝ) = ((complementMeridianLoop K t : S3) :
      KnotHolonomy.Family.KnotNormalFrame.E4) := rfl

@[simp] theorem normalizedFramedLongitudeAmbient_apply (K : Representative) (t : I) :
    normalizedFramedLongitudeAmbient K (t : ℝ) = ((complementFramedLongitudeLoop K t : S3) :
      KnotHolonomy.Family.KnotNormalFrame.E4) := rfl

/-- Exact ordinary derivative normalization: the actual one-turn meridian speed is 2π times angular speed. -/
theorem normalizedMeridianAmbient_hasDerivAt (K : Representative) :
    HasDerivAt (normalizedMeridianAmbient K) ((2 * Real.pi) • boundaryMeridianDerivative K 1 1) 0 := by
  let : Fact (Module.finrank ℝ KnotHolonomy.Family.KnotNormalFrame.E4 = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hF : ContDiff ℝ ∞ (fun t : ℝ =>
      (boundaryTorus K (1, KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularCurve 1 t) :
        KnotHolonomy.Family.KnotNormalFrame.E4)) :=
    ((contMDiff_coe_sphere.comp (boundaryTorus_contMDiff K)).comp
      (contMDiff_const.prodMk
        (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularCurve_contMDiff 1))).contDiff
  have ha : HasDerivAt (fun t : ℝ =>
      (boundaryTorus K (1, KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularCurve 1 t) :
        KnotHolonomy.Family.KnotNormalFrame.E4)) (boundaryMeridianDerivative K 1 1) 0 :=
    (hF.differentiable (by simp) (0 : ℝ)).hasDerivAt
  have hh : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
  convert! ha.scomp_of_eq (0 : ℝ) hh (by simp) using 1
  simp [Function.comp_def, KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularCurve]
  rfl

/-- Exact ordinary derivative normalization of the actual one-turn framed-longitude loop. -/
theorem normalizedFramedLongitudeAmbient_hasDerivAt (K : Representative) :
    HasDerivAt (normalizedFramedLongitudeAmbient K)
      ((2 * Real.pi) • boundaryLongitudeDerivative K 1 1) 0 := by
  let : Fact (Module.finrank ℝ KnotHolonomy.Family.KnotNormalFrame.E4 = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hF : ContDiff ℝ ∞ (fun t : ℝ =>
      (boundaryTorus K (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularCurve 1 t, 1) :
        KnotHolonomy.Family.KnotNormalFrame.E4)) :=
    ((contMDiff_coe_sphere.comp (boundaryTorus_contMDiff K)).comp
      ((KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularCurve_contMDiff 1).prodMk
        contMDiff_const)).contDiff
  have ha : HasDerivAt (fun t : ℝ =>
      (boundaryTorus K (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularCurve 1 t, 1) :
        KnotHolonomy.Family.KnotNormalFrame.E4)) (boundaryLongitudeDerivative K 1 1) 0 :=
    (hF.differentiable (by simp) (0 : ℝ)).hasDerivAt
  have hh : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
  convert! ha.scomp_of_eq (0 : ℝ) hh (by simp) using 1
  simp [Function.comp_def, KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularCurve]
  rfl

/-- Literal tangent-speed rescaling has the exact square factor in the ambient boundary determinant. -/
theorem rowFrame_det_smul_last_two (p a b c : KnotHolonomy.Family.KnotNormalFrame.E4) (q : ℝ) :
    (rowFrame p a (q • b) (q • c)).det = q^2 * (rowFrame p a b c).det := by
  simp [det_rowFrame, KnotHolonomy.Family.KnotNormalTwoFrame.cofactorCross,
    KnotHolonomy.Family.KnotNormalTwoFrame.minor3, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_succ]
  ring

/-- The literal unit-time actual based loops preserve both established outward-first orientation signs. -/
theorem normalized_peripheral_frame_sign (K : Representative) :
    0 < (rowFrame (boundaryTorus K (1, 1) : KnotHolonomy.Family.KnotNormalFrame.E4)
      (-boundaryRadialDerivative K 1 1) (deriv (normalizedFramedLongitudeAmbient K) 0)
        (deriv (normalizedMeridianAmbient K) 0)).det ∧
    0 < (rowFrame (boundaryTorus K (1, 1) : KnotHolonomy.Family.KnotNormalFrame.E4)
      (boundaryRadialDerivative K 1 1) (deriv (normalizedMeridianAmbient K) 0)
        (deriv (normalizedFramedLongitudeAmbient K) 0)).det := by
  rw [(normalizedMeridianAmbient_hasDerivAt K).deriv,
    (normalizedFramedLongitudeAmbient_hasDerivAt K).deriv,
      rowFrame_det_smul_last_two, rowFrame_det_smul_last_two]
  exact ⟨mul_pos (sq_pos_of_pos Real.two_pi_pos) (exteriorBoundaryFrame_det_pos K 1 1),
    mul_pos (sq_pos_of_pos Real.two_pi_pos) (tubeBoundaryMeridianLongitude_det_pos K 1 1)⟩
end KnotHolonomy.Family.KnotExteriorPeripheralLoops







