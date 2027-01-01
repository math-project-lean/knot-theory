import KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates

/-! Exact left inverse to the ORIGINAL incoming native meridian circle.
The normal coordinate, radius and frame are unchanged. This does not yet
assert the homotopy inverse or incoming acyclicity. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceUnknotRetraction
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261031.NativeActualMeridianCircle
open SourceUnknotNormalCoordinates

abbrev IncomingComplement := Complement unknotRepresentative

def incomingNormalValue (p : IncomingComplement) : E2 :=
  unknotNormalReadout (p.val : EuclideanSpace ℝ (Fin 4))

theorem incomingNormalValue_ne_zero (p : IncomingComplement) : incomingNormalValue p ≠ 0 :=
  unknotNormalReadout_complement_ne_zero p

theorem incomingNormalValue_continuous : Continuous incomingNormalValue :=
  unknotNormalReadout.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- Unit direction in the SAME original two-normal coordinate plane. -/
def incomingNormalDirection (p : IncomingComplement) : Circle :=
  ⟨Complex.orthonormalBasisOneI.repr.symm
      (‖incomingNormalValue p‖⁻¹ • incomingNormalValue p), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Complex.orthonormalBasisOneI.repr.symm.norm_map, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (incomingNormalValue_ne_zero p))⟩

theorem incomingNormalDirection_coordinates (p : IncomingComplement) :
    circleCoordinates (incomingNormalDirection p) =
      ‖incomingNormalValue p‖⁻¹ • incomingNormalValue p := by
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply _

theorem incomingNormalDirection_continuous : Continuous incomingNormalDirection := by
  have hn : Continuous (fun p : IncomingComplement => ‖incomingNormalValue p‖⁻¹) :=
    incomingNormalValue_continuous.norm.inv₀
      (fun p => norm_ne_zero_iff.mpr (incomingNormalValue_ne_zero p))
  exact (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
    (hn.smul incomingNormalValue_continuous)).subtype_mk _

def incomingMeridianRetraction : C(IncomingComplement, Circle) :=
  ⟨incomingNormalDirection, incomingNormalDirection_continuous⟩

/-- Literal projection of the actual normalized native tube formula. -/
theorem incomingNormalValue_meridian (r : TubeRadial unknotRepresentative) (z : Circle) :
    incomingNormalValue (nativeActualMeridianCircle unknotRepresentative 1 r z) =
      (scale ((r : ℝ) • circleCoordinates z) * (r : ℝ)) • circleCoordinates z := by
  change unknotNormalReadout
    (ambientTube unknotRepresentative (1, (r : ℝ) • circleCoordinates z)) = _
  rw [ambientTube, map_smul, map_add, unknotNormalReadout_position,
    unknotNormalReadout_normal, zero_add, smul_smul]

/-- The actual native circle is a section, with no source reparametrization. -/
theorem incomingMeridianRetraction_meridian
    (r : TubeRadial unknotRepresentative) (z : Circle) :
    incomingMeridianRetraction (nativeActualMeridianCircle unknotRepresentative 1 r z) = z := by
  apply circleCoordinates_injective
  change circleCoordinates (incomingNormalDirection _) = circleCoordinates z
  rw [incomingNormalDirection_coordinates, incomingNormalValue_meridian]
  have hp : 0 < scale ((r : ℝ) • circleCoordinates z) * (r : ℝ) :=
    mul_pos (scale_pos _) r.property.1
  rw [norm_smul, Real.norm_of_nonneg hp.le, circleCoordinates_norm, mul_one,
    smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

#print axioms incomingNormalValue_ne_zero
#print axioms incomingNormalDirection_coordinates
#print axioms incomingNormalDirection_continuous
#print axioms incomingNormalValue_meridian
#print axioms incomingMeridianRetraction_meridian
end KnotHolonomy.ContractRevision20261109.SourceUnknotRetraction
