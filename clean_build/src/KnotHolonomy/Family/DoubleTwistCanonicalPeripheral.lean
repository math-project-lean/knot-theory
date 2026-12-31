import KnotHolonomy.Family.DoubleTwistPresentationComparison
import KnotHolonomy.Family.PresentationAbelianization

/-!
# Actual canonical integer character and positive boundary longitude

The genuine positive S3 presentation and meridian theorem now supply the formerly
conditional E/hE inputs. The preferred boundary class is represented by the literal
corrected embedded curve in the existing tube. The model word still requires an
actual boundary realization with positive core degree; zero abelianization alone
is not asserted to identify that word with this curve.
-/
noncomputable section
open Function Topology
open scoped Manifold ContDiff
namespace KnotHolonomy.Family.DoubleTwistCanonicalPeripheral
open DoubleTwistCutMeridians DoubleTwistPresentationComparison
open KnotExteriorPeripheralLoops KnotFramingCorrection KnotLongitudeKernel
open PresentationAbelianization
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- Canonical abelianization of the actual positive S3 complement, with no Phi input. -/
def actualAbelianization (m : ℕ) :
    Abelianization (ComplementGroup (positiveRepresentative m)) ≃* Multiplicative ℤ :=
  transportedAbelianization (positiveRepresentative m) m (positiveComplementPi1EquivCPresentation m)

theorem actualAbelianization_meridian (m : ℕ) :
    actualAbelianization m (Abelianization.of (complementMeridian (positiveRepresentative m))) =
      Multiplicative.ofAdd (1 : ℤ) :=
  transportedAbelianization_meridian _ m (positiveComplementPi1EquivCPresentation m)
    (positiveComplementPi1EquivCPresentation_meridian m)

def actualIntegerMap (m : ℕ) : ComplementGroup (positiveRepresentative m) →* Multiplicative ℤ :=
  integerMapOfAbelianization (positiveRepresentative m) (actualAbelianization m)

theorem actualIntegerMap_apply (m : ℕ) (g : ComplementGroup (positiveRepresentative m)) :
    actualIntegerMap m g = actualAbelianization m (Abelianization.of g) := rfl

theorem actualIntegerMap_meridian (m : ℕ) :
    actualIntegerMap m (complementMeridian (positiveRepresentative m)) = Multiplicative.ofAdd (1 : ℤ) :=
  actualAbelianization_meridian m

theorem actualIntegerMap_unique (m : ℕ)
    (L : ComplementGroup (positiveRepresentative m) →* Multiplicative ℤ)
    (hmu : L (complementMeridian (positiveRepresentative m)) = Multiplicative.ofAdd (1 : ℤ)) :
    L = actualIntegerMap m :=
  normalized_integerMap_unique _ (actualAbelianization m) (actualAbelianization_meridian m) L hmu

/-- The value of the actual existing framed longitude; it is not assumed to be zero. -/
def correctionInteger (m : ℕ) : ℤ := framingNumber (positiveRepresentative m) (actualIntegerMap m)

def preferredBoundaryClass (m : ℕ) : TorusGroup := correctedTorusClass (correctionInteger m)

def preferredLongitude (m : ℕ) : ComplementGroup (positiveRepresentative m) :=
  correctedComplementLongitude (positiveRepresentative m) (correctionInteger m)

def preferredComplementMap (m : ℕ) : C(Circle, KnotComplement.Complement (positiveRepresentative m)) :=
  correctedComplementMap (positiveRepresentative m) (correctionInteger m)

def preferredSphereCurve (m : ℕ) :=
  correctedSphereCurve (positiveRepresentative m) (correctionInteger m)

theorem preferredBoundaryClass_deck (m : ℕ) :
    torusDeckEquiv (preferredBoundaryClass m) = Multiplicative.ofAdd (-correctionInteger m, (1 : ℤ)) :=
  correctedTorusClass_deck _

theorem preferredBoundaryClass_core_degree (m : ℕ) :
    (torusDeckEquiv (preferredBoundaryClass m)).toAdd.2 = 1 := by
  rw [preferredBoundaryClass_deck]
  rfl

theorem preferredLongitude_boundary (m : ℕ) :
    boundaryComplementHom (positiveRepresentative m) (preferredBoundaryClass m) = preferredLongitude m := rfl

theorem preferredLongitude_abelianization_zero (m : ℕ) :
    Abelianization.of (preferredLongitude m) = 1 :=
  corrected_longitude_abelianization_zero _ (actualAbelianization m) (actualAbelianization_meridian m)

theorem preferredBoundaryClass_unique (m : ℕ) (p : TorusGroup)
    (hcore : (torusDeckEquiv p).toAdd.2 = 1)
    (hzero : Abelianization.of (boundaryComplementHom (positiveRepresentative m) p) = 1) :
    p = preferredBoundaryClass m :=
  canonical_oriented_zero_slope_unique _ (actualAbelianization m)
    (actualAbelianization_meridian m) p hcore hzero

theorem preferredBoundaryClass_exists_unique (m : ℕ) :
    ∃! p : TorusGroup, (torusDeckEquiv p).toAdd.2 = 1 ∧
      Abelianization.of (boundaryComplementHom (positiveRepresentative m) p) = 1 :=
  canonical_oriented_zero_slope_exists_unique _ (actualAbelianization m) (actualAbelianization_meridian m)

/-- Full actual boundary integer kernel, not a subgroup-injectivity assertion. -/
theorem boundary_integer_kernel (m : ℕ) (p : TorusGroup) :
    actualIntegerMap m (boundaryComplementHom (positiveRepresentative m) p) = 1 ↔
      p = preferredBoundaryClass m ^ (torusDeckEquiv p).toAdd.2 :=
  boundary_integer_kernel_iff _ (actualIntegerMap m) (actualIntegerMap_meridian m) p

theorem preferredComplementMap_base (m : ℕ) :
    preferredComplementMap m 1 =
      KnotExterior.exteriorInclusion (positiveRepresentative m)
        (KnotExterior.boundaryPoint (positiveRepresentative m)) :=
  correctedComplementMap_base _ _

theorem preferredComplementMap_isClosedEmbedding (m : ℕ) :
    IsClosedEmbedding (preferredComplementMap m) := correctedComplementMap_isClosedEmbedding _ _

theorem preferredSphereCurve_contMDiff (m : ℕ) :
    ContMDiff (𝓡 1) (𝓡 3) ∞ (preferredSphereCurve m) := correctedSphereCurve_contMDiff _ _

theorem preferredSphereCurve_isClosedEmbedding (m : ℕ) :
    IsClosedEmbedding (preferredSphereCurve m) := correctedSphereCurve_isClosedEmbedding _ _

theorem preferredSphereCurve_mfderiv_injective (m : ℕ) (z : Circle) :
    Injective (mfderiv (𝓡 1) (𝓡 3) (preferredSphereCurve m) z) :=
  correctedSphereCurve_mfderiv_injective _ _ z

theorem preferredComplementMap_class (m : ℕ) :
    FundamentalGroup.mapOfEq (preferredComplementMap m) (preferredComplementMap_base m) positiveClass =
      preferredLongitude m := correctedComplementMap_class _ _

theorem preferredSlope_framing_invariant (m : ℕ) (d : ℤ) :
    torusFramingHom d (correctedTorusClass (correctionInteger m + d)) = preferredBoundaryClass m :=
  corrected_slope_framingShear_invariant _ (actualIntegerMap m) d

/-- Pulling back the model word proves zero abelianization, not peripherality. -/
theorem modelLongitude_preimage_zero (m : ℕ) :
    Abelianization.of ((positiveComplementPi1EquivCPresentation m).symm (CPresentation.longitude m)) = 1 :=
  transported_model_longitude_zero _ m (positiveComplementPi1EquivCPresentation m)

/-- Precisely the remaining geometric word obligation; its premises are not supplied here. -/
theorem modelLongitude_eq_preferred_of_boundary_core (m : ℕ) (p : TorusGroup)
    (hcore : (torusDeckEquiv p).toAdd.2 = 1)
    (hboundary : boundaryComplementHom (positiveRepresentative m) p =
      (positiveComplementPi1EquivCPresentation m).symm (CPresentation.longitude m)) :
    (positiveComplementPi1EquivCPresentation m).symm (CPresentation.longitude m) = preferredLongitude m := by
  have hz : Abelianization.of (boundaryComplementHom (positiveRepresentative m) p) = 1 := by
    rw [hboundary]
    exact modelLongitude_preimage_zero m
  have hp := preferredBoundaryClass_unique m p hcore hz
  rw [← hboundary, hp]
  exact preferredLongitude_boundary m

/-- The concrete cut-word interface for the remaining actual boundary construction.
Both geometric premises remain obligations; they are not deduced from exponent sums. -/
theorem presentation_preferredLongitude_of_cut_boundary_core (m : ℕ) (p : TorusGroup)
    (hcore : (torusDeckEquiv p).toAdd.2 = 1)
    (hword : DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
      (boundaryComplementHom (positiveRepresentative m) p) =
        ((cutP m)^m)⁻¹ * ((cutS m)^m)⁻¹) :
    positiveComplementPi1EquivCPresentation m (preferredLongitude m) = CPresentation.longitude m := by
  have hb : boundaryComplementHom (positiveRepresentative m) p =
      (positiveComplementPi1EquivCPresentation m).symm (CPresentation.longitude m) := by
    apply (DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m).injective
    change DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
      (boundaryComplementHom (positiveRepresentative m) p) =
      DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
        ((DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m).symm
          ((cutPresentedEquivCPresentation m).symm (CPresentation.longitude m)))
    rw [MulEquiv.apply_symm_apply, modelLongitude_preimage_word, hword]
  rw [← modelLongitude_eq_preferred_of_boundary_core m p hcore hb, MulEquiv.apply_symm_apply]

end KnotHolonomy.Family.DoubleTwistCanonicalPeripheral