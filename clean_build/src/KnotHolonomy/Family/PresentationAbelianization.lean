import KnotHolonomy.Family.Presentation
import KnotHolonomy.Family.KnotLongitudeKernel

/-!
# Canonical abelianization of the MODEL C-presentation

The literal relator proves that the canonical images of the two generators
coincide. Actual free-word exponent calculations and explicit inverse maps
prove the canonical abelianization is integers for every m : Nat.
The actual-complement transport at the end is explicitly conditional on a
based group isomorphism and its positive meridian equality. No peripheral
geometric interpretation of the model longitude is asserted.
-/
noncomputable section
open Function
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace KnotHolonomy.Family.PresentationAbelianization
open CPresentation
open KnotHolonomy.Unknotting.KnotType
open KnotExteriorPeripheralLoops KnotLongitudeKernel

/-- Signed total exponent of the literal free word: both formal generators map to +1. -/
def wordExponent : FreeGroup Generator →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

@[simp] theorem wordExponent_of (g : Generator) :
    wordExponent (FreeGroup.of g) = Multiplicative.ofAdd (1 : ℤ) :=
  FreeGroup.lift_apply_of

@[simp] theorem wordExponent_word (m : ℕ) : wordExponent (word m) = 1 := by
  simp [word]

@[simp] theorem wordExponent_reverseWord (m : ℕ) : wordExponent (reverseWord m) = 1 := by
  simp [reverseWord]

/-- Reversal preserves each signed exponent; it is not group inversion. -/
theorem wordExponent_wordReverse (w : FreeGroup Generator) :
    wordExponent (wordReverse w) = wordExponent w := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp
  · intro g; simp
  · intro g; simp
  · intro u v hu hv
    simp [hu, hv, mul_comm]

@[simp] theorem wordExponent_relator (m : ℕ) : wordExponent (relator m) = 1 := by
  simp [relator]

theorem exponent_kills_relations (m : ℕ) :
    ∀ r ∈ relations m, wordExponent r = 1 := by
  intro r hr
  have h : r = relator m := by simpa [relations] using hr
  rw [h, wordExponent_relator]

/-- A genuine homomorphism from the actual normal-closure MODEL quotient. -/
def integerHom (m : ℕ) : Presented m →* Multiplicative ℤ :=
  PresentedGroup.toGroup (exponent_kills_relations m)

@[simp] theorem integerHom_mk (m : ℕ) (w : FreeGroup Generator) :
    integerHom m (PresentedGroup.mk (relations m) w) = wordExponent w := rfl

@[simp] theorem integerHom_meridian (m : ℕ) :
    integerHom m (CPresentation.meridian m) = Multiplicative.ofAdd (1 : ℤ) := by
  simp [CPresentation.meridian, integerHom, PresentedGroup.toGroup.of]

@[simp] theorem integerHom_secondGenerator (m : ℕ) :
    integerHom m (secondGenerator m) = Multiplicative.ofAdd (1 : ℤ) := by
  simp [secondGenerator, integerHom, PresentedGroup.toGroup.of]

@[simp] theorem integerHom_presentedWord (m : ℕ) : integerHom m (presentedWord m) = 1 := by
  simp [presentedWord]

/-- The actual frozen MODEL longitude word has integer value0; no boundary curve is identified. -/
@[simp] theorem integerHom_longitude (m : ℕ) : integerHom m (longitude m) = 1 := by
  simp [longitude, wordExponent_wordReverse]

/-- The actual displayed relation forces equality in every commutative target. -/
theorem commutative_generators_eq (m : ℕ) {A : Type*} [CommGroup A]
    (f : Presented m →* A) : f (CPresentation.meridian m) = f (secondGenerator m) := by
  have h := congrArg f (relation m)
  simp only [map_mul, map_pow] at h
  rw [mul_comm (f (presentedWord m) ^ m) (f (secondGenerator m))] at h
  exact mul_right_cancel h

/-- Equality is proved in the native canonical abelianization, not supplied as a field. -/
theorem abelianization_generators_eq (m : ℕ) :
    Abelianization.of (CPresentation.meridian m) = Abelianization.of (secondGenerator m) :=
  commutative_generators_eq m Abelianization.of

/-- Literal integer powers of the canonical meridian image give the inverse homomorphism. -/
def integerPowers (m : ℕ) : Multiplicative ℤ →* Abelianization (Presented m) where
  toFun n := Abelianization.of (CPresentation.meridian m) ^ n.toAdd
  map_one' := by simp
  map_mul' n k := by
    change _ ^ (n.toAdd + k.toAdd) = _ ^ n.toAdd * _ ^ k.toAdd
    exact zpow_add _ _ _

@[simp] theorem integerPowers_apply (m : ℕ) (n : Multiplicative ℤ) :
    integerPowers m n = Abelianization.of (CPresentation.meridian m) ^ n.toAdd := rfl

/-- Native quotient generator extensionality proves the inverse on the entire MODEL group. -/
theorem integerPowers_integerHom (m : ℕ) :
    (integerPowers m).comp (integerHom m) =
      (Abelianization.of : Presented m →* Abelianization (Presented m)) := by
  apply PresentedGroup.ext
  intro g
  cases g with
  | a => simp [CPresentation.meridian, integerHom, integerPowers, PresentedGroup.toGroup.of]
  | b =>
      change integerPowers m (integerHom m (secondGenerator m)) = Abelianization.of (secondGenerator m)
      rw [integerHom_secondGenerator, integerPowers_apply]
      simpa using abelianization_generators_eq m

/-- A genuine canonical Abelianization equivalence, constructed for every m including0. -/
def abelianizationEquiv (m : ℕ) : Abelianization (Presented m) ≃* Multiplicative ℤ where
  toFun := Abelianization.lift (integerHom m)
  invFun := integerPowers m
  left_inv x := by
    refine QuotientGroup.induction_on x ?_
    intro g
    change integerPowers m (integerHom m g) = Abelianization.of g
    exact DFunLike.congr_fun (integerPowers_integerHom m) g
  right_inv n := by
    simp only [integerPowers_apply, map_zpow, Abelianization.lift_apply_of, integerHom_meridian]
    change Multiplicative.ofAdd (n.toAdd • (1 : ℤ)) = n
    simp
  map_mul' := map_mul _

@[simp] theorem abelianizationEquiv_of (m : ℕ) (g : Presented m) :
    abelianizationEquiv m (Abelianization.of g) = integerHom m g := rfl

@[simp] theorem abelianizationEquiv_meridian (m : ℕ) :
    abelianizationEquiv m (Abelianization.of (CPresentation.meridian m)) = Multiplicative.ofAdd (1 : ℤ) := by
  simp

@[simp] theorem longitude_abelianization_zero (m : ℕ) : Abelianization.of (longitude m) = 1 := by
  apply (abelianizationEquiv m).injective
  simp

/-- The displayed relation and actual quotient generation determine every normalized integer map. -/
theorem normalized_integerHom_unique (m : ℕ) (f : Presented m →* Multiplicative ℤ)
    (hmu : f (CPresentation.meridian m) = Multiplicative.ofAdd (1 : ℤ)) : f = integerHom m := by
  apply PresentedGroup.ext
  intro g
  cases g with
  | a => exact hmu.trans (integerHom_meridian m).symm
  | b => exact (commutative_generators_eq m f).symm.trans (hmu.trans (integerHom_secondGenerator m).symm)

/-- Only a supplied ACTUAL based group isomorphism constructs this actual canonical bridge. -/
def transportedAbelianization (K : Representative) (m : ℕ)
    (Phi : ComplementGroup K ≃* Presented m) :
    Abelianization (ComplementGroup K) ≃* Multiplicative ℤ :=
  Phi.abelianizationCongr.trans (abelianizationEquiv m)

/-- The actual positive-meridian correspondence is an explicit input, not an identification claim. -/
theorem transportedAbelianization_meridian (K : Representative) (m : ℕ)
    (Phi : ComplementGroup K ≃* Presented m)
    (hPhi : Phi (complementMeridian K) = CPresentation.meridian m) :
    transportedAbelianization K m Phi (Abelianization.of (complementMeridian K)) =
      Multiplicative.ofAdd (1 : ℤ) := by
  change integerHom m (Phi (complementMeridian K)) = Multiplicative.ofAdd (1 : ℤ)
  rw [hPhi, integerHom_meridian]

/-- Conditional transport instantiates the already-proved actual boundary positive-kernel criterion. -/
theorem transported_boundary_zero_slope_exists_unique (K : Representative) (m : ℕ)
    (Phi : ComplementGroup K ≃* Presented m)
    (hPhi : Phi (complementMeridian K) = CPresentation.meridian m) :
    ∃! p : TorusGroup, (torusDeckEquiv p).toAdd.2 = 1 ∧
      Abelianization.of (boundaryComplementHom K p) = 1 :=
  canonical_oriented_zero_slope_exists_unique K (transportedAbelianization K m Phi)
    (transportedAbelianization_meridian K m Phi hPhi)

/-- Under the supplied isomorphism, the pulled-back MODEL word is actual Abelianization-zero.
Its boundary realization and positive core degree are still separate obligations. -/
theorem transported_model_longitude_zero (K : Representative) (m : ℕ)
    (Phi : ComplementGroup K ≃* Presented m) :
    Abelianization.of (Phi.symm (longitude m)) = 1 := by
  apply (transportedAbelianization K m Phi).injective
  simp [transportedAbelianization]


/-- Unwrapped integer value of the actual literal free C-word. -/
theorem word_integer_value_zero (m : ℕ) : (wordExponent (word m)).toAdd = 0 := by
  rw [wordExponent_word]
  rfl

/-- Unwrapped integer value0 of the frozen MODEL inverse-reversal longitude word. -/
theorem longitude_integer_value_zero (m : ℕ) : (integerHom m (longitude m)).toAdd = 0 := by
  rw [integerHom_longitude]
  rfl

/-- The explicitly supplied actual isomorphism and positive-meridian proof determine every actual normalized map. -/
theorem transported_normalized_integerMap_unique (K : Representative) (m : ℕ)
    (Phi : ComplementGroup K ≃* Presented m)
    (hPhi : Phi (complementMeridian K) = CPresentation.meridian m)
    (L : ComplementGroup K →* Multiplicative ℤ)
    (hmu : L (complementMeridian K) = Multiplicative.ofAdd (1 : ℤ)) :
    L = integerMapOfAbelianization K (transportedAbelianization K m Phi) :=
  normalized_integerMap_unique K (transportedAbelianization K m Phi)
    (transportedAbelianization_meridian K m Phi hPhi) L hmu
end KnotHolonomy.Family.PresentationAbelianization

