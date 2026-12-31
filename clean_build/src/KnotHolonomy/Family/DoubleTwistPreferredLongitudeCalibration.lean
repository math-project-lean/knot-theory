import KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord
import KnotHolonomy.ConcreteLongitude

noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.Family.DoubleTwistPreferredLongitudeCalibration

open KnotHolonomy KnotHolonomy.Unknotting KnotHolonomy.Geometry
open KnotExteriorPeripheralLoops DoubleTwistCutMeridians
open DoubleTwistBoundaryLongitudeTrace DoubleTwistParallelFraming
open DoubleTwistCanonicalPeripheral DoubleTwistPresentationComparison
open KnotHolonomy.Dots.Interface KnotHolonomy.Dots.V2

/-- The actual integer map is the original normalized presentation augmentation. -/
theorem actualIntegerMap_presentation (m : ℕ)
    (g : ComplementGroup (positiveRepresentative m)) :
    actualIntegerMap m g = PresentationAbelianization.integerHom m
      (positiveComplementPi1EquivCPresentation m g) := by
  let L : ComplementGroup (positiveRepresentative m) →* Multiplicative ℤ :=
    (PresentationAbelianization.integerHom m).comp
      (positiveComplementPi1EquivCPresentation m).toMonoidHom
  have hL : L (complementMeridian (positiveRepresentative m)) = Multiplicative.ofAdd (1 : ℤ) := by
    change PresentationAbelianization.integerHom m
      (positiveComplementPi1EquivCPresentation m (complementMeridian (positiveRepresentative m))) = _
    rw [positiveComplementPi1EquivCPresentation_meridian, PresentationAbelianization.integerHom_meridian]
  exact (DFunLike.congr_fun (actualIntegerMap_unique m L hL) g).symm

/-- The inverse-reversal model longitude has actual normalized augmentation zero. -/
theorem model_longitude_integer_one (m : ℕ) :
    PresentationAbelianization.integerHom m (CPresentation.longitude m) = 1 := by
  change (PresentationAbelianization.integerHom m (CPresentation.longitude m)).toAdd = 0
  exact PresentationAbelianization.longitude_integer_value_zero m

/-- The order-sensitive normalized equivalence, not the unnormalized base map. -/
theorem normalized_modelCutWord (m : ℕ) :
    cutPresentedEquivCPresentation m (modelCutWord m) = CPresentation.longitude m := by
  change cutPresentedEquivCPresentation m (((cutP m)^m)⁻¹ * ((cutS m)^m)⁻¹) = _
  rw [← modelLongitude_preimage_word m]
  exact (cutPresentedEquivCPresentation m).apply_symm_apply (CPresentation.longitude m)

/-- Every actual spatial-word witness has the unique geometric augmentation value.
The meridian is the SAME positively normalized actual meridian, with integer+1. -/
theorem actual_word_correction_integer (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) (e : ℤ)
    (hword : DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (diagramSpatialClass m δ hδ hmax) = modelCutWord m * (cutA m)^e) :
    e = rawFraming m := by
  have hraw : positiveComplementPi1EquivCPresentation m (rawComplementClass m) =
      CPresentation.longitude m * (CPresentation.meridian m)^e := by
    change cutPresentedEquivCPresentation m
      (DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
        (boundaryComplementHom (positiveRepresentative m) (diagramTorusClass m))) = _
    rw [← diagramSpatialClass_cutPresented m δ hδ hmax, hword, map_mul, map_zpow,
      normalized_modelCutWord, cutPresentedEquivCPresentation_A]
  have hint := congrArg (PresentationAbelianization.integerHom m) hraw
  rw [map_mul, map_zpow, model_longitude_integer_one,
    PresentationAbelianization.integerHom_meridian, one_mul] at hint
  have hactual : actualIntegerMap m (rawComplementClass m) = Multiplicative.ofAdd e := by
    rw [actualIntegerMap_presentation]
    simpa only [← ofAdd_zsmul, Int.zsmul_eq_mul, mul_one] using hint
  have h := congrArg Multiplicative.toAdd hactual
  have hcal : rawFraming m = e := by
    simpa only [rawFraming, toAdd_ofAdd] using h
  exact hcal.symm

/-- No existential/desired correction remains in the actual raw spatial word. -/
theorem actual_raw_word_calibrated (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) :
    DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (diagramSpatialClass m δ hδ hmax) = modelCutWord m * (cutA m)^(rawFraming m) := by
  obtain ⟨e, hword⟩ := DoubleTwistSpatialLongitudeWord.actual_spatial_parallel_word m δ hδ hmax
  exact (actual_word_correction_integer m δ hδ hmax e hword) ▸ hword

/-- Uniqueness is an augmentation calculation, without torsion or framing-zero assumptions. -/
theorem actual_word_correction_unique (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) (e₁ e₂ : ℤ)
    (h₁ : DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (diagramSpatialClass m δ hδ hmax) = modelCutWord m * (cutA m)^e₁)
    (h₂ : DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (diagramSpatialClass m δ hδ hmax) = modelCutWord m * (cutA m)^e₂) : e₁ = e₂ :=
  (actual_word_correction_integer m δ hδ hmax e₁ h₁).trans
    (actual_word_correction_integer m δ hδ hmax e₂ h₂).symm

/-- The same actual preferred class has the literal normalized cut word. -/
theorem actual_preferred_cut_word (m : ℕ) (hm : 2 ≤ m) :
    DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
      (preferredLongitude m) = modelCutWord m := by
  apply (cutPresentedEquivCPresentation m).injective
  change positiveComplementPi1EquivCPresentation m (preferredLongitude m) = _
  rw [DoubleTwistSpatialLongitudeWord.actual_preferredLongitude_presentation m hm,
    normalized_modelCutWord]

/-- The computed actual meridian correction cancels in the preferred peripheral word. -/
theorem actual_corrected_raw_cut_word (m : ℕ) (hm : 2 ≤ m) :
    DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
      (rawComplementClass m * complementMeridian (positiveRepresentative m)^(-rawFraming m)) =
        ((cutP m)^m)⁻¹ * ((cutS m)^m)⁻¹ := by
  rw [rawComplementClass_corrected]
  exact actual_preferred_cut_word m hm

/-- Literal existing free-group inverse-reversal word, with the original orientation. -/
theorem actual_preferred_explicit_model_word (m : ℕ) (hm : 2 ≤ m) :
    positiveComplementPi1EquivCPresentation m (preferredLongitude m) =
      PresentedGroup.mk (CPresentation.relations m)
        (((CPresentation.word m)^m * CPresentation.wordReverse ((CPresentation.word m)^m))⁻¹) :=
  DoubleTwistSpatialLongitudeWord.actual_preferredLongitude_presentation m hm

/-- The denominator in the existing explicitly normalized model longitude ratio. -/
def explicitLongitudeDenominator (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) : ℂ :=
  diagonalMeridian (RepresentationInput.angle m x) *
      (diagonalA m ((concretePhaseModel m hm).u (RepresentationInput.angle m x)) : ℂ) -
    (diagonalMeridian (RepresentationInput.angle m x))⁻¹ *
      (diagonalB m ((concretePhaseModel m hm).u (RepresentationInput.angle m x)) : ℂ)

/-- This is the existing explicit ratio, not a replacement eigenphase convention. -/
def explicitLongitudePhase (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) : ℂ :=
  diagonalLongitudeRatio m ((concretePhaseModel m hm).u (RepresentationInput.angle m x))
    (RepresentationInput.angle m x)

theorem explicitLongitudeDenominator_ne_zero (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) :
    explicitLongitudeDenominator m hm x ≠ 0 :=
  (concreteLongitude_formula m hm (RepresentationInput.angle m x)
    (RepresentationInput.angle_mem_closed m hm x)).1

/-- Birth-normalized beta and the original 2pi-holonomy angle are retained. -/
theorem explicitLongitudePhase_eq_original (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) :
    explicitLongitudePhase m hm x = RepresentationInput.modelLongitudePhase m hm x :=
  concreteLongitude_eq_exp_phase m hm (RepresentationInput.angle m x)
    (RepresentationInput.angle_mem_closed m hm x)

/-- Unconditional SAME original vector, actual meridian and actual preferred longitude.
Only permissible original family/representation parameters appear; no desired word/frame input. -/
theorem actual_same_vector_explicit_eigenphases (m : ℕ) (hm : 2 ≤ m)
    (x : ParameterInterval m) (hx : x ∈ spectralParameters m) :
    RepresentationInput.eigenvector m hm x hx ≠ 0 ∧
      (RepresentationInput.representation m hm x hx (complementMeridian (positiveRepresentative m)) :
        SU2Characters.CMatrix).mulVec (RepresentationInput.eigenvector m hm x hx) =
          RepresentationInput.meridianPhase m hm x • RepresentationInput.eigenvector m hm x hx ∧
      (RepresentationInput.representation m hm x hx (preferredLongitude m) : SU2Characters.CMatrix).mulVec
        (RepresentationInput.eigenvector m hm x hx) =
          explicitLongitudePhase m hm x • RepresentationInput.eigenvector m hm x hx := by
  obtain ⟨hne, hmu, hl⟩ :=
    DoubleTwistSpatialLongitudeWord.actual_same_vector_preferred_eigenvalues m hm x hx
  refine ⟨hne, hmu, ?_⟩
  rw [explicitLongitudePhase_eq_original]
  exact hl

#print axioms actualIntegerMap_presentation
#print axioms actual_word_correction_integer
#print axioms actual_raw_word_calibrated
#print axioms actual_corrected_raw_cut_word
#print axioms actual_preferred_explicit_model_word
#print axioms explicitLongitudeDenominator_ne_zero
#print axioms actual_same_vector_explicit_eigenphases

end KnotHolonomy.Family.DoubleTwistPreferredLongitudeCalibration
