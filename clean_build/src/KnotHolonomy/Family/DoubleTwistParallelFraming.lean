import KnotHolonomy.Family.DoubleTwistBoundaryLongitudeTrace
import KnotHolonomy.Dots.V2.RepresentationInput

/-!
# Actual parallel framing and the remaining exact spatial-word receiver

The raw parallel has the actual boundary torus class constructed in Trace.
Its integer framing is computed by the existing actual normalized character,
not assumed zero. Meridian correction gives the genuine preferred class.
An exact actual spatial word up to an integer meridian power suffices for the
model/preferred phase receiver. That geometric word premise is still unproved.
-/
noncomputable section
set_option autoImplicit false
open Function
namespace KnotHolonomy.Family.DoubleTwistParallelFraming
open DoubleTwistCutMeridians DoubleTwistBoundaryLongitudeTrace
open DoubleTwistPresentationComparison DoubleTwistCanonicalPeripheral
open KnotExteriorPeripheralLoops
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.V2

/-- The class of the actual raw parallel, at the frozen positive complement base. -/
def rawComplementClass (m : ℕ) : ComplementGroup (positiveRepresentative m) :=
  boundaryComplementHom (positiveRepresentative m) (diagramTorusClass m)

/-- Its actual canonical integer value; no zero-framing assertion is made. -/
def rawFraming (m : ℕ) : ℤ := (actualIntegerMap m (rawComplementClass m)).toAdd

/-- A genuine product of the actual boundary class and an actual meridian loop. -/
def correctedDiagramClass (m : ℕ) (e : ℤ) : TorusGroup :=
  diagramTorusClass m * torusMeridianClass ^ (-e)

theorem correctedDiagramClass_core (m : ℕ) (e : ℤ) :
    (torusDeckEquiv (correctedDiagramClass m e)).toAdd.2 = 1 := by
  rw [correctedDiagramClass, map_mul, map_zpow, torusDeckEquiv_meridian]
  change ((torusDeckEquiv (diagramTorusClass m)).toAdd + (-e) • ((1 : ℤ),0)).2 = 1
  simpa using diagramTorusClass_core_degree m

/-- The class correction is induced by the existing literal smooth torus shear.
This is not a new smoothness assertion for the concatenated raw loop. -/
theorem correctedDiagramClass_eq_shear (m : ℕ) (e : ℤ) :
    correctedDiagramClass m e = KnotFramingCorrection.torusFramingHom (-e) (diagramTorusClass m) := by
  apply torusDeckEquiv.injective
  rw [correctedDiagramClass, map_mul, map_zpow, torusDeckEquiv_meridian,
    KnotFramingCorrection.torusFramingHom_deck]
  change Multiplicative.ofAdd ((torusDeckEquiv (diagramTorusClass m)).toAdd + (-e) • ((1 : ℤ),0)) =
    Multiplicative.ofAdd ((torusDeckEquiv (diagramTorusClass m)).toAdd.1 +
      (-e) * (torusDeckEquiv (diagramTorusClass m)).toAdd.2,
        (torusDeckEquiv (diagramTorusClass m)).toAdd.2)
  apply congrArg Multiplicative.ofAdd
  ext <;> simp [diagramTorusClass_core_degree]

theorem correctedDiagramClass_boundary (m : ℕ) (e : ℤ) :
    boundaryComplementHom (positiveRepresentative m) (correctedDiagramClass m e) =
      rawComplementClass m * complementMeridian (positiveRepresentative m) ^ (-e) := by
  simp only [correctedDiagramClass, map_mul, map_zpow, rawComplementClass, complementMeridian]

theorem rawFraming_coordinates (m : ℕ) :
    rawFraming m = (torusDeckEquiv (diagramTorusClass m)).toAdd.1 + correctionInteger m := by
  have h := KnotLongitudeKernel.boundary_integer_coordinates (positiveRepresentative m)
    (actualIntegerMap m) (actualIntegerMap_meridian m) (diagramTorusClass m)
  rw [diagramTorusClass_core_degree, mul_one] at h
  exact congrArg Multiplicative.toAdd h

theorem correctedDiagramClass_integer_zero (m : ℕ) :
    actualIntegerMap m (boundaryComplementHom (positiveRepresentative m)
      (correctedDiagramClass m (rawFraming m))) = 1 := by
  rw [correctedDiagramClass_boundary, map_mul, map_zpow, actualIntegerMap_meridian]
  change Multiplicative.ofAdd (rawFraming m + (-rawFraming m) • (1 : ℤ)) = Multiplicative.ofAdd 0
  simp

/-- The explicit meridian correction is exactly the existing preferred torus class. -/
theorem correctedDiagramClass_eq_preferred (m : ℕ) :
    correctedDiagramClass m (rawFraming m) = preferredBoundaryClass m := by
  have h := (boundary_integer_kernel m (correctedDiagramClass m (rawFraming m))).mp
    (correctedDiagramClass_integer_zero m)
  simpa only [correctedDiagramClass_core, zpow_one] using h

theorem rawComplementClass_corrected (m : ℕ) :
    rawComplementClass m * complementMeridian (positiveRepresentative m) ^ (-rawFraming m) =
      preferredLongitude m := by
  rw [← correctedDiagramClass_boundary, correctedDiagramClass_eq_preferred,
    preferredLongitude_boundary]

theorem actual_spatial_parallel_boundary (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    DoubleTwistComplementPushout.positiveBoundaryGroupEquiv m (diagramSpatialClass m δ hδ hmax) =
      rawComplementClass m := diagramSpatialClass_boundary m δ hδ hmax

theorem actual_spatial_parallel_corrected (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    DoubleTwistComplementPushout.positiveBoundaryGroupEquiv m (diagramSpatialClass m δ hδ hmax) *
      complementMeridian (positiveRepresentative m) ^ (-rawFraming m) = preferredLongitude m := by
  rw [actual_spatial_parallel_boundary, rawComplementClass_corrected]

/-- This is only an abbreviation of the already fixed literal target word. -/
def modelCutWord (m : ℕ) : DoubleTwistComplementPushout.CutPresented m :=
  ((cutP m)^m)⁻¹ * ((cutS m)^m)⁻¹

/-- Algebraic consequence of the actual cut relations, with both inner powers retained. -/
theorem cutS_conjugacy (m : ℕ) :
    cutS m = ((cutQ m)^m)⁻¹ * (cutP m)⁻¹ * (cutQ m)^m := by
  have hq : cutQ m = (cutA m)⁻¹ * (cutD m)⁻¹ := by
    rw [cutQ, ← cut_relation0]
  have hp : cutP m = cutA m * ((cutQ m)^m * (cutA m)⁻¹ * ((cutQ m)^m)⁻¹) := by
    rw [cutP, cut_relation1, ← cut_relation0]
  have hi : cutA m * cutD m = cutA m * (cutQ m)⁻¹ * (cutA m)⁻¹ := by
    rw [hq]
    group
  have hc : (cutA m * (cutQ m)⁻¹ * (cutA m)⁻¹)^m =
      cutA m * ((cutQ m)^m)⁻¹ * (cutA m)⁻¹ := by
    simpa only [MulAut.conj_apply, inv_pow] using
      (map_pow (MulAut.conj (cutA m)) ((cutQ m)⁻¹) m).symm
  rw [cutS, ← hq, hi, hc, hp]
  group

/-- This proves the word algebra, not the still missing geometric gate identifications. -/
theorem reversed_gate_product (m : ℕ) :
    ((cutP m)^m)⁻¹ * ((cutQ m)^m)⁻¹ * (cutP m)^m * (cutQ m)^m = modelCutWord m := by
  have hc : (cutS m)^m = ((cutQ m)^m)⁻¹ * ((cutP m)^m)⁻¹ * (cutQ m)^m := by
    rw [cutS_conjugacy]
    simpa only [MulAut.conj_apply, inv_inv, inv_pow] using
      (map_pow (MulAut.conj (((cutQ m)^m)⁻¹)) ((cutP m)⁻¹) m).symm
  rw [modelCutWord, hc]
  group

/-- The actual geometric word remains the explicit hypothesis of this receiver. -/
theorem corrected_cut_word_of_spatial_word (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (e : ℤ)
    (hword : DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (diagramSpatialClass m δ hδ hmax) = modelCutWord m * (cutA m)^e) :
    DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
      (boundaryComplementHom (positiveRepresentative m) (correctedDiagramClass m e)) =
        modelCutWord m := by
  rw [correctedDiagramClass_boundary, map_mul, map_zpow]
  change DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
      (boundaryComplementHom (positiveRepresentative m) (diagramTorusClass m)) *
    (DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
      (complementMeridian (positiveRepresentative m))) ^ (-e) = modelCutWord m
  rw [← diagramSpatialClass_cutPresented m δ hδ hmax, hword,
    DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented_meridian_eq_of]
  change (modelCutWord m * (cutA m)^e) * (cutA m)^(-e) = modelCutWord m
  simp only [zpow_neg, mul_assoc, mul_inv_cancel, mul_one]

theorem presentation_preferred_of_spatial_word (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (e : ℤ)
    (hword : DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (diagramSpatialClass m δ hδ hmax) = modelCutWord m * (cutA m)^e) :
    positiveComplementPi1EquivCPresentation m (preferredLongitude m) = CPresentation.longitude m :=
  presentation_preferredLongitude_of_cut_boundary_core m (correctedDiagramClass m e)
    (correctedDiagramClass_core m e) (corrected_cut_word_of_spatial_word m δ hδ hmax e hword)

/-- The unchanged actual representation and common vector consume the exact raw-word premise. -/
theorem same_vector_preferred_eigenvalues_of_spatial_word
    (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (hx : x ∈ spectralParameters m)
    (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (e : ℤ)
    (hword : DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (diagramSpatialClass m δ hδ hmax) = modelCutWord m * (cutA m)^e) :
    RepresentationInput.eigenvector m hm x hx ≠ 0 ∧
      (RepresentationInput.representation m hm x hx (complementMeridian (positiveRepresentative m)) :
        SU2Characters.CMatrix).mulVec (RepresentationInput.eigenvector m hm x hx) =
          RepresentationInput.meridianPhase m hm x • RepresentationInput.eigenvector m hm x hx ∧
      (RepresentationInput.representation m hm x hx (preferredLongitude m) : SU2Characters.CMatrix).mulVec
        (RepresentationInput.eigenvector m hm x hx) =
          RepresentationInput.modelLongitudePhase m hm x • RepresentationInput.eigenvector m hm x hx :=
  RepresentationInput.same_vector_preferred_eigenvalues_of_cut_boundary_core m hm x hx
    (correctedDiagramClass m e) (correctedDiagramClass_core m e)
    (corrected_cut_word_of_spatial_word m δ hδ hmax e hword)

end KnotHolonomy.Family.DoubleTwistParallelFraming
