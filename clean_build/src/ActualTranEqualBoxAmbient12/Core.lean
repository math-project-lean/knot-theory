import KnotHolonomy.Family.DoubleTwistConwayIdentification
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Basic

/-!
# Equal-box convention obstruction and explicit mirror-family transport

The integer fraction calculations concern the existing literal
`SignedConwayTwoBox.numeratorFraction`; no rational-knot classification is
assumed. In particular they do not prove chirality of the native knot quotient.
The positive result concerns the reflected actual curve, not the original
actual curve. Both ambient movies used below start at the identity.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace ActualTranEqualBoxAmbient12

open KnotHolonomy.Family KnotHolonomy.Geometry KnotHolonomy.Unknotting
open KnotHolonomy.Topology.SignedConwayTwoBox
open NormalizedIntegerTangle

/-- Positive numerator used by the literal equal-box fraction. -/
def fractionNumerator (m : ℕ) : ℤ := (2*(m:ℤ))^2-1

/-- Positive denominator used to normalize that fraction. -/
def fractionDenominator (m : ℕ) : ℤ := 2*(m:ℤ)

/-- Equal absolute coefficients with opposite signs are not palindromic signs. -/
theorem actual_KL_coefficient_pair (m : ℕ) :
    conwayCoefficients m m .positive .negative = (2*(m:ℤ),-2*(m:ℤ)) := by
  simp [conwayCoefficients,coefficient]

/-- The same physical actual endpoint has the opposite literal Tran coefficients. -/
theorem actual_Tran_coefficient_pair (m : ℕ) :
    conwayCoefficients m m .negative .positive = (-2*(m:ℤ),2*(m:ℤ)) := by
  simp [conwayCoefficients,coefficient]

/-- This formula is literal arithmetic, not a topological fraction invariant. -/
theorem literal_fraction_positive_negative (m : ℕ) (hm : 0<m) :
    numeratorFraction m m .positive .negative =
      (fractionNumerator m : ℚ)/(fractionDenominator m : ℚ) := by
  have hq : (2*(m:ℚ)) ≠ 0 := by positivity
  simp [numeratorFraction,coefficient,fractionNumerator,fractionDenominator]
  field_simp
  ring

/-- The opposite literal coefficients negate the fraction. -/
theorem literal_fraction_negative_positive (m : ℕ) (hm : 0<m) :
    numeratorFraction m m .negative .positive =
      -(fractionNumerator m : ℚ)/(fractionDenominator m : ℚ) := by
  have hq : (2*(m:ℚ)) ≠ 0 := by positivity
  simp [numeratorFraction,coefficient,fractionNumerator,fractionDenominator]
  field_simp
  ring

/-- Physical equality and literal coefficient arithmetic are distinct facts. -/
theorem actual_endpoint_same_but_literal_fraction_opposite (m : ℕ) (hm : 0<m) :
    (∀ z : Circle,
      standardCircle .tran m m .negative .positive z =
        standardCircle .kauffmanLambropoulou m m .positive .negative z) ∧
    numeratorFraction m m .negative .positive =
      -numeratorFraction m m .positive .negative := by
  refine ⟨fun _=>rfl,?_⟩
  rw [literal_fraction_negative_positive m hm,literal_fraction_positive_negative m hm]
  ring

theorem fractionNumerator_ge_three (m : ℕ) (hm : 0<m) :
    3 ≤ fractionNumerator m := by
  have hm' : (1:ℤ) ≤ m := by exact_mod_cast hm
  dsimp [fractionNumerator]
  nlinarith [sq_nonneg ((m:ℤ)-1)]

theorem fractionDenominator_pos (m : ℕ) (hm : 0<m) :
    0 < fractionDenominator m := by
  dsimp [fractionDenominator]
  positivity

/-- The exact Bezout equation also certifies that the displayed fraction is reduced. -/
theorem fraction_bezout (m : ℕ) :
    (fractionDenominator m)^2-fractionNumerator m=1 := by
  simp [fractionDenominator,fractionNumerator]

/-- The denominator is its own inverse modulo the numerator, not a mirror inverse. -/
theorem denominator_square_modEq_one (m : ℕ) :
    (fractionDenominator m)^2 ≡ 1 [ZMOD fractionNumerator m] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-1,?_⟩
  dsimp [fractionDenominator,fractionNumerator]
  ring

theorem numerator_not_dvd_two (m : ℕ) (hm : 0<m) :
    ¬fractionNumerator m ∣ (2:ℤ) := by
  intro h
  have he := Int.eq_zero_of_dvd_of_nonneg_of_lt
    (by norm_num : (0:ℤ)≤2) (by linarith [fractionNumerator_ge_three m hm]) h
  norm_num at he

/-- Arithmetic obstruction to the achiral rational-knot congruence criterion. -/
theorem denominator_square_not_modEq_neg_one (m : ℕ) (hm : 0<m) :
    ¬(fractionDenominator m)^2 ≡ -1 [ZMOD fractionNumerator m] := by
  intro h
  have hd : fractionNumerator m ∣ -(fractionNumerator m)-2 := by
    convert h.dvd using 1; dsimp [fractionDenominator,fractionNumerator]; ring
  have he : fractionNumerator m ∣ (-2:ℤ) := by
    convert dvd_add hd (dvd_refl (fractionNumerator m)) using 1; ring
  exact numerator_not_dvd_two m hm (dvd_neg.mp he)

/-- Direct comparison of q and -q also fails, including the m=1 case. -/
theorem denominator_not_modEq_neg (m : ℕ) (hm : 0<m) :
    ¬fractionDenominator m ≡ -fractionDenominator m [ZMOD fractionNumerator m] := by
  intro h
  have hd : fractionNumerator m ∣ -(2*fractionDenominator m) := by
    convert h.dvd using 1; ring
  have hmul : fractionNumerator m ∣ 2*(fractionDenominator m)^2 := by
    convert dvd_mul_of_dvd_left (dvd_neg.mp hd) (fractionDenominator m) using 1; ring
  have he : fractionNumerator m ∣ (2:ℤ) := by
    convert dvd_sub hmul (dvd_mul_right (fractionNumerator m) 2) using 1
    dsimp [fractionDenominator,fractionNumerator]
    ring
  exact numerator_not_dvd_two m hm he

/-- The two arithmetic alternatives in unoriented Schubert classification.
This definition is only arithmetic, and is not defined to be `AmbientEquiv`. -/
def SchubertArithmetic (p q q' : ℤ) : Prop :=
  q ≡ q' [ZMOD p] ∨ q*q' ≡ 1 [ZMOD p]

/-- Equal boxes pass self-inverse arithmetic; that does not identify a mirror. -/
theorem schubert_selfInverse (m : ℕ) :
    SchubertArithmetic (fractionNumerator m) (fractionDenominator m)
      (fractionDenominator m) := by
  apply Or.inr
  simpa only [pow_two] using denominator_square_modEq_one m

/-- Both mirror arithmetic alternatives fail with no topological hypotheses. -/
theorem schubert_mirror_arithmetic_false (m : ℕ) (hm : 0<m) :
    ¬SchubertArithmetic (fractionNumerator m) (fractionDenominator m)
      (-fractionDenominator m) := by
  rintro (h|h)
  · exact denominator_not_modEq_neg m hm h
  · apply denominator_square_not_modEq_neg_one m hm
    have hd : fractionNumerator m ∣ -1-(fractionDenominator m)^2 := by
      convert dvd_neg.mpr h.dvd using 1; ring
    exact Int.modEq_iff_dvd.mpr hd

/-- A genuine Euclidean reflection diffeomorphism, with determinant -1. -/
def spacePlaneMirror : SphereChart.R3 ≃ₘ⟮𝓘(ℝ,SphereChart.R3),𝓘(ℝ,SphereChart.R3)⟯
    SphereChart.R3 := planeMirrorLinearEquiv.toContinuousLinearEquiv.toDiffeomorph

@[simp] theorem spacePlaneMirror_apply (x : SphereChart.R3) :
    spacePlaneMirror x=planeMirror x := rfl

@[simp] theorem spacePlaneMirror_symm_apply (x : SphereChart.R3) :
    spacePlaneMirror.symm x=planeMirror x := rfl

@[simp] theorem planeMirror_twice (x : SphereChart.R3) :
    planeMirror (planeMirror x)=x := by
  ext j
  fin_cases j <;> simp [planeMirror]

/-- Ambient transport preserves an existing identity-start relation by conjugation.
It does not equate an embedding to its transport. -/
theorem ambientEquiv_transport {K L : KnotType.Representative}
    (h : KnotType.AmbientEquiv K L)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3) :
    KnotType.AmbientEquiv (K.transDiffeomorph e) (L.transDiffeomorph e) := by
  obtain ⟨Φ,hΦ⟩ := h
  refine ⟨Φ.transDiffeomorph e,?_⟩
  rw [TauCeti.SmoothEmbedding.range_transDiffeomorph,
    TauCeti.SmoothEmbedding.range_transDiffeomorph,Set.image_image]
  have he : (fun x=> (Φ.transDiffeomorph e).final (e x))=
      (fun x=>e (Φ.final x)) := by
    funext x
    rw [TauCeti.Diffeotopy.final_apply,TauCeti.Diffeotopy.transDiffeomorph_apply]
    simp only [e.symm_apply_apply,TauCeti.Diffeotopy.final_apply]
  change (fun x=> (Φ.transDiffeomorph e).final (e x)) '' Set.range K =
    e '' Set.range L
  rw [he,←Set.image_image,hΦ]

/-- Reflection of a representative, explicitly different from identity-start equivalence. -/
def mirrorRepresentative (K : KnotType.Representative) : KnotType.Representative :=
  K.transDiffeomorph TwoTermRationalNumerator.spherePlaneMirror

@[simp] theorem mirrorRepresentative_apply (K : KnotType.Representative) (z : Circle) :
    mirrorRepresentative K z=TwoTermRationalNumerator.spherePlaneMirror (K z) := rfl

/-- Reflection descends to the existing knot quotient by conjugating supplied movies. -/
def mirrorKnot (K : KnotType.Knot) : KnotType.Knot :=
  Quotient.map mirrorRepresentative
    (fun _ _ h=>ambientEquiv_transport h TwoTermRationalNumerator.spherePlaneMirror) K

@[simp] theorem mirrorKnot_mk (K : KnotType.Representative) :
    mirrorKnot (KnotType.mk K)=KnotType.mk (mirrorRepresentative K) := rfl

/-- This is a new, explicitly reflected actual representative. -/
def mirroredActualRepresentative (m : ℕ) : KnotType.Representative :=
  mirrorRepresentative (OrientedDoubleTwistEmbedding.actualRepresentative m)

/-- This is a new mirror-family knot, not an alias of the original actualKnot. -/
def mirroredActualKnot (m : ℕ) : KnotType.Knot :=
  KnotType.mk (mirroredActualRepresentative m)

theorem mirroredActualRepresentative_positiveChart (m : ℕ) (z : Circle) :
    mirroredActualRepresentative m z=
      OrientedSphereChart.embedding (planeMirror (DoubleTwistCurve.circleCurve m z)) := by
  rw [mirroredActualRepresentative,mirrorRepresentative_apply,
    OrientedDoubleTwistEmbedding.actualRepresentative_apply,
    TwoTermRationalNumerator.spherePlaneMirror_positiveChart]

/-- Exact representative equality for the mirror of KL, source by source. -/
theorem mirrored_KL_eq_intended (m : ℕ) :
    mirrorRepresentative (standardRepresentative .kauffmanLambropoulou m m .positive .negative)=
      standardRepresentative .tran m m .positive .negative := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  exact (DoubleTwistConwayIdentification.intended_TranRepresentative_literal_mirror m z).symm

/-- An actual identity-start sphere movie relates the mirror family to intended Tran. -/
theorem mirroredActual_intended_ambientEquiv (m : ℕ) (hm : 2≤m) :
    KnotType.AmbientEquiv (mirroredActualRepresentative m)
      (standardRepresentative .tran m m .positive .negative) := by
  have h := ambientEquiv_transport
    (DoubleTwistConwayIdentification.actual_KL_ambientEquiv m hm)
    TwoTermRationalNumerator.spherePlaneMirror
  change KnotType.AmbientEquiv (mirroredActualRepresentative m)
    (mirrorRepresentative (standardRepresentative .kauffmanLambropoulou m m .positive .negative)) at h
  rw [mirrored_KL_eq_intended] at h
  exact h

theorem mirroredActualKnot_eq_intended (m : ℕ) (hm : 2≤m) :
    mirroredActualKnot m=signedConwayKnot .tran m m .positive .negative :=
  (KnotType.mk_eq_mk_iff _ _).mpr (mirroredActual_intended_ambientEquiv m hm)

theorem mirror_actualKnot_eq_intended (m : ℕ) (hm : 2≤m) :
    mirrorKnot (OrientedDoubleTwistEmbedding.actualKnot m)=
      signedConwayKnot .tran m m .positive .negative :=
  mirroredActualKnot_eq_intended m hm

/-- The missing original-family equality is exactly an achirality obligation;
this theorem supplies no achirality premise or conclusion. -/
theorem original_intended_eq_iff_selfMirror (m : ℕ) (hm : 2≤m) :
    OrientedDoubleTwistEmbedding.actualKnot m=
        signedConwayKnot .tran m m .positive .negative ↔
      OrientedDoubleTwistEmbedding.actualKnot m=
        mirrorKnot (OrientedDoubleTwistEmbedding.actualKnot m) := by
  rw [mirror_actualKnot_eq_intended m hm]

/-- Literal full source endpoint and compact support for the REFLECTED actual curve.
Conjugation supplies identity start; reflection is not substituted for that start. -/
theorem exists_compact_mirroredActual_to_intended_diffeotopy (m : ℕ) (hm : 2≤m) :
    ∃ Ψ : TauCeti.Diffeotopy 𝓘(ℝ,SphereChart.R3) ∞ SphereChart.R3,
      ∃ K : Set SphereChart.R3, IsCompact K ∧
        (∀(t : unitInterval)(y : SphereChart.R3),y∉K→Ψ (t,y)=y) ∧
        ∀z : Circle,Ψ.final (planeMirror (DoubleTwistCurve.circleCurve m z))=
          standardCircle .tran m m .positive .negative
            (TwoBoxSourceClock.sourceDiffeomorph m z) := by
  obtain ⟨Φ,K,hK,hfix,hmove⟩ :=
    DoubleTwistConwayIdentification.exists_compact_actual_to_KL_diffeotopy m hm
  refine ⟨Φ.transDiffeomorph spacePlaneMirror,planeMirror '' K,
    hK.image spacePlaneMirror.contDiff.continuous,?_,?_⟩
  · intro t y hy
    have hy' : planeMirror y ∉ K := by
      intro h
      exact hy ⟨planeMirror y,h,planeMirror_twice y⟩
    rw [TauCeti.Diffeotopy.transDiffeomorph_apply,
      spacePlaneMirror_apply,spacePlaneMirror_symm_apply,hfix t _ hy',planeMirror_twice]
  · intro z
    rw [TauCeti.Diffeotopy.final_apply,TauCeti.Diffeotopy.transDiffeomorph_apply,
      spacePlaneMirror_apply,spacePlaneMirror_symm_apply,planeMirror_twice,
      ←TauCeti.Diffeotopy.final_apply,hmove z]
    exact (standardCircle_Tran_mirror_KL m m .positive .negative _).symm

/-- Native crossing height distinguishes the two literal endpoint functions. -/
theorem standardCircle_actual_firstCrossing_height (m : ℕ) (hm : 0<m) :
    standardCircle .kauffmanLambropoulou m m .positive .negative
      (TwoBoxProjection.crossingSource (n:=m) (k:=m) (Sum.inl (firstCell m hm)) 0) 2 = -1 := by
  rw [DoubleTwistConwayIdentification.KL_standardCircle_eq_physical,
    TwoBoxProjection.circleCurve_crossingSource]
  simp [TwoBoxProjection.crossingPosition,TwoBoxProjection.cellHeight,
    TwoBoxProjection.prefixFactor,TwoBoxProjection.prefixCount,firstCell,
    IntegerTwistTangle.decreasingWord,IntegerTwistTangle.constantWord,
    IntegerTwistTangle.HalfTurn.coefficient,SmoothTwistBox.strandSign]

theorem standardCircle_intended_firstCrossing_height (m : ℕ) (hm : 0<m) :
    standardCircle .tran m m .positive .negative
      (TwoBoxProjection.crossingSource (n:=m) (k:=m) (Sum.inl (firstCell m hm)) 0) 2 = 1 := by
  rw [standardCircle_Tran_mirror_KL]
  simp only [planeMirror,Matrix.cons_val_two]
  rw [standardCircle_actual_firstCrossing_height m hm]
  norm_num

/-- Pointwise functions are different; this is deliberately not knot-type inequality. -/
theorem actual_intended_circle_functions_ne (m : ℕ) (hm : 0<m) :
    standardCircle .kauffmanLambropoulou m m .positive .negative ≠
      standardCircle .tran m m .positive .negative := by
  intro h
  have he := congrArg (fun f=>f
    (TwoBoxProjection.crossingSource (n:=m) (k:=m) (Sum.inl (firstCell m hm)) 0) 2) h
  rw [standardCircle_actual_firstCrossing_height m hm,
    standardCircle_intended_firstCrossing_height m hm] at he
  norm_num at he

/-- The literal normalized numerator and denominator satisfy the coprimality
hypothesis of rational-knot classification, purely as integers. -/
theorem fraction_pair_isCoprime (m : ℕ) :
    IsCoprime (fractionNumerator m) (fractionDenominator m) := by
  refine ⟨-1,fractionDenominator m,?_⟩
  dsimp [fractionDenominator,fractionNumerator]
  ring

/-- The normalized denominator lies in the standard interval for m>0. -/
theorem fractionDenominator_lt_numerator (m : ℕ) (hm : 0<m) :
    fractionDenominator m < fractionNumerator m := by
  have hm' : (1:ℤ)≤m := by exact_mod_cast hm
  dsimp [fractionDenominator,fractionNumerator]
  nlinarith [sq_nonneg ((m:ℤ)-1)]

/-- Spatial reflection has the negative determinant. Conjugated movies still
start at the identity; this reflection itself is never used as such a start. -/
theorem spacePlaneMirror_coordinate_det :
    (coordinateMatrix spacePlaneMirror).det = -1 := planeMirror_det

@[simp] theorem spherePlaneMirror_twice (x : KnotType.S3) :
    TwoTermRationalNumerator.spherePlaneMirror
      (TwoTermRationalNumerator.spherePlaneMirror x)=x := by
  apply Subtype.ext
  change TwoTermRationalNumerator.ambientPlaneMirror
    (TwoTermRationalNumerator.ambientPlaneMirror (x:SphereChart.E4)) = (x:SphereChart.E4)
  simp only [TwoTermRationalNumerator.ambientPlaneMirror_apply]
  ext j
  fin_cases j <;> simp

@[simp] theorem mirrorRepresentative_twice (K : KnotType.Representative) :
    mirrorRepresentative (mirrorRepresentative K)=K := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  simp only [mirrorRepresentative_apply,spherePlaneMirror_twice]

/-- Reflection is an involution on the genuine ambient-isotopy quotient. -/
theorem mirrorKnot_involutive : Involutive mirrorKnot := by
  intro K
  induction K using Quotient.inductionOn with
  | h K =>
      change mirrorKnot (mirrorKnot (KnotType.mk K))=KnotType.mk K
      rw [mirrorKnot_mk,mirrorKnot_mk,mirrorRepresentative_twice]

/-- Same-source height negation at every actual closed numerator source. -/
theorem standardCircle_intended_height_neg (m : ℕ) (z : Circle) :
    standardCircle .tran m m .positive .negative z 2 =
      -standardCircle .kauffmanLambropoulou m m .positive .negative z 2 := by
  rw [standardCircle_Tran_mirror_KL]
  rfl

/-- The source projection is unchanged while its physical height order flips. -/
theorem intended_projection_same_height_neg (m : ℕ) (z : Circle) :
    (standardDiagram .tran m m .positive .negative).curve z =
        (standardDiagram .kauffmanLambropoulou m m .positive .negative).curve z ∧
      standardCircle .tran m m .positive .negative z 2 =
        -standardCircle .kauffmanLambropoulou m m .positive .negative z 2 :=
  ⟨standardDiagram_Tran_curve_eq_KL m m .positive .negative z,
    standardCircle_intended_height_neg m z⟩

/-- The physical over-then-under determinant changes sign at every native crossing.
This relates actual tangents and actual heights, not occurrence-code symbols. -/
theorem intended_crossingDet_neg_actual (m : ℕ)
    (q : TwoBoxProjection.CrossingIndex m m) :
    standardOverUnderDet .tran m m .positive .negative q =
      -standardOverUnderDet .kauffmanLambropoulou m m .positive .negative q := by
  rw [standardOverUnderDet_eq,standardOverUnderDet_eq]
  have ht : TwoBoxProjection.crossingCoefficient
      (coefficientWord .tran m .positive)
      (negateWord (coefficientWord .tran m .negative)) q=1 := by
    cases q <;> rfl
  have hk : TwoBoxProjection.crossingCoefficient
      (coefficientWord .kauffmanLambropoulou m .positive)
      (negateWord (coefficientWord .kauffmanLambropoulou m .negative)) q= -1 := by
    cases q <;> rfl
  rw [ht,hk]
  ring

/-- Sphere embedding functions differ at an actual native crossing source.
This is still not an inequality between ambient-isotopy quotient classes. -/
theorem actual_intended_representative_functions_ne (m : ℕ) (hm : 0<m) :
    standardRepresentative .kauffmanLambropoulou m m .positive .negative ≠
      standardRepresentative .tran m m .positive .negative := by
  intro h
  apply actual_intended_circle_functions_ne m hm
  funext z
  apply OrientedSphereChart.embedding.isEmbedding.injective
  exact congrArg (fun (f : KnotType.Representative)=>f z) h

end ActualTranEqualBoxAmbient12



