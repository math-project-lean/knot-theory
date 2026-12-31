import KnotHolonomy.Family.TwoTermRationalNumerator

/-!
# Explicit signed two-term Conway conventions and a native numerator closure

The coefficient convention is explicit. Tran's glyph and the
Kauffman--Lambropoulou glyph have opposite height orders in fixed xy coordinates.
The second integer tangle is reflected before its quarter-turn, and its open
endpoints are closed by the independently constructed numerator caps. No actual
family knot, ambient equivalence or desired identification is an input.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace KnotHolonomy.Topology.SignedConwayTwoBox

open KnotHolonomy.Family KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.DiagramEquivalence
open IntegerTwistTangle NormalizedIntegerTangle

/-- Both conventions are named explicitly; neither is silently selected. -/
inductive Convention | tran | kauffmanLambropoulou
  deriving DecidableEq

/-- The sign of a continued-fraction integer, independent of oriented tangents. -/
inductive CoefficientSign | positive | negative
  deriving DecidableEq

/-- The signed even integer in the continued fraction. -/
def coefficient (n : ℕ) (σ : CoefficientSign) : ℤ :=
  match σ with
  | .positive => (2*n : ℕ)
  | .negative => -(2*n : ℕ)

/-- The coordinate half-turn realizing one signed Conway unit. -/
def conventionTurn : Convention → CoefficientSign → HalfTurn
  | .tran, .positive => .increasing
  | .tran, .negative => .decreasing
  | .kauffmanLambropoulou, .positive => .decreasing
  | .kauffmanLambropoulou, .negative => .increasing

/-- Independent coefficient words, before the second-box reciprocal operation. -/
def coefficientWord (c : Convention) (n : ℕ) (σ : CoefficientSign) : Word (2*n) :=
  constantWord (2*n) (conventionTurn c σ)

/-- The two signed integers; this function contains no diagram orientation data. -/
def conwayCoefficients (n k : ℕ) (σ τ : CoefficientSign) : ℤ × ℤ :=
  (coefficient n σ, coefficient k τ)

/-- The literal two-term fraction. Nonzero second coefficient is asserted separately. -/
def numeratorFraction (n k : ℕ) (σ τ : CoefficientSign) : ℚ :=
  (coefficient n σ : ℚ) + 1 / (coefficient k τ : ℚ)

@[simp] theorem coefficient_positive (n : ℕ) :
    coefficient n .positive = (2*n : ℕ) := rfl

@[simp] theorem coefficient_negative (n : ℕ) :
    coefficient n .negative = -(2*n : ℕ) := rfl

theorem coefficient_nonzero (n : ℕ) (hn : 0<n) (σ : CoefficientSign) :
    coefficient n σ ≠ 0 := by
  cases σ <;> simp [coefficient, Nat.ne_of_gt hn]

theorem signedCount_coefficientWord (c : Convention) (n : ℕ) (σ : CoefficientSign) :
    signedCount (coefficientWord c n σ) =
      if c = .tran then coefficient n σ else -coefficient n σ := by
  cases c <;> cases σ <;>
    simp [signedCount, coefficientWord, constantWord, conventionTurn,
      HalfTurn.count, coefficient]

@[simp] theorem KL_positive_word (n : ℕ) :
    coefficientWord .kauffmanLambropoulou n .positive = decreasingWord n := rfl

@[simp] theorem Tran_negative_word (n : ℕ) :
    coefficientWord .tran n .negative = decreasingWord n := rfl

@[simp] theorem negate_KL_negative_word (n : ℕ) :
    negateWord (coefficientWord .kauffmanLambropoulou n .negative) =
      decreasingWord n := by
  funext j
  rfl

@[simp] theorem negate_Tran_positive_word (n : ℕ) :
    negateWord (coefficientWord .tran n .positive) = decreasingWord n := by
  funext j
  rfl

theorem negate_KL_word_eq_Tran (n : ℕ) (σ : CoefficientSign) :
    negateWord (coefficientWord .kauffmanLambropoulou n σ) =
      coefficientWord .tran n σ := by
  cases σ <;> funext j <;> rfl

/-- The first integer box in its fixed horizontal frame. -/
def firstBox (c : Convention) (n : ℕ) (σ : CoefficientSign)
    (i : Fin 2) (s : ℝ) : SphereChart.R3 :=
  TwoBoxTangleClosure.leftBox (coefficientWord c n σ) i s

/-- The reflected reciprocal second box, distinct from a pure rotation. -/
def secondBox (c : Convention) (k : ℕ) (τ : CoefficientSign)
    (i : Fin 2) (s : ℝ) : SphereChart.R3 :=
  TwoBoxTangleClosure.rightReciprocalBox (coefficientWord c k τ) i s

theorem secondBox_actual_map (c : Convention) (k : ℕ) (τ : CoefficientSign)
    (i : Fin 2) (s : ℝ) :
    secondBox c k τ i s = TwoBoxTangleClosure.rightPlacement
      (planeMirror (normalizedMap (coefficientWord c k τ) i s)) := rfl

theorem secondBox_negated_word (c : Convention) (k : ℕ) (τ : CoefficientSign)
    (i : Fin 2) (s : ℝ) :
    secondBox c k τ i s =
      TwoBoxTangleClosure.rightBox (negateWord (coefficientWord c k τ)) i s :=
  TwoBoxTangleClosure.rightReciprocalBox_eq_negateWord _ i s

theorem KL_second_negative_is_decreasing (k : ℕ) (i : Fin 2) (s : ℝ) :
    secondBox .kauffmanLambropoulou k .negative i s =
      TwoBoxTangleClosure.rightBox (decreasingWord k) i s := by
  rw [secondBox_negated_word, negate_KL_negative_word]

theorem Tran_second_positive_is_decreasing (k : ℕ) (i : Fin 2) (s : ℝ) :
    secondBox .tran k .positive i s =
      TwoBoxTangleClosure.rightBox (decreasingWord k) i s := by
  rw [secondBox_negated_word, negate_Tran_positive_word]

/-- The independently generated open two-strand rational tangle. -/
def standardOpenArc (c : Convention) (n k : ℕ) (σ τ : CoefficientSign)
    (i : Fin 2) : ℝ → SphereChart.R3 :=
  TwoTermRationalNumerator.openArc (coefficientWord c n σ) (coefficientWord c k τ) i

/-- Four actual free endpoints, with fixed planar heights zero. -/
def standardFreeEndpoint (p : Fin 2 × Fin 2) : SphereChart.R3 :=
  ![8*(p.1.val:ℝ)-4, SmoothTwistBox.strandSign p.2, 0]

theorem standardOpenArc_endpoints (c : Convention) (n k : ℕ) (σ τ : CoefficientSign) :
    (standardOpenArc c n k σ τ 0 0, standardOpenArc c n k σ τ 0 7,
      standardOpenArc c n k σ τ 1 0, standardOpenArc c n k σ τ 1 1) =
    (standardFreeEndpoint (0,0), standardFreeEndpoint (0,1),
      standardFreeEndpoint (1,1), standardFreeEndpoint (1,0)) :=
  TwoTermRationalNumerator.openArc_endpoints _ _

/-- Native numerator closure from independent integer/reciprocal words and caps. -/
def standardCircle (c : Convention) (n k : ℕ) (σ τ : CoefficientSign) :
    Circle → SphereChart.R3 :=
  TwoTermRationalNumerator.numeratorCircle
    (coefficientWord c n σ) (coefficientWord c k τ)

theorem standardCircle_open_caps_range
    (c : Convention) (n k : ℕ) (σ τ : CoefficientSign) :
    Set.range (standardCircle c n k σ τ) =
      (standardOpenArc c n k σ τ 0 '' Icc (0:ℝ) 7) ∪
      (standardOpenArc c n k σ τ 1 '' Icc (0:ℝ) 1) ∪
      (TwoBoxNumeratorCaps.bottomCap '' Icc (0:ℝ) 10) ∪
      (TwoBoxNumeratorCaps.topCap '' Icc (0:ℝ) 10) :=
  TwoTermRationalNumerator.numeratorCircle_open_caps_range _ _

theorem standardCircle_isSmoothEmbedding
    (c : Convention) (n k : ℕ) (σ τ : CoefficientSign) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, SphereChart.R3) ∞
      (standardCircle c n k σ τ) :=
  TwoTermRationalNumerator.numeratorCircle_isSmoothEmbedding _ _

def standardSpaceEmbedding (c : Convention) (n k : ℕ) (σ τ : CoefficientSign) :
    TauCeti.SmoothCircleEmbedding 𝓘(ℝ, SphereChart.R3) SphereChart.R3 :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (standardCircle c n k σ τ)
    (standardCircle_isSmoothEmbedding c n k σ τ)

def standardRepresentative (c : Convention) (n k : ℕ) (σ τ : CoefficientSign) :
    KnotType.Representative :=
  OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding
    (standardSpaceEmbedding c n k σ τ)

def signedConwayKnot (c : Convention) (n k : ℕ) (σ τ : CoefficientSign) :
    KnotType.Knot := KnotType.mk (standardRepresentative c n k σ τ)

def standardDiagram (c : Convention) (n k : ℕ) (σ τ : CoefficientSign) : Diagram :=
  TwoTermRationalNumerator.numeratorDiagram
    (coefficientWord c n σ) (coefficientWord c k τ)

theorem standardRepresentative_eq_numeratorRepresentative
    (c : Convention) (n k : ℕ) (σ τ : CoefficientSign) :
    standardRepresentative c n k σ τ =
      TwoTermRationalNumerator.numeratorRepresentative
        (coefficientWord c n σ) (coefficientWord c k τ) := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  rfl

theorem standardDiagram_positive_realize
    (c : Convention) (n k : ℕ) (σ τ : CoefficientSign) :
    KnotHolonomy.Geometry.PositiveDiagramRealization.realize
      (standardDiagram c n k σ τ) = signedConwayKnot c n k σ τ := by
  rw [signedConwayKnot, standardRepresentative_eq_numeratorRepresentative]
  exact TwoTermRationalNumerator.numerator_positive_realize _ _

theorem standardDiagram_double_iff
    (c : Convention) (n k : ℕ) (σ τ : CoefficientSign) (x y : Circle) :
    (x ≠ y ∧ (standardDiagram c n k σ τ).curve x =
      (standardDiagram c n k σ τ).curve y) ↔
      ∃ q : TwoBoxProjection.CrossingIndex n k,
        (x = TwoBoxProjection.crossingSource q 0 ∧
          y = TwoBoxProjection.crossingSource q 1) ∨
        (x = TwoBoxProjection.crossingSource q 1 ∧
          y = TwoBoxProjection.crossingSource q 0) :=
  TwoBoxProjection.projectedPlane_double_iff _ _ x y

theorem standard_orderedDouble_card
    (c : Convention) (n k : ℕ) (σ τ : CoefficientSign) :
    Nat.card (OrderedDouble (standardDiagram c n k σ τ).curve) = 4*(n+k) :=
  TwoBoxProjection.orderedDouble_card _ _


/-- Actual plane projection agrees with the independently generated space curve. -/
theorem standardDiagram_curve (c : Convention) (n k : ℕ) (σ τ : CoefficientSign)
    (z : Circle) :
    (standardDiagram c n k σ τ).curve z =
      TwoBoxProjection.project (standardCircle c n k σ τ z) := by
  rw [standardCircle, TwoTermRationalNumerator.numeratorCircle_eq]
  rfl

/-- All eight prescribed pieces, with explicit source directions on both boxes. -/
def standardPrescribedArc (c : Convention) (n k : ℕ) (σ τ : CoefficientSign)
    (i : Fin 8) : ℝ → SphereChart.R3 :=
  TwoTermRationalNumerator.prescribedArc
    (coefficientWord c n σ) (coefficientWord c k τ) i

/-- The complete closed schedule; equality includes every endpoint and closing seam. -/
theorem standardCircle_closed_schedule (c : Convention) (n k : ℕ)
    (σ τ : CoefficientSign) (i : Fin 8) {s : ℝ}
    (hs : s ∈ Icc 0 (TwoBoxClosedCurve.arcLength i)) :
    standardCircle c n k σ τ
      (Circle.exp (2*Real.pi/28*(TwoBoxClosedCurve.arcOffset i+s))) =
      standardPrescribedArc c n k σ τ i s :=
  TwoTermRationalNumerator.numeratorCircle_scaled_exp_arc _ _ i hs

/-- The four physical box traversals: first+, second reversed, first reversed, second+. -/
def standardDirectedBox (c : Convention) (n k : ℕ) (σ τ : CoefficientSign)
    (i : Fin 4) (s : ℝ) : SphereChart.R3 :=
  ![firstBox c n σ 0 s, secondBox c k τ 0 (1-s),
    firstBox c n σ 1 (1-s), secondBox c k τ 1 s] i

theorem standardDirectedBox_eq (c : Convention) (n k : ℕ) (σ τ : CoefficientSign)
    (i : Fin 4) (s : ℝ) :
    standardDirectedBox c n k σ τ i s =
      TwoTermRationalNumerator.directedBox
        (coefficientWord c n σ) (coefficientWord c k τ) i s := rfl

/-- Exact endpoint coordinates, before and after the reflected reciprocal. -/
theorem firstBox_endpoints (c : Convention) (n : ℕ) (σ : CoefficientSign)
    (i : Fin 2) :
    (firstBox c n σ i 0, firstBox c n σ i 1) =
      (TwoBoxTangleClosure.leftEndpoint (0,i),
        TwoBoxTangleClosure.leftEndpoint (1,i)) := by
  simp only [firstBox, TwoBoxClosedCurve.leftBox_start, TwoBoxClosedCurve.leftBox_end]
  norm_num [TwoBoxTangleClosure.leftEndpoint_coordinates]

theorem secondBox_endpoints (c : Convention) (k : ℕ) (τ : CoefficientSign)
    (i : Fin 2) :
    (secondBox c k τ i 0, secondBox c k τ i 1) =
      (TwoBoxTangleClosure.rightEndpoint (0,i),
        TwoBoxTangleClosure.rightEndpoint (1,i)) := by
  simp only [secondBox_negated_word, TwoBoxClosedCurve.rightBox_start,
    TwoBoxClosedCurve.rightBox_end]
  norm_num [TwoBoxTangleClosure.rightEndpoint_coordinates]

/-- Literal endpoint permutation of the reciprocal, not an ambient-isotopy hypothesis. -/
theorem reciprocal_free_endpoint (p : EndpointIndex) :
    reciprocal (endpoint p) = endpoint (quarterTurnEndpoint p) :=
  reciprocal_endpoint p

/-- The reciprocal's mirror and pure rotation have different ambient determinants. -/
theorem reflection_rotation_determinants :
    (coordinateMatrix planeMirror).det = -1 ∧
      (coordinateMatrix quarterTurn).det = 1 :=
  ⟨planeMirror_det, quarterTurn_det⟩

/-- Numerator caps connect the horizontal free endpoints, with actual source directions. -/
theorem standard_cap_endpoints :
    (TwoBoxNumeratorCaps.bottomCap 0, TwoBoxNumeratorCaps.bottomCap 10) =
      (standardFreeEndpoint (0,1), standardFreeEndpoint (1,1)) ∧
    (TwoBoxNumeratorCaps.topCap 0, TwoBoxNumeratorCaps.topCap 10) =
      (standardFreeEndpoint (1,0), standardFreeEndpoint (0,0)) := by
  constructor
  · rw [TwoBoxNumeratorCaps.bottomCap_endpoints,
      TwoBoxTangleClosure.connectionEndpointPair_coordinates]
    norm_num [standardFreeEndpoint, SmoothTwistBox.strandSign]
  · rw [TwoBoxNumeratorCaps.topCap_endpoints,
      TwoBoxTangleClosure.connectionEndpointPair_coordinates]
    norm_num [standardFreeEndpoint, SmoothTwistBox.strandSign]

/-- Every crossing source is distinct, including the partner on the other strand. -/
theorem standard_crossingSource_injective (c : Convention) (n k : ℕ)
    (σ τ : CoefficientSign) :
    Injective (fun p : TwoBoxProjection.CrossingIndex n k × Fin 2 =>
      TwoBoxProjection.crossingSource p.1 p.2) :=
  TwoBoxProjection.crossingSource_injective
    (coefficientWord c n σ) (negateWord (coefficientWord c k τ))

theorem standard_crossingPlane_ncard (n k : ℕ) :
    (Set.range (TwoBoxProjection.crossingPlane :
      TwoBoxProjection.CrossingIndex n k → Plane)).ncard = 2*n+2*k :=
  TwoBoxProjection.crossingPlane_range_ncard n k

theorem standard_crossingSource_ncard (c : Convention) (n k : ℕ)
    (σ τ : CoefficientSign) :
    (Set.range (fun p : TwoBoxProjection.CrossingIndex n k × Fin 2 =>
      TwoBoxProjection.crossingSource p.1 p.2)).ncard = 4*(n+k) :=
  TwoBoxProjection.crossingSource_range_ncard
    (coefficientWord c n σ) (negateWord (coefficientWord c k τ))

/-- Native ordered double at a true generated crossing, not a Gauss-code node. -/
def standardCrossingDouble (c : Convention) (n k : ℕ) (σ τ : CoefficientSign)
    (q : TwoBoxProjection.CrossingIndex n k) :
    OrderedDouble (standardDiagram c n k σ τ).curve :=
  TwoBoxProjection.crossingDouble
    (coefficientWord c n σ) (negateWord (coefficientWord c k τ)) q

/-- Complete native ordered-double classification. -/
theorem standard_orderedDouble_classify (c : Convention) (n k : ℕ)
    (σ τ : CoefficientSign) (d : OrderedDouble (standardDiagram c n k σ τ).curve) :
    ∃ q : TwoBoxProjection.CrossingIndex n k,
      d = standardCrossingDouble c n k σ τ q ∨
        d = swapDouble (standardCrossingDouble c n k σ τ q) :=
  TwoBoxProjection.orderedDouble_classify _ _ d

/-- Actual height-based choice of the over strand in the native standard diagram. -/
theorem standard_over_crossingDouble (c : Convention) (n k : ℕ)
    (σ τ : CoefficientSign) (q : TwoBoxProjection.CrossingIndex n k) :
    (standardDiagram c n k σ τ).over (standardCrossingDouble c n k σ τ q) =
      decide (0 < TwoBoxProjection.crossingHeight
        (coefficientWord c n σ) (negateWord (coefficientWord c k τ)) q) :=
  TwoBoxProjection.over_crossingDouble _ _ q

/-- Oriented over-then-under determinant of the actual source tangents. -/
def standardOverUnderDet (c : Convention) (n k : ℕ)
    (σ τ : CoefficientSign) (q : TwoBoxProjection.CrossingIndex n k) : ℝ :=
  if (standardDiagram c n k σ τ).over (standardCrossingDouble c n k σ τ q) then
    TwoBoxProjection.det2
      (angularTangent (standardDiagram c n k σ τ).curve
        (TwoBoxProjection.crossingSource q 0))
      (angularTangent (standardDiagram c n k σ τ).curve
        (TwoBoxProjection.crossingSource q 1))
  else
    TwoBoxProjection.det2
      (angularTangent (standardDiagram c n k σ τ).curve
        (TwoBoxProjection.crossingSource q 1))
      (angularTangent (standardDiagram c n k σ τ).curve
        (TwoBoxProjection.crossingSource q 0))

theorem standardOverUnderDet_eq (c : Convention) (n k : ℕ)
    (σ τ : CoefficientSign) (q : TwoBoxProjection.CrossingIndex n k) :
    standardOverUnderDet c n k σ τ q =
      -8*Real.pi*TwoBoxProjection.crossingCoefficient
        (coefficientWord c n σ) (negateWord (coefficientWord c k τ)) q *
        TwoBoxProjection.crossingNormalization q * TwoBoxProjection.clockScale^2 :=
  TwoBoxProjection.overUnderDet_eq _ _ q

/-- The KL positive/negative diagram has positive actual oriented determinants. -/
theorem KL_positive_negative_overUnderDet_pos (n k : ℕ)
    (q : TwoBoxProjection.CrossingIndex n k) :
    0 < standardOverUnderDet .kauffmanLambropoulou n k .positive .negative q := by
  change 0 < TwoBoxProjection.overUnderDet
    (coefficientWord .kauffmanLambropoulou n .positive)
    (negateWord (coefficientWord .kauffmanLambropoulou k .negative)) q
  rw [KL_positive_word, negate_KL_negative_word]
  exact TwoBoxProjection.decreasing_overUnderDet_pos n k q

/-- The intended Tran positive/negative diagram has negative actual determinants. -/
theorem Tran_positive_negative_overUnderDet_neg (n k : ℕ)
    (q : TwoBoxProjection.CrossingIndex n k) :
    standardOverUnderDet .tran n k .positive .negative q < 0 := by
  rw [standardOverUnderDet_eq]
  have hc : TwoBoxProjection.crossingCoefficient
      (coefficientWord .tran n .positive)
      (negateWord (coefficientWord .tran k .negative)) q = 1 := by
    cases q <;> rfl
  rw [hc]
  have hn := TwoBoxProjection.crossingNormalization_pos q
  have hs := sq_pos_of_pos TwoBoxProjection.clockScale_pos
  have hneg : (-8:ℝ)*Real.pi < 0 := by nlinarith [Real.pi_pos]
  simpa only [mul_one] using
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hn) hs

/-- Same numerical fraction, with its chosen Conway convention still explicit elsewhere. -/
theorem positive_negative_fraction_diagonal (m : ℕ) (hm : 0<m) :
    numeratorFraction m m .positive .negative =
      (4*(m:ℚ)^2-1)/(2*(m:ℚ)) := by
  have hm0 : (m:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  simp only [numeratorFraction, coefficient]
  push_cast
  field_simp
  ring

/-- Every native circle source in the Tran convention is the actual height mirror
of its KL counterpart with the same signed coefficients. -/
theorem standardCircle_Tran_mirror_KL (n k : ℕ) (σ τ : CoefficientSign) (z : Circle) :
    standardCircle .tran n k σ τ z =
      planeMirror (standardCircle .kauffmanLambropoulou n k σ τ z) := by
  simpa only [standardCircle, negate_KL_word_eq_Tran] using
    TwoTermRationalNumerator.numeratorCircle_negateWords
      (coefficientWord .kauffmanLambropoulou n σ)
      (coefficientWord .kauffmanLambropoulou k τ) z

@[simp] theorem standardRepresentative_apply
    (c : Convention) (n k : ℕ) (σ τ : CoefficientSign) (z : Circle) :
    standardRepresentative c n k σ τ z =
      KnotHolonomy.Geometry.OrientedSphereChart.embedding
        (standardCircle c n k σ τ z) := rfl

/-- Literal positive-chart mirror map on representatives; no ambient isotopy of
this orientation-reversing map is asserted. -/
theorem standardRepresentative_Tran_mirror_KL
    (n k : ℕ) (σ τ : CoefficientSign) (z : Circle) :
    standardRepresentative .tran n k σ τ z =
      TwoTermRationalNumerator.spherePlaneMirror
        (standardRepresentative .kauffmanLambropoulou n k σ τ z) := by
  rw [standardRepresentative_apply, standardRepresentative_apply,
    standardCircle_Tran_mirror_KL]
  exact (TwoTermRationalNumerator.spherePlaneMirror_positiveChart _).symm

/-- Literal plane equality leaves the actual height order and crossing signs distinct. -/
theorem standardDiagram_Tran_curve_eq_KL
    (n k : ℕ) (σ τ : CoefficientSign) (z : Circle) :
    (standardDiagram .tran n k σ τ).curve z =
      (standardDiagram .kauffmanLambropoulou n k σ τ).curve z := by
  rw [standardDiagram_curve, standardDiagram_curve, standardCircle_Tran_mirror_KL]
  rfl


/-- The first true half-cell, available whenever the even integer is nonzero. -/
def firstCell (n : ℕ) (hn : 0<n) : Fin (2*n) := ⟨0, by omega⟩

/-- Actual first-cell height; the physical crossing type is fixed by this sign. -/
theorem firstBox_firstCell_height (c : Convention) (n : ℕ) (hn : 0<n)
    (σ : CoefficientSign) (i : Fin 2) :
    firstBox c n σ i (TwoBoxProjection.cellSource (2*n) (firstCell n hn)) 2 =
      SmoothTwistBox.strandSign i * HalfTurn.coefficient (conventionTurn c σ) := by
  simp [firstBox, TwoBoxTangleClosure.leftBox, TwoBoxTangleClosure.leftPlacement,
    TwoBoxProjection.normalizedMap_cell, TwoBoxProjection.cellHeight,
    TwoBoxProjection.prefixFactor, TwoBoxProjection.prefixCount,
    firstCell, coefficientWord, constantWord]

/-- Actual derivatives at the first crossing in the increasing local box clock. -/
theorem firstBox_firstCell_hasDerivAt (c : Convention) (n : ℕ) (hn : 0<n)
    (σ : CoefficientSign) (i : Fin 2) :
    HasDerivAt (firstBox c n σ i)
      ![2,-SmoothTwistBox.strandSign i *
        (2*Real.pi*((2*n:ℕ)+2)),0]
      (TwoBoxProjection.cellSource (2*n) (firstCell n hn)) := by
  change HasDerivAt (TwoBoxTangleClosure.leftBox (coefficientWord c n σ) i)
    ![2,-SmoothTwistBox.strandSign i * (2*Real.pi*((2*n:ℕ)+2)),0]
    (TwoBoxProjection.cellSource (2*n) (firstCell n hn))
  simpa [TwoBoxProjection.cellPlaneSpeed,
    TwoBoxProjection.prefixFactor, TwoBoxProjection.prefixCount, firstCell] using
      TwoBoxProjection.leftBox_hasDerivAt_cell
        (coefficientWord c n σ) (firstCell n hn) i

/-- Tran's positive coefficient has the downward-right over branch in the fixed xy frame. -/
theorem Tran_positive_first_over_glyph (n : ℕ) (hn : 0<n) :
    firstBox .tran n .positive 0
        (TwoBoxProjection.cellSource (2*n) (firstCell n hn)) 2 = 1 ∧
      0 < (deriv (firstBox .tran n .positive 0)
        (TwoBoxProjection.cellSource (2*n) (firstCell n hn))) 0 ∧
      (deriv (firstBox .tran n .positive 0)
        (TwoBoxProjection.cellSource (2*n) (firstCell n hn))) 1 < 0 := by
  rw [firstBox_firstCell_height, (firstBox_firstCell_hasDerivAt
    .tran n hn .positive 0).deriv]
  norm_num [conventionTurn, HalfTurn.coefficient, SmoothTwistBox.strandSign]
  positivity

/-- KL's positive coefficient has the upward-right over branch in the fixed xy frame. -/
theorem KL_positive_first_over_glyph (n : ℕ) (hn : 0<n) :
    firstBox .kauffmanLambropoulou n .positive 1
        (TwoBoxProjection.cellSource (2*n) (firstCell n hn)) 2 = 1 ∧
      0 < (deriv (firstBox .kauffmanLambropoulou n .positive 1)
        (TwoBoxProjection.cellSource (2*n) (firstCell n hn))) 0 ∧
      0 < (deriv (firstBox .kauffmanLambropoulou n .positive 1)
        (TwoBoxProjection.cellSource (2*n) (firstCell n hn))) 1 := by
  rw [firstBox_firstCell_height, (firstBox_firstCell_hasDerivAt
    .kauffmanLambropoulou n hn .positive 1).deriv]
  norm_num [conventionTurn, HalfTurn.coefficient, SmoothTwistBox.strandSign]
  positivity

end KnotHolonomy.Topology.SignedConwayTwoBox
