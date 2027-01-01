import KnotHolonomy.ContractRevision20261114.ExteriorCoefficients061
import KnotHolonomy.ContractRevision20261020.NativeHodgeArbitraryBasis

/-!
SOURCE-FIRST STAGE002 ONLY. No Lean invocation has validated this candidate.
The frozen stage001 source is not modified. This variant removes a nested-CLM
topology requirement at arbitrary V: the genuine metric is an algebraic
bilinear form with explicit joint continuity in V's SAME existing topology.

The OLD intrinsic hodgeAt/positive-frame result is confined to the ORIGINAL
Completion.Geometry and is therefore NOT retyped or reproved at NEW X here.
Its exact source/fulltype/qualification is recorded separately. This unit
consumes the genuinely V-independent actual alternating-map algebra.

The Pointwise model below has arbitrary genuine topological vector
space V and a continuous four-coordinate frame. Its operation is explicitly
constructed from the actual metric matrix, orientation and genuine covector
wedges. It is named metricFormulaHodge, not an already-identified intrinsic
star of NEW theta_ad. Its actual wedge / induced exterior metric / normalized oriented volume
characterization is proved below. General frame independence and equality
with an eventual NEW native star are NOT assumed and NOT claimed here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261114.NormalizedTarget058
open KnotHolonomy.ContractRevision20261114.ExteriorCoefficients061
open KnotHolonomy.Dots.Development.ImmersedCobordism

namespace KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067

universe u v w

section FaithfulCoefficients
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Ordinary basis extensionality, via the existing multilinear ext theorem.
No Hodge, orientation, metric, norm or desired SD conclusion is a premise. -/
theorem twoForm_eq_of_ordered_frame_values
    (e : Module.Basis (Fin 4) ℝ V) (A B : V [⋀^Fin 2]→L[ℝ] W)
    (h : ∀ i j : Fin 4, A ![e i,e j] = B ![e i,e j]) : A = B := by
  have hm : A.toMultilinearMap = B.toMultilinearMap := by
    apply Module.Basis.ext_multilinear (fun _ : Fin 2 => e)
    intro index
    have hargs : (fun i : Fin 2 => e (index i)) = ![e (index 0),e (index 1)] := by
      funext i
      fin_cases i <;> rfl
    change A (fun i => e (index i)) = B (fun i => e (index i))
    rw [hargs]
    exact h _ _
  apply ContinuousAlternatingMap.ext
  intro z
  exact congrArg (fun L : MultilinearMap ℝ (fun _ : Fin 2 => V) W => L z) hm

/-- The actual six evaluated coefficients determine a genuine alternating map.
The input is not a free six-array: A and B are genuine continuous forms. -/
theorem twoForm_eq_of_six_frame_values
    (e : Module.Basis (Fin 4) ℝ V) (A B : V [⋀^Fin 2]→L[ℝ] W)
    (h : ∀ k : Fin 6, actualTwoFormFrameCoefficient A e k =
      actualTwoFormFrameCoefficient B e k) : A = B := by
  have h0 : A ![e 0,e 1] = B ![e 0,e 1] := h 0
  have h1 : A ![e 0,e 2] = B ![e 0,e 2] := h 1
  have h2 : A ![e 0,e 3] = B ![e 0,e 3] := h 2
  have h3 : A ![e 2,e 3] = B ![e 2,e 3] := h 3
  have h4 : A ![e 3,e 1] = B ![e 3,e 1] := h 4
  have h5 : A ![e 1,e 2] = B ![e 1,e 2] := h 5
  have hrev (i j : Fin 4) (hij : A ![e i,e j] = B ![e i,e j]) :
      A ![e j,e i] = B ![e j,e i] := by
    rw [actualTwoForm_swap A (e i) (e j), actualTwoForm_swap B (e i) (e j), hij]
  apply twoForm_eq_of_ordered_frame_values e A B
  intro i j
  fin_cases i <;> fin_cases j
  · simp only [actualTwoForm_same]
  · exact h0
  · exact h1
  · exact h2
  · exact hrev 0 1 h0
  · simp only [actualTwoForm_same]
  · exact h5
  · exact hrev 3 1 h4
  · exact hrev 0 2 h1
  · exact hrev 1 2 h5
  · simp only [actualTwoForm_same]
  · exact h3
  · exact hrev 0 3 h2
  · exact h4
  · exact hrev 2 3 h3
  · simp only [actualTwoForm_same]
end FaithfulCoefficients

section Pointwise
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A genuine continuous frame of the SAME V, with its original topology.
No replacement norm is installed on V. -/
abbrev FourCoordinates (V : Type u) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] := V ≃L[ℝ] EuclideanSpace ℝ (Fin 4)

def coordinateFrame (b : FourCoordinates V) (i : Fin 4) : V :=
  b.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)

def coordinateBasis (b : FourCoordinates V) : Module.Basis (Fin 4) ℝ V :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map b.symm.toLinearEquiv

@[simp] theorem coordinateBasis_apply (b : FourCoordinates V) (i : Fin 4) :
    coordinateBasis b i = coordinateFrame b i := by
  rw [coordinateBasis, Module.Basis.map_apply]
  rfl

def coordinateCovector (b : FourCoordinates V) (i : Fin 4) : V →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i)).comp b.toContinuousLinearMap

theorem coordinateCovector_frame (b : FourCoordinates V) (i j : Fin 4) :
    coordinateCovector b i (coordinateFrame b j) = if i = j then 1 else 0 := by
  change inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i)
    (b (b.symm (EuclideanSpace.basisFun (Fin 4) ℝ j))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j

/-- Real metric and orientation on the actual V. The metric is positive,
symmetric and continuous, not an unrelated array called intrinsic. -/
structure MetricOrientation (V : Type u) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] where
  metric : LinearMap.BilinForm ℝ V
  metric_continuous : Continuous (fun p : V × V => metric p.1 p.2)
  symmetric : ∀ v z, metric v z = metric z v
  positive : ∀ v, v ≠ 0 → 0 < metric v v
  orientation : V [⋀^Fin 4]→L[ℝ] ℝ
  orientation_ne_zero : orientation ≠ 0

def pointwiseGram (m : MetricOrientation V) (b : FourCoordinates V) :
    Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  m.metric (coordinateFrame b i) (coordinateFrame b j)

def pointwiseVolume (m : MetricOrientation V) (b : FourCoordinates V) : ℝ :=
  (if 0 < m.orientation (coordinateFrame b) then 1 else -1) *
    Real.sqrt (pointwiseGram m b).det

def pointwiseTwoFormBasis (b : FourCoordinates V) (k : Fin 6) :
    V [⋀^Fin 2]→L[ℝ] ℝ :=
  realCovectorWedge (coordinateCovector b (ASDGeometry.pairFirst k))
    (coordinateCovector b (ASDGeometry.pairSecond k))

def pointwiseRaisedCoefficient (m : MetricOrientation V) (b : FourCoordinates V)
    (A : V [⋀^Fin 2]→L[ℝ] W) (i j : Fin 4) : W :=
  ∑ k : Fin 4, ∑ l : Fin 4,
    ((pointwiseGram m b)⁻¹ i k * (pointwiseGram m b)⁻¹ j l) •
      A ![coordinateFrame b k,coordinateFrame b l]

/-- Literal inverse-Gram/signed-volume wedge formula on any actual V.
This is a NEW pointwise model, NOT an assumed operator and NOT yet identified
with a NEW global theta_ad Hodge. That identification is an explicit later port. -/
def metricFormulaHodge (m : MetricOrientation V) (b : FourCoordinates V)
    (A : V [⋀^Fin 2]→L[ℝ] W) : V [⋀^Fin 2]→L[ℝ] W :=
  ∑ k : Fin 6, (pointwiseTwoFormBasis b k).smulRight
    (pointwiseVolume m b • pointwiseRaisedCoefficient m b A
      (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
      (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)))

/-- Actual dual-wedge evaluation, not a replacement star permutation. -/
theorem pointwiseTwoFormBasis_frame (b : FourCoordinates V) (l k : Fin 6) :
    pointwiseTwoFormBasis b l
      ![coordinateFrame b (ASDGeometry.pairFirst k),
        coordinateFrame b (ASDGeometry.pairSecond k)] = if l = k then 1 else 0 := by
  rw [pointwiseTwoFormBasis, realCovectorWedge_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, coordinateCovector_frame]
  fin_cases l <;> fin_cases k <;>
    norm_num [ASDGeometry.pairFirst, ASDGeometry.pairSecond]

/-- The reused old generic two-form row-sum identity now has an arbitrary
actual V. No ORIGINAL G/Raw/cap coercion is involved. -/
theorem pointwiseRaisedCoefficient_pair
    (m : MetricOrientation V) (b : FourCoordinates V)
    (A : V [⋀^Fin 2]→L[ℝ] W)
    (hON : ∀ i j, m.metric (coordinateFrame b i) (coordinateFrame b j) =
      if i = j then 1 else 0) (k : Fin 6) :
    pointwiseRaisedCoefficient m b A (ASDGeometry.pairFirst k)
      (ASDGeometry.pairSecond k) =
        actualTwoFormFrameCoefficient A (coordinateFrame b) k := by
  have hG : pointwiseGram m b = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    change m.metric (coordinateFrame b i) (coordinateFrame b j) = if i = j then 1 else 0
    exact hON i j
  unfold pointwiseRaisedCoefficient
  rw [hG, inv_one, actualTwoForm_matrix_row_sum]
  simpa only [Matrix.transpose_one] using
    congrFun (nativeTwoFormCoefficientPullback_one
      (actualTwoFormFrameCoefficient A (coordinateFrame b))) k

/-- Direct computation of the ACTUAL inverse-Gram wedge-sum model in
its own genuine coordinate frame. No ON, positive-frame, or SD premise. -/
theorem metricFormulaHodge_computational_pair
    (m : MetricOrientation V) (b : FourCoordinates V)
    (A : V [⋀^Fin 2]→L[ℝ] W) (k : Fin 6) :
    actualTwoFormFrameCoefficient (metricFormulaHodge m b A) (coordinateFrame b) k =
      pointwiseVolume m b • pointwiseRaisedCoefficient m b A
        (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) := by
  simp [actualTwoFormFrameCoefficient, metricFormulaHodge,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
    pointwiseTwoFormBasis_frame]

/-- Positive ON-frame computation of the explicit metric formula.
All metric/actual orientation conditions remain visible. -/
theorem metricFormulaHodge_positive_frame
    (m : MetricOrientation V) (b : FourCoordinates V)
    (hON : ∀ i j, m.metric (coordinateFrame b i) (coordinateFrame b j) =
      if i = j then 1 else 0)
    (hpos : 0 < m.orientation (coordinateFrame b))
    (A : V [⋀^Fin 2]→L[ℝ] W) (k : Fin 6) :
    actualTwoFormFrameCoefficient (metricFormulaHodge m b A) (coordinateFrame b) k =
      actualTwoFormFrameCoefficient A (coordinateFrame b) (ASDGeometry.complementaryPair k) := by
  have hG : pointwiseGram m b = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    change m.metric (coordinateFrame b i) (coordinateFrame b j) = if i = j then 1 else 0
    exact hON i j
  have hv : pointwiseVolume m b = 1 := by
    simp [pointwiseVolume, hpos, hG]
  rw [metricFormulaHodge_computational_pair m b A k, hv, one_smul]
  exact pointwiseRaisedCoefficient_pair m b A hON (ASDGeometry.complementaryPair k)

/-- Constructible arbitrary-V leaf. This proves the explicit actual metric
FORMULA's SD characterization. It is NOT a claimed finished intrinsic NEWcap
consumer until the independent native star/model adapter has been proved. -/
theorem metricFormulaHodge_selfDual_iff_three_pairs
    (m : MetricOrientation V) (b : FourCoordinates V)
    (hON : ∀ i j, m.metric (coordinateFrame b i) (coordinateFrame b j) =
      if i = j then 1 else 0)
    (hpos : 0 < m.orientation (coordinateFrame b))
    (A : V [⋀^Fin 2]→L[ℝ] W) :
    metricFormulaHodge m b A = A ↔
      A ![coordinateFrame b 0,coordinateFrame b 1] =
        A ![coordinateFrame b 2,coordinateFrame b 3] ∧
      A ![coordinateFrame b 0,coordinateFrame b 2] =
        A ![coordinateFrame b 3,coordinateFrame b 1] ∧
      A ![coordinateFrame b 0,coordinateFrame b 3] =
        A ![coordinateFrame b 1,coordinateFrame b 2] := by
  constructor
  · intro hSD
    have h0 := metricFormulaHodge_positive_frame m b hON hpos A 0
    have h1 := metricFormulaHodge_positive_frame m b hON hpos A 1
    have h2 := metricFormulaHodge_positive_frame m b hON hpos A 2
    rw [hSD] at h0 h1 h2
    exact ⟨h0,h1,h2⟩
  · rintro ⟨h0,h1,h2⟩
    apply twoForm_eq_of_six_frame_values (coordinateBasis b)
    intro k
    rw [show (coordinateBasis b : Fin 4 → V) = coordinateFrame b from
    funext (coordinateBasis_apply b)]
    rw [metricFormulaHodge_positive_frame m b hON hpos A k]
    fin_cases k
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact h0
    · exact h1
    · exact h2

/-- Induced exterior metric: both indices of B are raised by the inverse
of the ACTUAL Gram matrix. The six alternating pairs are counted ONCE. -/
def pointwiseExteriorInner (m : MetricOrientation V) (b : FourCoordinates V)
    (A B : V [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  ∑ k : Fin 6, actualTwoFormFrameCoefficient A (coordinateFrame b) k *
    pointwiseRaisedCoefficient m b B (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)

/-- The ACTUAL orientation form, scaled to the metric density in b. This
is a genuine continuous top form, not a formal free volume coordinate. -/
def pointwiseMetricVolume (m : MetricOrientation V) (b : FourCoordinates V) :
    V [⋀^Fin 4]→L[ℝ] ℝ :=
  (pointwiseVolume m b / m.orientation (coordinateFrame b)) • m.orientation

theorem pointwiseExteriorInner_orthonormal
    (m : MetricOrientation V) (b : FourCoordinates V)
    (hON : ∀ i j, m.metric (coordinateFrame b i) (coordinateFrame b j) =
      if i = j then 1 else 0)
    (A B : V [⋀^Fin 2]→L[ℝ] ℝ) :
    pointwiseExteriorInner m b A B =
      ∑ k : Fin 6, actualTwoFormFrameCoefficient A (coordinateFrame b) k *
        actualTwoFormFrameCoefficient B (coordinateFrame b) k := by
  unfold pointwiseExteriorInner
  simp_rw [pointwiseRaisedCoefficient_pair m b B hON]

/-- Nonzero actual orientation evaluated on a genuine continuous frame.
This consumes the OLD arbitrary-V top-form/basis theorem, not an ORIGINAL-G
orientation theorem and not a new nonvanishing assumption. -/
theorem pointwiseOrientation_frame_ne_zero
    (m : MetricOrientation V) (b : FourCoordinates V) :
    m.orientation (coordinateFrame b) ≠ 0 := by
  have hb : (coordinateBasis b : Fin 4 → V) = coordinateFrame b :=
    funext (coordinateBasis_apply b)
  have h := nativeTopForm_basis_ne_zero (coordinateBasis b)
    m.orientation m.orientation_ne_zero
  rw [hb] at h
  exact h

/-- Exact metric-volume coefficient in ANY actual continuous frame,
including a negatively oriented one. No arbitrary normalization premise. -/
theorem pointwiseMetricVolume_frame
    (m : MetricOrientation V) (b : FourCoordinates V) :
    pointwiseMetricVolume m b (coordinateFrame b) = pointwiseVolume m b := by
  change (pointwiseVolume m b / m.orientation (coordinateFrame b)) *
    m.orientation (coordinateFrame b) = pointwiseVolume m b
  exact div_mul_cancel₀ _ (pointwiseOrientation_frame_ne_zero m b)

theorem pointwiseMetricVolume_positive_orthonormal
    (m : MetricOrientation V) (b : FourCoordinates V)
    (hON : ∀ i j, m.metric (coordinateFrame b i) (coordinateFrame b j) =
      if i = j then 1 else 0)
    (hpos : 0 < m.orientation (coordinateFrame b)) :
    pointwiseMetricVolume m b (coordinateFrame b) = 1 := by
  have hG : pointwiseGram m b = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    change m.metric (coordinateFrame b i) (coordinateFrame b j) = if i = j then 1 else 0
    exact hON i j
  rw [pointwiseMetricVolume_frame]
  simp [pointwiseVolume, hpos, hG]

/-- Existing genuine six-shuffle wedge in the ORIGINAL 01,02,03,23,31,12
order. The31 reversal is derived from alternation, never changed to13. -/
theorem realTwoFormWedge_frame_sum
    (A B : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → V) :
    realTwoFormWedge A B e =
      ∑ k : Fin 6, actualTwoFormFrameCoefficient A e k *
        actualTwoFormFrameCoefficient B e (ASDGeometry.complementaryPair k) := by
  rw [realTwoFormWedge_apply]
  rw [actualTwoForm_swap A (e 3) (e 1), actualTwoForm_swap B (e 3) (e 1)]
  simp [Fin.sum_univ_succ, actualTwoFormFrameCoefficient,
    ASDGeometry.pairFirst, ASDGeometry.pairSecond, ASDGeometry.complementaryPair]
  ring

/-- Genuine scalar wedge/metric computation in ANY actual coordinate
frame. The density, including its orientation sign, is NOT discarded. -/
theorem metricFormulaHodge_wedge_frame
    (m : MetricOrientation V) (b : FourCoordinates V)
    (A B : V [⋀^Fin 2]→L[ℝ] ℝ) :
    realTwoFormWedge B (metricFormulaHodge m b A) (coordinateFrame b) =
      pointwiseVolume m b * pointwiseExteriorInner m b B A := by
  rw [realTwoFormWedge_frame_sum]
  unfold pointwiseExteriorInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [metricFormulaHodge_computational_pair m b A (ASDGeometry.complementaryPair k)]
  let raised : Fin 6 → ℝ := fun l => pointwiseRaisedCoefficient m b A
    (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)
  have hinv := congrFun (actualTwoFormCoefficientHodge_twice raised) k
  change pointwiseRaisedCoefficient m b A
      (ASDGeometry.pairFirst (ASDGeometry.complementaryPair (ASDGeometry.complementaryPair k)))
      (ASDGeometry.pairSecond (ASDGeometry.complementaryPair (ASDGeometry.complementaryPair k))) =
        pointwiseRaisedCoefficient m b A (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) at hinv
  change actualTwoFormFrameCoefficient B (coordinateFrame b) k *
      (pointwiseVolume m b * pointwiseRaisedCoefficient m b A
        (ASDGeometry.pairFirst (ASDGeometry.complementaryPair (ASDGeometry.complementaryPair k)))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair (ASDGeometry.complementaryPair k)))) = _
  rw [hinv]
  ring

/-- WEDGE CHARACTERIZATION AS ACTUAL TOP FORMS, not just a free coefficient
identity. It keeps the real induced metric and actual oriented metric-volume
form. The remaining general coordinate/frame-invariance port is documented. -/
theorem metricFormulaHodge_wedge_characterization
    (m : MetricOrientation V) (b : FourCoordinates V)
    (A B : V [⋀^Fin 2]→L[ℝ] ℝ) :
    realTwoFormWedge B (metricFormulaHodge m b A) =
      pointwiseExteriorInner m b B A • pointwiseMetricVolume m b := by
  have hbasis :
      (realTwoFormWedge B (metricFormulaHodge m b A) -
        pointwiseExteriorInner m b B A • pointwiseMetricVolume m b)
          (coordinateBasis b) = 0 := by
    have hb : (coordinateBasis b : Fin 4 → V) = coordinateFrame b :=
      funext (coordinateBasis_apply b)
    rw [hb]
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, metricFormulaHodge_wedge_frame m b A B,
      pointwiseMetricVolume_frame m b]
    ring
  have hz :
      (realTwoFormWedge B (metricFormulaHodge m b A) -
        pointwiseExteriorInner m b B A • pointwiseMetricVolume m b).toAlternatingMap = 0 :=
    (AlternatingMap.map_basis_eq_zero_iff (coordinateBasis b) _).mp hbasis
  apply sub_eq_zero.mp
  exact ContinuousAlternatingMap.toAlternatingMap_injective hz

/-- Actual wedge pairing is nondegenerate on genuine continuous two-forms.
The proof TESTS actual dual-wedge forms, not independently supplied arrays. -/
theorem realTwoFormWedge_right_injective (b : FourCoordinates V)
    (A B : V [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ T : V [⋀^Fin 2]→L[ℝ] ℝ, realTwoFormWedge T A = realTwoFormWedge T B) :
    A = B := by
  have hcoeff (l : Fin 6) :
      actualTwoFormFrameCoefficient A (coordinateFrame b) (ASDGeometry.complementaryPair l) =
        actualTwoFormFrameCoefficient B (coordinateFrame b) (ASDGeometry.complementaryPair l) := by
    have hh := congrArg (fun T : V [⋀^Fin 4]→L[ℝ] ℝ => T (coordinateFrame b))
      (h (pointwiseTwoFormBasis b l))
    rw [realTwoFormWedge_frame_sum, realTwoFormWedge_frame_sum] at hh
    have hb (k : Fin 6) :
        actualTwoFormFrameCoefficient (pointwiseTwoFormBasis b l) (coordinateFrame b) k =
          if l = k then 1 else 0 := pointwiseTwoFormBasis_frame b l k
    simpa [hb] using hh
  apply twoForm_eq_of_six_frame_values (coordinateBasis b)
  intro k
  rw [show (coordinateBasis b : Fin 4 → V) = coordinateFrame b from
    funext (coordinateBasis_apply b)]
  have hh := hcoeff (ASDGeometry.complementaryPair k)
  have ha := congrFun (actualTwoFormCoefficientHodge_twice
    (actualTwoFormFrameCoefficient A (coordinateFrame b))) k
  have hb := congrFun (actualTwoFormCoefficientHodge_twice
    (actualTwoFormFrameCoefficient B (coordinateFrame b))) k
  change actualTwoFormFrameCoefficient A (coordinateFrame b)
      (ASDGeometry.complementaryPair (ASDGeometry.complementaryPair k)) =
        actualTwoFormFrameCoefficient A (coordinateFrame b) k at ha
  change actualTwoFormFrameCoefficient B (coordinateFrame b)
      (ASDGeometry.complementaryPair (ASDGeometry.complementaryPair k)) =
        actualTwoFormFrameCoefficient B (coordinateFrame b) k at hb
  rw [ha,hb] at hh
  exact hh

/-- Uniqueness of the constructed scalar star from its ACTUAL wedge,
induced exterior metric and oriented metric-volume characterization.
This is not a hypothesis of the SD theorem above or below. -/
theorem metricFormulaHodge_unique
    (m : MetricOrientation V) (b : FourCoordinates V)
    (A H : V [⋀^Fin 2]→L[ℝ] ℝ)
    (hchar : ∀ B : V [⋀^Fin 2]→L[ℝ] ℝ,
      realTwoFormWedge B H = pointwiseExteriorInner m b B A • pointwiseMetricVolume m b) :
    H = metricFormulaHodge m b A := by
  apply realTwoFormWedge_right_injective b H (metricFormulaHodge m b A)
  intro B
  exact (hchar B).trans (metricFormulaHodge_wedge_characterization m b A B).symm

end Pointwise

section ColourConsumer
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {C : Type w} [Fintype C]
/-- SAME061 coefficients and SAME058 SD carrier on the actual arbitrary V,
for the constructed metric formula. No desired SD equivalence is an input. -/
theorem metricFormulaHodge_selfDual_iff_coeff16
    (m : MetricOrientation V) (b : FourCoordinates V)
    (hON : ∀ i j, m.metric (coordinateFrame b i) (coordinateFrame b j) =
      if i = j then 1 else 0)
    (hpos : 0 < m.orientation (coordinateFrame b))
    (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C) (A : V [⋀^Fin 2]→L[ℝ] W) :
    metricFormulaHodge m b A = A ↔
      coeff16 colour (coordinateFrame b) A ∈ selfDual16 C := by
  rw [metricFormulaHodge_selfDual_iff_three_pairs m b hON hpos A,
    coeff16_mem_selfDual16_iff]
end ColourConsumer

end KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
