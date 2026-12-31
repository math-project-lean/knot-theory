import KnotHolonomy.ProofExecution20261113.OriginalNormalGeneratorActsOnTheActualAdjointFiber
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 42000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function
open scoped _root_.Topology ContDiff Matrix InnerProductSpace ComplexConjugate
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalNormalGeneratorActsOnTheActualAdjointFiber

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalCoefficientInducesTheActualSkewAdjointOneForm

private abbrev op (T : AdjointModel) : EndModel :=
  AdjointFiber.toEnd SU2Model T

private abbrev act (T : AdjointModel) : SU2Model →L[ℝ] SU2Model :=
  AdjointFiber.realEndInclusion SU2Model T

private theorem detect {S T : AdjointModel}
    (h : ∀ w : SU2Model, op S w = op T w) : S = T := by
  apply Subtype.ext
  apply (FrobeniusEnd.operatorEquiv SU2Model).injective
  exact ContinuousLinearMap.ext h

private theorem skewOp (S : AdjointModel) :
    (op S).adjoint = -op S := by
  have h : star (op S) = -op S := skewAdjoint.mem_iff.mp S.property.1
  exact h

/-- Read the real submodule inner product in the complex trace pairing.
The minus sign is supplied by the first skew-Hermitian entry. -/
private theorem realPair (S T : AdjointModel) :
    inner ℝ S T =
      ((1 / 2 : ℂ) * -LinearMap.trace ℂ SU2Model
        ((op S).toLinearMap * (op T).toLinearMap)).re := by
  change (inner ℂ S.val T.val).re = _
  rw [FrobeniusEnd.inner_eq_trace SU2Model S.val T.val]
  change ((1 / 2 : ℂ) * LinearMap.trace ℂ SU2Model
    (((op S).adjoint.comp (op T)).toLinearMap)).re = _
  rw [skewOp, ContinuousLinearMap.neg_comp]
  change ((1 / 2 : ℂ) * LinearMap.trace ℂ SU2Model
    (-((op S).toLinearMap * (op T).toLinearMap))).re = _
  rw [map_neg]

private theorem cyclicCancellation
    (d s t : SU2Model →ₗ[ℂ] SU2Model) :
    LinearMap.trace ℂ SU2Model ((d * s - s * d) * t) +
      LinearMap.trace ℂ SU2Model (s * (d * t - t * d)) = 0 := by
  rw [sub_mul, mul_sub, map_sub, map_sub, ← mul_assoc s d t,
    ← mul_assoc s t d, LinearMap.trace_mul_comm ℂ (s * t) d, ← mul_assoc d s t]
  abel

private theorem pairedCancellation (x y : ℂ) (h : x + y = 0) :
    ((1 / 2 : ℂ) * -x).re + ((1 / 2 : ℂ) * -y).re = 0 := by
  rw [← Complex.add_re, ← mul_add, ← neg_add, h, neg_zero, mul_zero, Complex.zero_re]

private def represents (D : EndModel) (L : AdjointModel →L[ℝ] AdjointModel) : Prop :=
  ∀ (T : AdjointModel) (w : SU2Model),
    op (L T) w = D (op T w) - op T (D w)

private theorem representationLinear {D : EndModel}
    {L : AdjointModel →L[ℝ] AdjointModel} (h : represents D L)
    (T : AdjointModel) :
    (op (L T)).toLinearMap =
      D.toLinearMap * (op T).toLinearMap - (op T).toLinearMap * D.toLinearMap := by
  apply LinearMap.ext
  intro w
  exact h T w

private theorem skewAction {D : EndModel}
    {L : AdjointModel →L[ℝ] AdjointModel} (h : represents D L)
    (S T : AdjointModel) :
    inner ℝ (L S) T + inner ℝ S (L T) = 0 := by
  rw [realPair, realPair, representationLinear h S, representationLinear h T]
  exact pairedCancellation _ _
    (cyclicCancellation D.toLinearMap (op S).toLinearMap (op T).toLinearMap)

private abbrev Form := Model 4 →L[ℝ] ℝ
private abbrev Coefficient := Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel

/-- Form the operator-valued one-form as a single continuous linear
postcomposition, so smoothness includes the variation in operator norm. -/
private def induce (L : AdjointModel →L[ℝ] AdjointModel) :
    Form →L[ℝ] Coefficient :=
  (ContinuousLinearMap.smulRightL ℝ (Model 4)
    (AdjointModel →L[ℝ] AdjointModel)).flip L

private theorem induceValue (L : AdjointModel →L[ℝ] AdjointModel)
    (c : Form) (v : Model 4) : induce L c v = c v • L := rfl

private theorem smoothInduced {U : Set (Model 4)} {c : Model 4 → Form}
    (hc : ContDiffOn ℝ ∞ c U) (L : AdjointModel →L[ℝ] AdjointModel) :
    ContDiffOn ℝ ∞ (fun z => induce L (c z)) U :=
  (induce L).contDiff.comp_contDiffOn hc

private theorem skewInduced {D : EndModel}
    {L : AdjointModel →L[ℝ] AdjointModel} (h : represents D L)
    (c : Form) (v : Model 4) (S T : AdjointModel) :
    inner ℝ (induce L c v S) T + inner ℝ S (induce L c v T) = 0 := by
  change inner ℝ (c v • L S) T + inner ℝ S (c v • L T) = 0
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_add, skewAction h, mul_zero]

private theorem evalInduced {D : EndModel}
    {L : AdjointModel →L[ℝ] AdjointModel} (h : represents D L)
    (c : Form) (v : Model 4) (T : AdjointModel) (w : SU2Model) :
    op (induce L c v T) w = c v • (D (op T w) - op T (D w)) := by
  let J := AdjointFiber.realEndInclusion SU2Model
  change J (c v • L T) w = _
  rw [map_smul, smul_apply]
  exact congrArg (fun x : SU2Model => c v • x) (h T w)

private theorem parallelInduced {A : AdjointModel}
    {L : AdjointModel →L[ℝ] AdjointModel} (hA : L A = 0)
    (c : Form) (v : Model 4) : induce L c v A = 0 := by
  change c v • L A = 0
  rw [hA, smul_zero]

/-- Algebraic cancellation in the Leibniz rule before specializing to
derivatives. The same sign occurs in both original covariant derivatives. -/
private theorem productSlot {D : EndModel}
    {L : AdjointModel →L[ℝ] AdjointModel} (h : represents D L)
    (c : Form) (v : Model 4) (T dT : AdjointModel) (w dw : SU2Model) :
    op (dT + induce L c v T) w + op T (dw + c v • D w) =
      op T dw + op dT w + c v • D (op T w) := by
  change op dT w + op (induce L c v T) w + op T (dw + c v • D w) = _
  rw [evalInduced h, map_add, ContinuousLinearMap.map_smul_of_tower, smul_sub]
  abel

private theorem productDerivative {W : Set (Model 4)} {z : Model 4}
    (hz : UniqueDiffWithinAt ℝ W z)
    {T : Model 4 → AdjointModel} {w : Model 4 → SU2Model}
    (hT : DifferentiableWithinAt ℝ T W z)
    (hw : DifferentiableWithinAt ℝ w W z) (v : Model 4) :
    fderivWithin ℝ (fun x => op (T x) (w x)) W z v =
      op (T z) (fderivWithin ℝ w W z v) +
        op (fderivWithin ℝ T W z v) (w z) := by
  let J := AdjointFiber.realEndInclusion SU2Model
  have hJ : HasFDerivWithinAt (fun x => act (T x))
      (J.comp (fderivWithin ℝ T W z)) W z :=
    (J.hasFDerivAt).comp_hasFDerivWithinAt z hT.hasFDerivWithinAt
  have he := (hJ.clm_apply hw.hasFDerivWithinAt).fderivWithin hz
  exact DFunLike.congr_fun he v

private theorem covariantProduct {D : EndModel}
    {L : AdjointModel →L[ℝ] AdjointModel} (h : represents D L)
    (c : Form) {W : Set (Model 4)} {z : Model 4}
    (hz : UniqueDiffWithinAt ℝ W z)
    {T : Model 4 → AdjointModel} {w : Model 4 → SU2Model}
    (hT : DifferentiableWithinAt ℝ T W z)
    (hw : DifferentiableWithinAt ℝ w W z) (v : Model 4) :
    op (fderivWithin ℝ T W z v + induce L c v (T z)) (w z) +
        op (T z) (fderivWithin ℝ w W z v + c v • D (w z)) =
      fderivWithin ℝ (fun x => op (T x) (w x)) W z v +
        c v • D (op (T z) (w z)) := by
  rw [productDerivative hz hT hw]
  exact productSlot h c v _ _ _ _

/-- The last equation in the cover connection condition can be checked
by evaluating on constant original vectors. In particular this criterion
requires no differentiable choice of a testing frame. -/
private theorem detectDerivative {D : EndModel}
    {L : AdjointModel →L[ℝ] AdjointModel} (h : represents D L)
    (c : Form) {W : Set (Model 4)} {z : Model 4}
    (hz : UniqueDiffWithinAt ℝ W z)
    {T : Model 4 → AdjointModel} (hT : DifferentiableWithinAt ℝ T W z)
    (v : Model 4) (R : AdjointModel) :
    fderivWithin ℝ T W z v + induce L c v (T z) = R ↔
      ∀ w : SU2Model, op R w + op (T z) (c v • D w) =
        fderivWithin ℝ (fun x => op (T x) w) W z v +
          c v • D (op (T z) w) := by
  have he (w : SU2Model) :
      op (fderivWithin ℝ T W z v + induce L c v (T z)) w +
        op (T z) (c v • D w) =
      fderivWithin ℝ (fun x => op (T x) w) W z v + c v • D (op (T z) w) := by
    have hh := covariantProduct h c hz hT
      (w := fun _ => w) (differentiableWithinAt_const w) v
    simpa only [fderivWithin_const_apply, zero_apply, zero_add] using hh
  constructor
  · intro hR w
    rw [← hR]
    exact he w
  · intro hR
    apply detect
    intro w
    exact add_right_cancel ((he w).trans (hR w).symm)

private theorem coefficientUnique {D : EndModel}
    {L : AdjointModel →L[ℝ] AdjointModel} (h : represents D L)
    (c : Form) (K : Coefficient)
    (hK : ∀ (v : Model 4) (T : AdjointModel) (w : SU2Model),
      op (K v T) w = c v • (D (op T w) - op T (D w))) :
    K = induce L c := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro T
  apply detect
  intro w
  exact (hK v T w).trans (evalInduced h c v T w).symm

/-- The normal second-order coefficient has nonpositive quadratic
form. Its energy is measured in the normalized real adjoint norm. -/
private theorem secondOrderEnergy {D : EndModel}
    {L : AdjointModel →L[ℝ] AdjointModel} (h : represents D L)
    (c : Form) (v : Model 4) (T : AdjointModel) :
    inner ℝ (induce L c v (induce L c v T)) T = -(c v ^ 2 * ‖L T‖ ^ 2) := by
  have he : inner ℝ (induce L c v T) (induce L c v T) =
      c v ^ 2 * ‖L T‖ ^ 2 := by
    change inner ℝ (c v • L T) (c v • L T) = _
    rw [real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← mul_assoc, sq (c v)]
  have hs := skewInduced h c v (induce L c v T) T
  rw [he] at hs
  exact eq_neg_of_add_eq_zero_left hs

private theorem metricCompatibility {D : EndModel}
    {L : AdjointModel →L[ℝ] AdjointModel} (h : represents D L)
    (c : Form) (v : Model 4) (S T dS dT : AdjointModel) :
    inner ℝ (dS + induce L c v S) T + inner ℝ S (dT + induce L c v T) =
      inner ℝ dS T + inner ℝ S dT := by
  rw [inner_add_left, inner_add_right, add_add_add_comm, skewInduced h, add_zero]

/-- The skew operator and its normalization are fixed before the
one-form is chosen. Smoothness only uses the stated domain. The
within-derivative identities also apply to a smaller off-axis domain. -/
theorem normalCoefficientInducesTheActualSkewAdjointOneForm :
∀ (U : Set (Model 4)) (c : Model 4 → Model 4 →L[ℝ] ℝ),
    ContDiffOn ℝ ∞ c U →
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    ∃ (D : SU2Model →L[ℂ] SU2Model) (A : AdjointModel)
      (L : AdjointModel →L[ℝ] AdjointModel)
      (B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel),
      (∀ w : SU2Model, D w = Complex.I • ((2 : ℂ) • P₀ w - w)) ∧
      D.adjoint = -D ∧
      AdjointFiber.toEnd SU2Model A = D ∧ ‖A‖ ^ 2 = 1 ∧
      (∀ (T : AdjointModel) (w : SU2Model),
        AdjointFiber.toEnd SU2Model (L T) w =
          D (AdjointFiber.toEnd SU2Model T w) - AdjointFiber.toEnd SU2Model T (D w)) ∧
      (∀ S T : AdjointModel, inner ℝ (L S) T + inner ℝ S (L T) = 0) ∧
      ContDiffOn ℝ ∞ B U ∧
      (∀ z v : Model 4, B z v = c z v • L ∧ B z v A = 0) ∧
      (∀ (z v : Model 4) (S T : AdjointModel),
        inner ℝ (B z v S) T + inner ℝ S (B z v T) = 0) ∧
      (∀ (z v : Model 4) (T : AdjointModel) (w : SU2Model),
        AdjointFiber.toEnd SU2Model (B z v T) w =
          c z v • (D (AdjointFiber.toEnd SU2Model T w) - AdjointFiber.toEnd SU2Model T (D w))) ∧
      (∀ (z v : Model 4) (T : AdjointModel),
        inner ℝ (B z v (B z v T)) T = -(c z v ^ 2 * ‖L T‖ ^ 2)) ∧
      (∀ (z v : Model 4) (S T dS dT : AdjointModel),
        inner ℝ (dS + B z v S) T + inner ℝ S (dT + B z v T) =
          inner ℝ dS T + inner ℝ S dT) ∧
      (∀ (z : Model 4) (K : Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel),
        (∀ (v : Model 4) (T : AdjointModel) (w : SU2Model),
          AdjointFiber.toEnd SU2Model (K v T) w =
            c z v • (D (AdjointFiber.toEnd SU2Model T w) - AdjointFiber.toEnd SU2Model T (D w))) →
        K = B z) ∧
      ∀ (W : Set (Model 4)) (z v : Model 4) (T : Model 4 → AdjointModel),
        UniqueDiffWithinAt ℝ W z → DifferentiableWithinAt ℝ T W z →
        (∀ w : Model 4 → SU2Model, DifferentiableWithinAt ℝ w W z →
          AdjointFiber.toEnd SU2Model (fderivWithin ℝ T W z v + B z v (T z)) (w z) +
            AdjointFiber.toEnd SU2Model (T z) (fderivWithin ℝ w W z v + c z v • D (w z)) =
          fderivWithin ℝ (fun x => AdjointFiber.toEnd SU2Model (T x) (w x)) W z v +
            c z v • D (AdjointFiber.toEnd SU2Model (T z) (w z))) ∧
        ∀ R : AdjointModel, fderivWithin ℝ T W z v + B z v (T z) = R ↔
          ∀ w : SU2Model,
            AdjointFiber.toEnd SU2Model R w + AdjointFiber.toEnd SU2Model (T z) (c z v • D w) =
              fderivWithin ℝ (fun x => AdjointFiber.toEnd SU2Model (T x) w) W z v +
                c z v • D (AdjointFiber.toEnd SU2Model (T z) w) := by
  intro U c hc P₀
  obtain ⟨D, A, L, hD, hsk, -, -, -, -, hA, hnorm, hzero, hL, -⟩ :=
    normalGeneratorActsOnTheActualAdjointFiber P₀ (fun _ => rfl)
  have h : represents D L := hL
  refine ⟨D, A, L, fun z => induce L (c z), hD, hsk, hA, hnorm, hL,
    skewAction h, smoothInduced hc L, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z v
    exact ⟨induceValue L (c z) v, parallelInduced hzero (c z) v⟩
  · intro z v S T
    exact skewInduced h (c z) v S T
  · intro z v T w
    exact evalInduced h (c z) v T w
  · intro z v T
    exact secondOrderEnergy h (c z) v T
  · intro z v S T dS dT
    exact metricCompatibility h (c z) v S T dS dT
  · intro z K hK
    exact coefficientUnique h (c z) K hK
  · intro W z v T hz hT
    constructor
    · intro w hw
      exact covariantProduct h (c z) hz hT hw v
    · intro R
      exact detectDerivative h (c z) hz hT v R

end KnotHolonomy.ProofExecution20261113.OriginalNormalCoefficientInducesTheActualSkewAdjointOneForm
