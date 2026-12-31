import KnotHolonomy.FullContracts20261013.ASDAdjoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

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

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalGeneratorActsOnTheActualAdjointFiber

/-- Extract the fixed line in the given Euclidean coordinates. -/
private def firstLine : SU2Model →ₗ[ℂ] SU2Model where
  toFun v := WithLp.toLp 2 ![v 0, 0]
  map_add' v w := by
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · change (0 : ℂ) = 0 + 0
      rw [zero_add]
  map_smul' r v := by
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · change (0 : ℂ) = r * 0
      rw [mul_zero]

private def diagonal : EndModel :=
  Complex.I • ((2 : ℂ) • firstLine.toContinuousLinearMap -
    ContinuousLinearMap.id ℂ SU2Model)

private theorem diagonalFormula (v : SU2Model) :
    diagonal v =
      Complex.I • ((2 : ℂ) • (WithLp.toLp 2 ![v 0, 0] : SU2Model) - v) :=
  rfl

private theorem entryZero (v : SU2Model) :
    diagonal v 0 = Complex.I * v 0 := by
  change Complex.I * ((2 : ℂ) * v 0 - v 0) = _
  ring

private theorem entryOne (v : SU2Model) :
    diagonal v 1 = -Complex.I * v 1 := by
  change Complex.I * ((2 : ℂ) * 0 - v 1) = _
  ring

private theorem diagonalSquare (v : SU2Model) :
    diagonal (diagonal v) = -v := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change diagonal (diagonal v) 0 = -(v 0)
    rw [entryZero, entryZero, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  · change diagonal (diagonal v) 1 = -(v 1)
    rw [entryOne, entryOne, ← mul_assoc, neg_mul_neg, Complex.I_mul_I, neg_one_mul]

private theorem diagonalInner (v w : SU2Model) :
    inner ℂ (diagonal v) w + inner ℂ v (diagonal w) = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    entryZero, entryOne, map_mul, map_neg, Complex.conj_I]
  ring

private theorem diagonalAdjoint :
    diagonal.adjoint = -diagonal := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, neg_apply,
    inner_neg_right]
  exact eq_neg_of_add_eq_zero_left (diagonalInner w v)

private theorem diagonalIsometry (v w : SU2Model) :
    inner ℂ (diagonal v) (diagonal w) = inner ℂ v w := by
  have h := diagonalInner v (diagonal w)
  rw [diagonalSquare, inner_neg_right, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

private theorem diagonalTrace :
    LinearMap.trace ℂ SU2Model diagonal.toLinearMap = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℂ),
    Fin.sum_univ_two]
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  change inner ℂ (e 0) (diagonal (e 0)) + inner ℂ (e 1) (diagonal (e 1)) = 0
  simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    entryZero, entryOne]

/-- Both defining predicates are imposed on the original endomorphism. -/
private def axis : AdjointModel :=
  ⟨(FrobeniusEnd.operatorEquiv SU2Model).symm diagonal, by
    constructor
    · change diagonal.adjoint = -diagonal
      exact diagonalAdjoint
    · exact diagonalTrace⟩

private theorem axisValue :
    AdjointFiber.toEnd SU2Model axis = diagonal := rfl

private theorem axisUnitary :
    (diagonal.adjoint.comp diagonal).toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro v
  change diagonal.adjoint (diagonal v) = v
  rw [diagonalAdjoint, neg_apply, diagonalSquare, neg_neg]

/-- This normalization uses the actual half-trace metric. -/
private theorem axisNorm :
    ‖axis‖ ^ 2 = 1 := by
  rw [AdjointFiber.norm_sq_trace SU2Model axis, axisValue, axisUnitary,
    LinearMap.trace_id]
  norm_num [SU2Model, finrank_euclideanSpace_fin]

private abbrev readEnd (T : AdjointModel) : EndModel :=
  AdjointFiber.toEnd SU2Model T

private theorem readInjective {S T : AdjointModel}
    (h : ∀ v : SU2Model, readEnd S v = readEnd T v) :
    S = T := by
  apply Subtype.ext
  apply (FrobeniusEnd.operatorEquiv SU2Model).injective
  exact ContinuousLinearMap.ext h

private theorem readSkew (T : AdjointModel) :
    (readEnd T).adjoint = -readEnd T := by
  have h : star (readEnd T) = -readEnd T :=
    skewAdjoint.mem_iff.mp T.property.1
  exact h

private def bracket (D : EndModel) (T : AdjointModel) : EndModel :=
  D * readEnd T - readEnd T * D

private theorem bracketEval (D : EndModel) (T : AdjointModel) (v : SU2Model) :
    bracket D T v = D (readEnd T v) - readEnd T (D v) := rfl

private theorem bracketSkew (D : EndModel) (hD : D.adjoint = -D)
    (T : AdjointModel) :
    (bracket D T).adjoint = -bracket D T := by
  unfold bracket
  simp only [map_sub, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    hD, readSkew, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
    neg_neg]
  abel

private theorem bracketTrace (D : EndModel) (T : AdjointModel) :
    LinearMap.trace ℂ SU2Model (bracket D T).toLinearMap = 0 := by
  change LinearMap.trace ℂ SU2Model
    (D.toLinearMap * (readEnd T).toLinearMap -
      (readEnd T).toLinearMap * D.toLinearMap) = 0
  rw [map_sub, LinearMap.trace_mul_comm, sub_self]

private def action (D : EndModel) (hD : D.adjoint = -D)
    (T : AdjointModel) : AdjointModel :=
  ⟨(FrobeniusEnd.operatorEquiv SU2Model).symm (bracket D T), by
    constructor
    · change (bracket D T).adjoint = -bracket D T
      exact bracketSkew D hD T
    · exact bracketTrace D T⟩

private theorem actionEval (D : EndModel) (hD : D.adjoint = -D)
    (T : AdjointModel) (v : SU2Model) :
    readEnd (action D hD T) v = D (readEnd T v) - readEnd T (D v) :=
  bracketEval D T v

private theorem actionAdd (D : EndModel) (hD : D.adjoint = -D)
    (S T : AdjointModel) :
    action D hD (S + T) = action D hD S + action D hD T := by
  apply readInjective
  intro v
  change D (readEnd S v + readEnd T v) -
      (readEnd S (D v) + readEnd T (D v)) =
    (D (readEnd S v) - readEnd S (D v)) +
      (D (readEnd T v) - readEnd T (D v))
  rw [map_add]
  abel

private theorem readRealScalar (r : ℝ) (T : AdjointModel) (v : SU2Model) :
    readEnd (r • T) v = r • readEnd T v := by
  let J := AdjointFiber.realEndInclusion SU2Model
  change J (r • T) v = r • J T v
  rw [map_smul, smul_apply]

private theorem actionSmul (D : EndModel) (hD : D.adjoint = -D)
    (r : ℝ) (T : AdjointModel) :
    action D hD (r • T) = r • action D hD T := by
  apply readInjective
  intro v
  rw [actionEval, readRealScalar, readRealScalar, readRealScalar, actionEval,
    ContinuousLinearMap.map_smul_of_tower, smul_sub]

private def infinitesimal (D : EndModel) (hD : D.adjoint = -D) :
    AdjointModel →L[ℝ] AdjointModel :=
  LinearMap.toContinuousLinearMap {
    toFun := action D hD
    map_add' := actionAdd D hD
    map_smul' := actionSmul D hD }

private abbrev normalAction : AdjointModel →L[ℝ] AdjointModel :=
  infinitesimal diagonal diagonalAdjoint

private theorem normalEval (T : AdjointModel) (v : SU2Model) :
    readEnd (normalAction T) v =
      diagonal (readEnd T v) - readEnd T (diagonal v) :=
  actionEval diagonal diagonalAdjoint T v

private theorem axisParallel :
    normalAction axis = 0 := by
  apply readInjective
  intro v
  rw [normalEval]
  change diagonal (diagonal v) - diagonal (diagonal v) = 0
  rw [sub_self]

/-- A fixed commuting unitary intertwines the induced action on every
pair of fibers related by the same change of frame. -/
private theorem normalIntertwines (U : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hU : ∀ v : SU2Model, diagonal (U v) = U (diagonal v))
    (S T : AdjointModel)
    (hST : ∀ v : SU2Model, readEnd S (U v) = U (readEnd T v))
    (v : SU2Model) :
    readEnd (normalAction S) (U v) = U (readEnd (normalAction T) v) := by
  rw [normalEval, normalEval, hST, hU, hU, hST, map_sub]

private theorem commutesIff (T : AdjointModel) :
    normalAction T = 0 ↔
      ∀ v : SU2Model, diagonal (readEnd T v) = readEnd T (diagonal v) := by
  constructor
  · intro h v
    apply sub_eq_zero.mp
    exact (normalEval T v).symm.trans (congrArg (fun X => readEnd X v) h)
  · intro h
    apply readInjective
    intro v
    exact (normalEval T v).trans (sub_eq_zero.mpr (h v))

/-- The coefficient in the adjoint connection is determined by its
action on the original rank two bundle. -/
private theorem actionUnique (L : AdjointModel →L[ℝ] AdjointModel)
    (hL : ∀ (T : AdjointModel) (v : SU2Model),
      readEnd (L T) v = diagonal (readEnd T v) - readEnd T (diagonal v)) :
    L = normalAction := by
  apply ContinuousLinearMap.ext
  intro T
  apply readInjective
  intro v
  exact (hL T v).trans (normalEval T v).symm

/-- The second action fixes the sign of the zero-order term when the
normal part of the covariant derivative is applied twice. -/
private theorem secondAction (T : AdjointModel) (v : SU2Model) :
    readEnd (normalAction (normalAction T)) v =
      -(readEnd T v + diagonal (readEnd T (diagonal v))) -
        (readEnd T v + diagonal (readEnd T (diagonal v))) := by
  rw [normalEval, normalEval, normalEval, map_sub, diagonalSquare,
    diagonalSquare, map_neg]
  abel

/-- The diagonal complex generator lies on the unit sphere in the
normalized adjoint metric. The positive commutator is a real continuous
linear endomorphism of the same actual adjoint fiber. -/
theorem normalGeneratorActsOnTheActualAdjointFiber :
∀ (P₀ : SU2Model → SU2Model),
    (∀ v : SU2Model, P₀ v = (WithLp.toLp 2 ![v 0, 0] : SU2Model)) →
    ∃ (D : SU2Model →L[ℂ] SU2Model) (A : AdjointModel)
      (L : AdjointModel →L[ℝ] AdjointModel),
      (∀ v : SU2Model, D v = Complex.I • ((2 : ℂ) • P₀ v - v)) ∧
      D.adjoint = -D ∧
      (∀ v w : SU2Model, inner ℂ (D v) w + inner ℂ v (D w) = 0) ∧
      LinearMap.trace ℂ SU2Model D.toLinearMap = 0 ∧
      (∀ v : SU2Model, D (D v) = -v) ∧
      (∀ v w : SU2Model, inner ℂ (D v) (D w) = inner ℂ v w) ∧
      AdjointFiber.toEnd SU2Model A = D ∧ ‖A‖ ^ 2 = 1 ∧ L A = 0 ∧
      (∀ (T : AdjointModel) (v : SU2Model),
        AdjointFiber.toEnd SU2Model (L T) v =
          D (AdjointFiber.toEnd SU2Model T v) - AdjointFiber.toEnd SU2Model T (D v)) ∧
      (∀ T : AdjointModel,
        (AdjointFiber.toEnd SU2Model (L T)).adjoint = -AdjointFiber.toEnd SU2Model (L T) ∧
        LinearMap.trace ℂ SU2Model (AdjointFiber.toEnd SU2Model (L T)).toLinearMap = 0) ∧
      (∀ T : AdjointModel, L T = 0 ↔ ∀ v : SU2Model,
        D (AdjointFiber.toEnd SU2Model T v) = AdjointFiber.toEnd SU2Model T (D v)) ∧
      (∀ (T : AdjointModel) (v : SU2Model),
        let x := AdjointFiber.toEnd SU2Model T v + D (AdjointFiber.toEnd SU2Model T (D v))
        AdjointFiber.toEnd SU2Model (L (L T)) v = -x - x) ∧
      (∀ (U : SU2Model ≃ₗᵢ[ℂ] SU2Model),
        (∀ v : SU2Model, D (U v) = U (D v)) →
        ∀ S T : AdjointModel,
          (∀ v : SU2Model, AdjointFiber.toEnd SU2Model S (U v) =
            U (AdjointFiber.toEnd SU2Model T v)) →
          ∀ v : SU2Model, AdjointFiber.toEnd SU2Model (L S) (U v) =
            U (AdjointFiber.toEnd SU2Model (L T) v)) ∧
      ∀ K : AdjointModel →L[ℝ] AdjointModel,
        (∀ (T : AdjointModel) (v : SU2Model),
          AdjointFiber.toEnd SU2Model (K T) v =
            D (AdjointFiber.toEnd SU2Model T v) - AdjointFiber.toEnd SU2Model T (D v)) →
        K = L := by
  intro P₀ hP
  refine ⟨diagonal, axis, normalAction, ?_, diagonalAdjoint, diagonalInner,
    diagonalTrace, diagonalSquare, diagonalIsometry, axisValue, axisNorm,
    axisParallel, normalEval,
    ?_, commutesIff, secondAction, normalIntertwines, actionUnique⟩
  · intro v
    rw [hP]
    exact diagonalFormula v
  · intro T
    exact ⟨bracketSkew diagonal diagonalAdjoint T, bracketTrace diagonal T⟩

end KnotHolonomy.ProofExecution20261113.OriginalNormalGeneratorActsOnTheActualAdjointFiber
