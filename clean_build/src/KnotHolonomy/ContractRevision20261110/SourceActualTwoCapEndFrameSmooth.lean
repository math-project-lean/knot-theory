import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndFrame
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldFrameAlgebra
import KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

/-!
Both actual adjoint frame changes, as smooth operator-valued fields on
the common punctured end/chart domain. They are reconstructed from the
literal original rank-two transition. Its inverse is the actual inverse
operator; no SU(2) lift of a U(2) frame and no axis regularity are assumed.
All full-axis assertions remain consumers of the original connection PDE.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndFrameSmooth
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeProductEndAdjointFrame NativeOrbifoldFrameAlgebra
open NativeCoverCoefficientCurvature NativeEndFrameRegularity PositiveWeightSupply
open SourceActualTwoCapEndFrame

section Conjugation
universe v w r
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]
  {R : Type r} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [FiniteDimensional ℂ R] [CompleteSpace R]

theorem nativeUnitaryAdjointConjugate_trans (U : V ≃ₗᵢ[ℂ] W)
    (P : W ≃ₗᵢ[ℂ] R) (A : AdjointFiber V) :
    nativeUnitaryAdjointConjugate (U.trans P) A =
      nativeUnitaryAdjointConjugate P (nativeUnitaryAdjointConjugate U A) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem nativeUnitaryAdjointConjugate_symm_apply (U : V ≃ₗᵢ[ℂ] W)
    (A : AdjointFiber V) :
    nativeUnitaryAdjointConjugate U.symm (nativeUnitaryAdjointConjugate U A) = A :=
  (nativeUnitaryAdjointIsometry U).symm_apply_apply A

theorem nativeUnitaryAdjointConjugate_apply_symm (U : V ≃ₗᵢ[ℂ] W)
    (A : AdjointFiber W) :
    nativeUnitaryAdjointConjugate U (nativeUnitaryAdjointConjugate U.symm A) = A :=
  (nativeUnitaryAdjointIsometry U).apply_symm_apply A

end Conjugation

/- Pin the existing operator-norm structures once, before constructing
the iterated real continuous-linear-map spaces. -/
local instance : NormedAddCommGroup EndModel :=
  inferInstanceAs (NormedAddCommGroup (SU2Model →L[ℂ] SU2Model))
local instance : NormedSpace ℝ EndModel :=
  inferInstanceAs (NormedSpace ℝ (SU2Model →L[ℂ] SU2Model))
local instance : NormedAddCommGroup (EndModel →L[ℝ] EndModel) := inferInstance
local instance : NormedSpace ℝ (EndModel →L[ℝ] EndModel) := inferInstance

/-- Actual left composition, restricted to real scalars.  Finite-dimensional
continuity uses the existing complex-operator norm without changing it. -/
def actualEndLeftOperator : EndModel →L[ℝ] (EndModel →L[ℝ] EndModel) :=
  LinearMap.toContinuousLinearMap {
    toFun A := LinearMap.toContinuousLinearMap {
      toFun B := A * B
      map_add' B C := mul_add A B C
      map_smul' r B := by
        apply ContinuousLinearMap.ext
        intro v
        change A (r • B v) = r • A (B v)
        exact (A.restrictScalars ℝ).map_smul r (B v) }
    map_add' A B := by
      apply ContinuousLinearMap.ext
      intro C
      exact add_mul A B C
    map_smul' r A := by
      apply ContinuousLinearMap.ext
      intro B
      apply ContinuousLinearMap.ext
      intro v
      rfl }

/-- Actual right composition, in the same real operator spaces. -/
def actualEndRightOperator : EndModel →L[ℝ] (EndModel →L[ℝ] EndModel) :=
  LinearMap.toContinuousLinearMap {
    toFun A := LinearMap.toContinuousLinearMap {
      toFun B := B * A
      map_add' B C := add_mul B C A
      map_smul' r B := by
        apply ContinuousLinearMap.ext
        intro v
        rfl }
    map_add' A B := by
      apply ContinuousLinearMap.ext
      intro C
      exact mul_add C A B
    map_smul' r A := by
      apply ContinuousLinearMap.ext
      intro B
      apply ContinuousLinearMap.ext
      intro v
      change B (r • A v) = r • B (A v)
      exact (B.restrictScalars ℝ).map_smul r (A v) }

/-- Finite continuous linear reconstruction, retaining every actual
endomorphism entry. On a unitary pair this is genuine conjugation. -/
def actualRankTwoConjugationOperator (U V : EndModel) : ModelEnd :=
  modelEndRetraction.comp
    ((actualEndLeftOperator U).comp
      ((actualEndRightOperator V).comp
        (AdjointFiber.endInclusion SU2Model)))

theorem actualRankTwoConjugationOperator_apply (U V : EndModel) (A : AdjointModel) :
    actualRankTwoConjugationOperator U V A =
      modelEndRetraction (U * (AdjointFiber.toEnd SU2Model A * V)) := rfl

theorem actualRankTwoConjugationOperator_contDiff :
    ContDiff ℝ ∞ (fun p : EndModel × EndModel => actualRankTwoConjugationOperator p.1 p.2) := by
  have hL : ContDiff ℝ ∞ (fun p : EndModel × EndModel => actualEndLeftOperator p.1) :=
    actualEndLeftOperator.contDiff.comp contDiff_fst
  have hR : ContDiff ℝ ∞ (fun p : EndModel × EndModel =>
      actualEndRightOperator p.2) :=
    actualEndRightOperator.contDiff.comp contDiff_snd
  exact contDiff_const.clm_comp (hL.clm_comp (hR.clm_comp contDiff_const))

theorem actualRankTwoConjugationOperator_unitary (U : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (A : AdjointModel) :
    actualRankTwoConjugationOperator U.toContinuousLinearEquiv.toContinuousLinearMap
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap A =
      nativeUnitaryAdjointConjugate U A := by
  change modelEndRetraction (AdjointFiber.toEnd SU2Model
    (nativeUnitaryAdjointConjugate U A)) = _
  exact modelEndRetraction_toEnd _

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
  (C : OrbifoldChart E nu omega) (side : Bool)

def actualOriginalEndRankTwo (z : ActualOriginalOffAxis E C) : EndModel :=
  matrixFromColumns (fun j => actualOriginalToEndRankTwo E C side z (standardModelBasis j))

def actualOriginalEndRankTwoEquiv (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) :
    SU2Model ≃ₗᵢ[ℂ] SU2Model :=
  (C.unitaryFrame z).symm.trans (actualEndUnitaryFrame E side (coverPoint nu C.chart z) hz)

theorem actualOriginalEndRankTwo_eq (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) :
    actualOriginalEndRankTwo E C side z =
      (actualOriginalEndRankTwoEquiv E C side z hz).toContinuousLinearEquiv.toContinuousLinearMap := by
  let U := (actualOriginalEndRankTwoEquiv E C side z hz).toContinuousLinearEquiv.toContinuousLinearMap
  have hc : (fun j => actualOriginalToEndRankTwo E C side z (standardModelBasis j)) =
      fun j => U (standardModelBasis j) := by
    funext j
    exact (actualEndUnitaryFrame_apply E side (coverPoint nu C.chart z) hz _).symm
  change matrixFromColumns _ = U
  rw [hc,←matrixFromColumns_mul,matrixFromColumns_basis,mul_one]

def actualOriginalEndRankTwoUnit (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) : EndModelˣ where
  val := (actualOriginalEndRankTwoEquiv E C side z hz).toContinuousLinearEquiv.toContinuousLinearMap
  inv := (actualOriginalEndRankTwoEquiv E C side z hz).symm.toContinuousLinearEquiv.toContinuousLinearMap
  val_inv := by
    apply ContinuousLinearMap.ext
    intro v
    exact (actualOriginalEndRankTwoEquiv E C side z hz).apply_symm_apply v
  inv_val := by
    apply ContinuousLinearMap.ext
    intro v
    exact (actualOriginalEndRankTwoEquiv E C side z hz).symm_apply_apply v

theorem actualOriginalEndRankTwo_contMDiffAt (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) :
    ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,EndModel) ∞ (actualOriginalEndRankTwo E C side) z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (matrixFromColumns.restrictScalars ℝ).contDiff.comp_contMDiffAt
  apply contMDiffAt_pi_space.mpr
  intro j
  exact (actualOriginalToEndRankTwo_contMDiffAt E C side z hz (standardModelBasis j)).comp z
    (contMDiffAt_id.prodMk contMDiffAt_const)

/-- A totalized evaluation device. No regularity at the axis is asserted. -/
def actualOriginalEndRankTwoField (z : Model 4) : EndModel := by
  classical
  exact if hz : z ∈ OffAxisSource (G := G) nu C.chart
    then actualOriginalEndRankTwo E C side ⟨z,hz⟩ else 1

theorem actualOriginalEndRankTwoField_apply (z : ActualOriginalOffAxis E C) :
    actualOriginalEndRankTwoField E C side z.val = actualOriginalEndRankTwo E C side z := by
  unfold actualOriginalEndRankTwoField
  split_ifs with hz
  · rfl
  · exact False.elim (hz z.property)

theorem actualOriginalEndRankTwoField_unit (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) :
    actualOriginalEndRankTwoField E C side z.val = actualOriginalEndRankTwoUnit E C side z hz := by
  rw [actualOriginalEndRankTwoField_apply,actualOriginalEndRankTwo_eq E C side z hz]
  rfl

theorem actualOriginalEndRankTwoField_contDiffAt (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) :
    ContDiffAt ℝ ∞ (actualOriginalEndRankTwoField E C side) z.val := by
  have hs : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,EndModel) ∞
      (fun w : ActualOriginalOffAxis E C => actualOriginalEndRankTwoField E C side w.val) z := by
    apply (actualOriginalEndRankTwo_contMDiffAt E C side z hz).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (actualOriginalEndRankTwoField_apply E C side)
  exact (contMDiffAt_subtype_iff.mp hs).contDiffAt

theorem actualOriginalEndRankTwoField_inverse_contDiffAt (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) :
    ContDiffAt ℝ ∞ (fun y => Ring.inverse (actualOriginalEndRankTwoField E C side y)) z.val := by
  have hi : ContDiffAt ℝ ∞ (Ring.inverse : EndModel → EndModel)
      (actualOriginalEndRankTwoField E C side z.val) := by
    rw [actualOriginalEndRankTwoField_unit E C side z hz]
    exact contDiffAt_ringInverse ℝ (actualOriginalEndRankTwoUnit E C side z hz)
  exact hi.comp z.val (actualOriginalEndRankTwoField_contDiffAt E C side z hz)

def actualOriginalToEndModelField (z : Model 4) : ModelEnd :=
  actualRankTwoConjugationOperator (actualOriginalEndRankTwoField E C side z)
    (Ring.inverse (actualOriginalEndRankTwoField E C side z))

def actualEndToOriginalModelField (z : Model 4) : ModelEnd :=
  actualRankTwoConjugationOperator (Ring.inverse (actualOriginalEndRankTwoField E C side z))
    (actualOriginalEndRankTwoField E C side z)

theorem actualOriginalToEndModelField_contDiffAt (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) :
    ContDiffAt ℝ ∞ (actualOriginalToEndModelField E C side) z.val := by
  let F : Model 4 → EndModel := actualOriginalEndRankTwoField E C side
  have hF : ContDiffAt ℝ ∞ F z.val := actualOriginalEndRankTwoField_contDiffAt E C side z hz
  have hi : ContDiffAt ℝ ∞ (fun y : Model 4 => Ring.inverse (F y)) z.val :=
    actualOriginalEndRankTwoField_inverse_contDiffAt E C side z hz
  have hpair : ContDiffAt ℝ ∞ (fun y : Model 4 => (F y,Ring.inverse (F y))) z.val :=
    hF.prodMk hi
  have hfun : ContDiffAt ℝ ∞
      (fun p : EndModel × EndModel => actualRankTwoConjugationOperator p.1 p.2)
      (F z.val,Ring.inverse (F z.val)) := actualRankTwoConjugationOperator_contDiff.contDiffAt
  change ContDiffAt ℝ ∞
    ((fun p : EndModel × EndModel => actualRankTwoConjugationOperator p.1 p.2) ∘
      (fun y : Model 4 => (F y,Ring.inverse (F y)))) z.val
  exact hfun.comp z.val hpair

theorem actualEndToOriginalModelField_contDiffAt (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) :
    ContDiffAt ℝ ∞ (actualEndToOriginalModelField E C side) z.val := by
  let F : Model 4 → EndModel := actualOriginalEndRankTwoField E C side
  have hF : ContDiffAt ℝ ∞ F z.val := actualOriginalEndRankTwoField_contDiffAt E C side z hz
  have hi : ContDiffAt ℝ ∞ (fun y : Model 4 => Ring.inverse (F y)) z.val :=
    actualOriginalEndRankTwoField_inverse_contDiffAt E C side z hz
  have hpair : ContDiffAt ℝ ∞ (fun y : Model 4 => (Ring.inverse (F y),F y)) z.val :=
    hi.prodMk hF
  have hfun : ContDiffAt ℝ ∞
      (fun p : EndModel × EndModel => actualRankTwoConjugationOperator p.1 p.2)
      (Ring.inverse (F z.val),F z.val) := actualRankTwoConjugationOperator_contDiff.contDiffAt
  change ContDiffAt ℝ ∞
    ((fun p : EndModel × EndModel => actualRankTwoConjugationOperator p.1 p.2) ∘
      (fun y : Model 4 => (Ring.inverse (F y),F y))) z.val
  exact hfun.comp z.val hpair

theorem actualOriginalToEndModelField_eq (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) (A : AdjointModel) :
    actualOriginalToEndModelField E C side z.val A =
      nativeUnitaryAdjointConjugate (actualOriginalEndRankTwoEquiv E C side z hz) A := by
  unfold actualOriginalToEndModelField
  rw [actualOriginalEndRankTwoField_unit E C side z hz,Ring.inverse_unit]
  exact actualRankTwoConjugationOperator_unitary _ A

theorem actualEndToOriginalModelField_eq (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) (A : AdjointModel) :
    actualEndToOriginalModelField E C side z.val A =
      nativeUnitaryAdjointConjugate (actualOriginalEndRankTwoEquiv E C side z hz).symm A := by
  unfold actualEndToOriginalModelField
  rw [actualOriginalEndRankTwoField_unit E C side z hz,Ring.inverse_unit]
  exact actualRankTwoConjugationOperator_unitary _ A

theorem actualOriginalToEndModelField_physical (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side)
    (T : Fiber E (coverPoint nu C.chart z)) :
    actualOriginalToEndModelField E C side z.val (C.fiberIsometry z T) =
      actualEndAdjointFrame E side (coverPoint nu C.chart z) hz T := by
  rw [actualOriginalToEndModelField_eq E C side z hz,
    actualOriginalFrame_eq_unitaryConjugation]
  change nativeUnitaryAdjointConjugate
    ((C.unitaryFrame z).symm.trans (actualEndUnitaryFrame E side (coverPoint nu C.chart z) hz))
    (nativeUnitaryAdjointConjugate (C.unitaryFrame z) T) = _
  rw [nativeUnitaryAdjointConjugate_trans,nativeUnitaryAdjointConjugate_symm_apply]
  rfl

theorem actualEndToOriginalModelField_left_inverse (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) (A : AdjointModel) :
    actualEndToOriginalModelField E C side z.val
      (actualOriginalToEndModelField E C side z.val A) = A := by
  rw [actualEndToOriginalModelField_eq E C side z hz,
    actualOriginalToEndModelField_eq E C side z hz]
  exact nativeUnitaryAdjointConjugate_symm_apply _ A

theorem actualEndToOriginalModelField_right_inverse (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) (A : AdjointModel) :
    actualOriginalToEndModelField E C side z.val
      (actualEndToOriginalModelField E C side z.val A) = A := by
  rw [actualOriginalToEndModelField_eq E C side z hz,
    actualEndToOriginalModelField_eq E C side z hz]
  exact nativeUnitaryAdjointConjugate_apply_symm _ A

theorem actualEndToOriginalModelField_physical (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side)
    (T : Fiber E (coverPoint nu C.chart z)) :
    actualEndToOriginalModelField E C side z.val
      (actualEndAdjointFrame E side (coverPoint nu C.chart z) hz T) = C.fiberIsometry z T := by
  rw [←actualOriginalToEndModelField_physical E C side z hz T,
    actualEndToOriginalModelField_left_inverse E C side z hz]

theorem actualEndToOriginalModelField_norm (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) (A : AdjointModel) :
    ‖actualEndToOriginalModelField E C side z.val A‖ = ‖A‖ := by
  rw [actualEndToOriginalModelField_eq E C side z hz]
  exact nativeUnitaryAdjointConjugate_norm _ A

theorem actualOriginalToEndModelField_norm (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) (A : AdjointModel) :
    ‖actualOriginalToEndModelField E C side z.val A‖ = ‖A‖ := by
  rw [actualOriginalToEndModelField_eq E C side z hz]
  exact nativeUnitaryAdjointConjugate_norm _ A

#print axioms actualOriginalToEndModelField_contDiffAt
#print axioms actualEndToOriginalModelField_contDiffAt
#print axioms actualEndToOriginalModelField_physical
#print axioms actualEndToOriginalModelField_left_inverse
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndFrameSmooth
