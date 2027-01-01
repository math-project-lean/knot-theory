import KnotHolonomy.ContractRevision20261029.ActualNormalOneFormJetExpansion

set_option synthInstance.maxHeartbeats 1000000

/-! The full reference/LC remainder is a smooth field of bounded linear
maps on the SAME one-form value, across the original whole normal cover.
This does not differentiate the rough unknown and does not discard any
scalar or selfdual row. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalLowerCoefficientOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelCovariantTensor
open NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature NativeNormalCoverHodge
open KnotHolonomy.ContractRevision20261021.ActualNormalTraceHodgeCutoffs
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029.ActualNormalCoulombCoefficients
open KnotHolonomy.ContractRevision20261029.ActualNormalOneFormJetExpansion

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

local instance modelTensorOperatorNormedAddCommGroup :
    NormedAddCommGroup ((ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
      →L[ℝ] AdjointModel) := ContinuousLinearMap.toNormedAddCommGroup

local instance modelTensorOperatorNormedSpace :
    NormedSpace ℝ ((ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
      →L[ℝ] AdjointModel) := ContinuousLinearMap.toNormedSpace

def actualOneFormCoordinateRemainderOperator (g : SmoothMetric (n := 4) (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] W →L[ℝ] W) (d l : Fin 4) (z : Model 4) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) W) →L[ℝ] W :=
  (B z (EuclideanSpace.basisFun (Fin 4) ℝ d)).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) W
        (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l)) -
    ∑ q : Fin 4, christoffel g (0 : Model 4) z q d l •
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) W
        (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ q)

theorem actualOneFormCoordinateRemainderOperator_apply
    (g : SmoothMetric (n := 4) (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] W →L[ℝ] W)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) W)
    (d l : Fin 4) (z : Model 4) :
    actualOneFormCoordinateRemainderOperator g B d l z (T z) =
      actualOneFormCoordinateRemainder g B T z d l := by
  simp [actualOneFormCoordinateRemainderOperator,actualOneFormCoordinateRemainder,
    ContinuousLinearMap.comp_apply]

theorem actualOneFormCoordinateRemainderOperator_contDiffOn
    (g : SmoothMetric (n := 4) (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] W →L[ℝ] W)
    (U : Set (Model 4)) (hB : ContDiffOn ℝ ∞ B U) (d l : Fin 4) :
    ContDiffOn ℝ ∞ (actualOneFormCoordinateRemainderOperator g B d l) U := by
  apply ((hB.clm_apply contDiffOn_const).clm_comp contDiffOn_const).sub
  apply ContDiffOn.sum
  intro q hq
  have hΓ : ContDiffOn ℝ ∞ (fun z => christoffel g (0 : Model 4) z q d l) U := by
    have hh := nativeChristoffel_contDiffOn g (0 : Model 4) q d l
    have hu : ContDiffOn ℝ ∞ (fun z => christoffel g (0 : Model 4) z q d l) univ := by
      simpa only [extChartAt_model_space_eq_id,PartialEquiv.refl_target] using hh
    exact hu.mono (subset_univ U)
  exact hΓ.smul contDiffOn_const

theorem normalFourJetReadout_clm_apply
    (s : Completion.Surface disk) (z₀ z : Model 4)
    (M : Fin 4 → Fin 4 → V →L[ℝ] W) (r : Fin 4) (v : V) :
    normalFourJetReadout S s z₀ z M r v =
      normalFourJetReadout S s z₀ z (fun i j => M i j v) r := by
  refine Fin.cases ?_ (fun r => ?_) r <;>
    simp [normalFourJetReadout,nativeCoefficientMatrixAction,alternatingJetCoefficients]

theorem normalFourJetReadout_contDiffOn
    (hS : S.GeometryConditions) (s : Completion.Surface disk) (z₀ : Model 4)
    (M : Model 4 → Fin 4 → Fin 4 → W)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z => M z i j)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (r : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => normalFourJetReadout S s z₀ z (M z) r)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  let B := nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse S s z₀)
  have hc (k : Fin 6) : ContDiffOn ℝ ∞ (fun z => nativeCoefficientMatrixAction B
      (alternatingJetCoefficients (M z)) k)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
    apply ContDiffOn.sum
    intro l hl
    exact contDiffOn_const.smul ((hM _ _).sub (hM _ _))
  refine Fin.cases ?_ (fun r => ?_) r
  · change ContDiffOn ℝ ∞ (fun z => ∑ i : Fin 4, ∑ j : Fin 4,
      normalFrozenTraceMatrix S s z₀ z i j • M z i j) _
    apply ContDiffOn.sum
    intro i hi
    apply ContDiffOn.sum
    intro j hj
    exact (normalFrozenTraceMatrix_contDiffOn S hS s z₀ i j).smul (hM i j)
  · change ContDiffOn ℝ ∞ (fun z => ∑ k : Fin 6,
      nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z₀) (fourRowLowIndex r) k •
        (nativeCoefficientMatrixAction B (alternatingJetCoefficients (M z)) k +
          ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S s z k l •
            nativeCoefficientMatrixAction B (alternatingJetCoefficients (M z)) l)) _
    apply ContDiffOn.sum
    intro k hk
    apply contDiffOn_const.smul
    apply (hc k).add
    apply ContDiffOn.sum
    intro l hl
    exact (actualNormalCoverHodgeCoefficient_contDiffOn S hS s k l).smul (hc l)

def actualNormalOneFormLowerOperator (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z₀ : Model 4) (r : Fin 4) (z : Model 4) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) →L[ℝ] AdjointModel :=
  actualCoulombTargetSign r • normalFourJetReadout S s z₀ z
    (fun i j => ∑ d : Fin 4, ∑ l : Fin 4,
      (nativeNormalFrozenFrameMatrix S s z₀ d i * nativeNormalFrozenFrameMatrix S s z₀ l j) •
        actualOneFormCoordinateRemainderOperator (actualAtlasCoverSmoothMetric S hS s)
          (referenceCoverCoefficients S hS s) d l z) r

theorem actualNormalOneFormLowerOperator_apply (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z₀ z : Model 4) (r : Fin 4)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) :
    actualNormalOneFormLowerOperator S hS s z₀ r z (T z) =
      actualCoulombTargetSign r • normalFourJetReadout S s z₀ z
        (actualNormalOneFormFrozenRemainder S s z₀ (actualAtlasCoverSmoothMetric S hS s)
          (referenceCoverCoefficients S hS s) T z) r := by
  unfold actualNormalOneFormLowerOperator
  rw [ContinuousLinearMap.smul_apply,normalFourJetReadout_clm_apply]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    actualOneFormCoordinateRemainderOperator_apply]
  rfl

theorem actualNormalOneFormLowerOperator_contDiffOn (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z₀ : Model 4) (r : Fin 4) :
    ContDiffOn ℝ ∞ (actualNormalOneFormLowerOperator S hS s z₀ r)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  let M := fun (z : Model 4) (i j : Fin 4) => ∑ d : Fin 4, ∑ l : Fin 4,
    (nativeNormalFrozenFrameMatrix S s z₀ d i * nativeNormalFrozenFrameMatrix S s z₀ l j) •
      actualOneFormCoordinateRemainderOperator (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s) d l z
  have hM (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => M z i j)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
    apply ContDiffOn.sum
    intro d hd
    apply ContDiffOn.sum
    intro l hl
    exact ContDiffOn.const_smul _ (actualOneFormCoordinateRemainderOperator_contDiffOn
      (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s) _
      (referenceCoverCoefficients_condition S hS s).1 d l)
  exact ContDiffOn.const_smul (actualCoulombTargetSign r)
    (normalFourJetReadout_contDiffOn S hS s z₀ M hM r)

/-- The compact bound is chosen from the actual geometry before every
one-form value. It is therefore usable on a rough local L2 field. -/
theorem actualNormalOneFormLowerOperator_compact_bound (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z₀ : Model 4) (r : Fin 4)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ P,
      ∀ v : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
      ‖actualNormalOneFormLowerOperator S hS s z₀ r z v‖ ≤ C*‖v‖ := by
  obtain ⟨C,hC⟩ := hP.exists_bound_of_continuousOn
    ((actualNormalOneFormLowerOperator_contDiffOn S hS s z₀ r).continuousOn.mono hsub)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hz v
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right ((hC z hz).trans (le_max_left _ _)) (norm_nonneg v))

#print axioms actualOneFormCoordinateRemainderOperator_apply
#print axioms actualOneFormCoordinateRemainderOperator_contDiffOn
#print axioms normalFourJetReadout_clm_apply
#print axioms normalFourJetReadout_contDiffOn
#print axioms actualNormalOneFormLowerOperator_apply
#print axioms actualNormalOneFormLowerOperator_contDiffOn
#print axioms actualNormalOneFormLowerOperator_compact_bound
end KnotHolonomy.ContractRevision20261029.ActualNormalLowerCoefficientOperators
end
