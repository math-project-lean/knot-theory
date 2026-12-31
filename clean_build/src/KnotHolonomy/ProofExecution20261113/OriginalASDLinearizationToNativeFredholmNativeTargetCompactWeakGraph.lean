import KnotHolonomy.FullContracts20261013.ASDSetup

import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm

import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly

import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization

import KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain

import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing

import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay

import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Topology.Constructions

import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness



import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeJets

import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport


import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeSourceH1Read


import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeHigherLocalRellich


import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeTargetCoverRead

noncomputable section







open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 4500000

set_option debug.skipKernelTC false



namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm



universe u v



/-!

Actual constructions for corrected contract r2. The previous contract's

obstruction candidates remain preserved in temp/LAST_LOCAL_CANDIDATE.lean.

The required public ASD theorem is still under construction.

-/



































































































































































































set_option maxHeartbeats 500000



























































































section ActualOriginalTargetScalarHigherMatrixReads

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
variable (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (j : ℕ) (hj : j+1 ≤ k-1) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (IY : Y ≃L[ℝ] TY)

local notation "InputCore" => actualOriginalTargetCore S k
local notation "HigherFiber" => ContinuousMultilinearMap ℝ
  (fun _ : Fin (CovariantSobolev.tensorRank 0 j) => Model 4) ASDAdjoint.AdjointModel
local notation "CoverMeasure" => Measure.restrict
  (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L

def actualOriginalTargetScalarHigherCoverMatrixRead (beta : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4) :
    Y →L[ℝ] Lp FullCoverMatrix 2 CoverMeasure := by
  let _ : NormedAddCommGroup HigherFiber := ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ HigherFiber := ContinuousMultilinearMap.normedSpace
  exact (((LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear).comp
    (actualFixedTensorEvaluation (CovariantSobolev.tensorRank 0 j)
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a)))).compLpL 2 CoverMeasure).comp
      (actualOriginalTargetScalarAllOrderSelectedCoverLinear S k TY hTY hGeom hP ⟨j,by omega⟩ s L hL hLU Y IY)

theorem actual_original_target_scalar_higher_cover_matrix_read_coeff_ae
    (beta : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4) (c : InputCore →₀ ℝ) :
    (fun z => actualOriginalTargetScalarHigherCoverMatrixRead S k TY hTY hGeom hP j hj s L hL hLU Y IY beta
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) z) =ᵐ[CoverMeasure]
      fun z => originalAdjointMatrixReadLinear
        (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 0 j)
          (actualOriginalCoreCoefficientHigherChartTensor S 0 (k-1) hGeom hP j s (actualOriginalTargetScalarCoefficientMap S k c)).val
          (actualOriginalCoreCoefficientHigherChartTensor S 0 (k-1) hGeom hP j s (actualOriginalTargetScalarCoefficientMap S k c)).property z
          (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) := by
  let _ : NormedAddCommGroup HigherFiber := ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ HigherFiber := ContinuousMultilinearMap.normedSpace
  let P := (LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear).comp
    (actualFixedTensorEvaluation (CovariantSobolev.tensorRank 0 j)
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a)))
  apply (P.coeFn_compLpL
    (actualOriginalTargetScalarAllOrderSelectedCoverLinear S k TY hTY hGeom hP ⟨j,by omega⟩ s L hL hLU Y IY
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c))).trans
  filter_upwards [actual_original_target_scalar_all_order_selected_cover_linear_coeff_value
    S k TY hTY hGeom hP ⟨j,by omega⟩ s L hL hLU Y IY c] with z hz
  rw [hz]
  rfl

def actualOriginalTargetScalarHigherCoverMatrixDerivativeRead
    (beta : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4) (i : Fin 4) :
    Y →L[ℝ] Lp FullCoverMatrix 2 CoverMeasure :=
  ((LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear).compLpL 2 CoverMeasure).comp
    (actualOriginalTargetScalarHigherCoverDerivativeLinear S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i)

theorem actual_original_target_scalar_higher_cover_matrix_derivative_read_coeff_ae
    (beta : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4) (i : Fin 4) (c : InputCore →₀ ℝ) :
    (fun z => actualOriginalTargetScalarHigherCoverMatrixDerivativeRead S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) z) =ᵐ[CoverMeasure]
      fun z => originalAdjointMatrixReadLinear (fderiv ℝ
        (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 0 j)
          (actualOriginalCoreCoefficientHigherChartTensor S 0 (k-1) hGeom hP j s (actualOriginalTargetScalarCoefficientMap S k c)).val
          (actualOriginalCoreCoefficientHigherChartTensor S 0 (k-1) hGeom hP j s (actualOriginalTargetScalarCoefficientMap S k c)).property w
          (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  apply ((LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear).coeFn_compLpL
    (actualOriginalTargetScalarHigherCoverDerivativeLinear S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c))).trans
  filter_upwards [actual_original_target_scalar_higher_cover_derivative_linear_coeff_value
    S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i c] with z hz
  rw [hz]
  rfl

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_SCALAR_HIGHER_COVER_MATRIX_VALUE_AND_DERIVATIVE_CLM_SAME_COEFFICIENT_VALUES_END"
#print axioms actualOriginalTargetScalarHigherCoverMatrixRead
#print axioms actual_original_target_scalar_higher_cover_matrix_read_coeff_ae
#print axioms actualOriginalTargetScalarHigherCoverMatrixDerivativeRead
#print axioms actual_original_target_scalar_higher_cover_matrix_derivative_read_coeff_ae

end ActualOriginalTargetScalarHigherMatrixReads





section ActualOriginalTargetTwoFormHigherMatrixReads

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
variable (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (j : ℕ) (hj : j+1 ≤ k-1) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (IY : Y ≃L[ℝ] TY)

local notation "InputCore" => actualOriginalTargetCore S k
local notation "HigherFiber" => ContinuousMultilinearMap ℝ
  (fun _ : Fin (CovariantSobolev.tensorRank 2 j) => Model 4) ASDAdjoint.AdjointModel
local notation "CoverMeasure" => Measure.restrict
  (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L

def actualOriginalTargetTwoFormHigherCoverMatrixRead (beta : Fin (CovariantSobolev.tensorRank 2 j) → Fin 4) :
    Y →L[ℝ] Lp FullCoverMatrix 2 CoverMeasure := by
  let _ : NormedAddCommGroup HigherFiber := ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ HigherFiber := ContinuousMultilinearMap.normedSpace
  exact (((LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear).comp
    (actualFixedTensorEvaluation (CovariantSobolev.tensorRank 2 j)
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a)))).compLpL 2 CoverMeasure).comp
      (actualOriginalTargetTwoFormAllOrderSelectedCoverLinear S k TY hTY hGeom hP ⟨j,by omega⟩ s L hL hLU Y IY)

theorem actual_original_target_two_form_higher_cover_matrix_read_coeff_ae
    (beta : Fin (CovariantSobolev.tensorRank 2 j) → Fin 4) (c : InputCore →₀ ℝ) :
    (fun z => actualOriginalTargetTwoFormHigherCoverMatrixRead S k TY hTY hGeom hP j hj s L hL hLU Y IY beta
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) z) =ᵐ[CoverMeasure]
      fun z => originalAdjointMatrixReadLinear
        (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 2 j)
          (actualOriginalCoreCoefficientHigherChartTensor S 2 (k-1) hGeom hP j s (actualOriginalTargetTwoFormCoefficientMap S k c)).val
          (actualOriginalCoreCoefficientHigherChartTensor S 2 (k-1) hGeom hP j s (actualOriginalTargetTwoFormCoefficientMap S k c)).property z
          (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) := by
  let _ : NormedAddCommGroup HigherFiber := ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ HigherFiber := ContinuousMultilinearMap.normedSpace
  let P := (LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear).comp
    (actualFixedTensorEvaluation (CovariantSobolev.tensorRank 2 j)
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a)))
  apply (P.coeFn_compLpL
    (actualOriginalTargetTwoFormAllOrderSelectedCoverLinear S k TY hTY hGeom hP ⟨j,by omega⟩ s L hL hLU Y IY
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c))).trans
  filter_upwards [actual_original_target_two_form_all_order_selected_cover_linear_coeff_value
    S k TY hTY hGeom hP ⟨j,by omega⟩ s L hL hLU Y IY c] with z hz
  rw [hz]
  rfl

def actualOriginalTargetTwoFormHigherCoverMatrixDerivativeRead
    (beta : Fin (CovariantSobolev.tensorRank 2 j) → Fin 4) (i : Fin 4) :
    Y →L[ℝ] Lp FullCoverMatrix 2 CoverMeasure :=
  ((LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear).compLpL 2 CoverMeasure).comp
    (actualOriginalTargetTwoFormHigherCoverDerivativeLinear S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i)

theorem actual_original_target_two_form_higher_cover_matrix_derivative_read_coeff_ae
    (beta : Fin (CovariantSobolev.tensorRank 2 j) → Fin 4) (i : Fin 4) (c : InputCore →₀ ℝ) :
    (fun z => actualOriginalTargetTwoFormHigherCoverMatrixDerivativeRead S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) z) =ᵐ[CoverMeasure]
      fun z => originalAdjointMatrixReadLinear (fderiv ℝ
        (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 2 j)
          (actualOriginalCoreCoefficientHigherChartTensor S 2 (k-1) hGeom hP j s (actualOriginalTargetTwoFormCoefficientMap S k c)).val
          (actualOriginalCoreCoefficientHigherChartTensor S 2 (k-1) hGeom hP j s (actualOriginalTargetTwoFormCoefficientMap S k c)).property w
          (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  apply ((LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear).coeFn_compLpL
    (actualOriginalTargetTwoFormHigherCoverDerivativeLinear S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c))).trans
  filter_upwards [actual_original_target_two_form_higher_cover_derivative_linear_coeff_value
    S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i c] with z hz
  rw [hz]
  rfl

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_TWO_FORM_HIGHER_COVER_MATRIX_VALUE_AND_DERIVATIVE_CLM_SAME_COEFFICIENT_VALUES_END"
#print axioms actualOriginalTargetTwoFormHigherCoverMatrixRead
#print axioms actual_original_target_two_form_higher_cover_matrix_read_coeff_ae
#print axioms actualOriginalTargetTwoFormHigherCoverMatrixDerivativeRead
#print axioms actual_original_target_two_form_higher_cover_matrix_derivative_read_coeff_ae

end ActualOriginalTargetTwoFormHigherMatrixReads






section ActualOriginalTargetScalarHigherLocalCutoffCompactWeakGraph

open KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_target_scalar_higher_local_cutoff_compact_weak_graph
    (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
    (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
    (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (j : ℕ) (hj : j+1 ≤ k-1) (s : Completion.Surface d)
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (IY : Y ≃L[ℝ] TY)
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchiL : tsupport chi ⊆ L)
    (beta : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4) :
    ∃ Jc : Y →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)),
    ∃ Dc : Fin 4 → Y →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)),
      IsCompactOperator (Jc : Y → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) ∧
      (∀ x, (Jc x,fun i => Dc i x) ∈
        weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ)) ∧
      ∀ c : actualOriginalTargetCore S k →₀ ℝ,
        let theta := fun z => originalAdjointMatrixReadLinear
          (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 0 j)
            (actualOriginalCoreCoefficientHigherChartTensor S 0 (k-1) hGeom hP j s (actualOriginalTargetScalarCoefficientMap S k c)).val
            (actualOriginalCoreCoefficientHigherChartTensor S 0 (k-1) hGeom hP j s (actualOriginalTargetScalarCoefficientMap S k c)).property z
            (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a)))
        (fun z => Jc (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) z) =ᵐ[volume]
          (fun z => chi z • theta z) ∧
        ∀ i, (fun z => Dc i (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) z) =ᵐ[volume]
          fun z => fderiv ℝ (fun w => chi w • theta w) z
            (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 0 j) => Model 4)
        ASDAdjoint.AdjointModel) := ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 0 j) => Model 4)
        ASDAdjoint.AdjointModel) := ContinuousMultilinearMap.normedSpace
  let InputCore := actualOriginalTargetCore S k
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let J := actualOriginalTargetScalarHigherCoverMatrixRead S k TY hTY hGeom hP j hj s L hL hLU Y IY beta
  let D := fun i => actualOriginalTargetScalarHigherCoverMatrixDerivativeRead S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i
  let V := actualOriginalCoverDensityToVolume (F := FullCoverMatrix) S hGeom s L hL
  let Jv := V.comp J
  let Dv := fun i => V.comp (D i)
  let T := (actualOriginalCoreCoefficientHigherChartTensor S 0 (k-1) hGeom hP j s).comp
    (actualOriginalTargetScalarCoefficientMap S k)
  let f := fun (c : InputCore →₀ ℝ) z => originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
    (CovariantSobolev.tensorRank 0 j) (T c).val (T c).property z
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))
  let A := LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear
  let theta := fun (c : InputCore →₀ ℝ) z => A (f c z)
  have hf (c : InputCore →₀ ℝ) : ContDiffOn ℝ ∞ (f c) U :=
    (actualFixedTensorEvaluation (CovariantSobolev.tensorRank 0 j)
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))).contDiff.comp_contDiffOn
      (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s)
        (CovariantSobolev.tensorRank 0 j) (T c).val (T c).property)
  have htheta (c : InputCore →₀ ℝ) : ContDiffOn ℝ ∞ (theta c) U := A.contDiff.comp_contDiffOn (hf c)
  have hdiff (c : InputCore →₀ ℝ) (z : Model 4) (hz : z ∈ U) (i : Fin 4) :
      A (fderiv ℝ (f c) z (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
        fderiv ℝ (theta c) z (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    have hd := ((hf c).contDiffAt
      ((ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart).mem_nhds hz)).differentiableAt
      (by simp)
    exact (congrArg (fun B => B (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (A.hasFDerivAt.comp z hd.hasFDerivAt).fderiv).symm
  apply actual_dense_local_cutoff_compact_weak_graph_reads
    (actualOriginalTargetCoefficientMap S k TY hTY Y IY)
    (actual_original_target_coefficient_denseRange S k TY hTY Y IY)
    U L (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
    hL hLU chi hchi hchiL Jv Dv theta htheta
  · intro c
    apply (actual_original_cover_density_to_volume_value S hGeom s L hL
      (J (actualOriginalTargetCoefficientMap S k TY hTY Y IY c))).trans
    exact (actual_original_cover_density_base_absolutelyContinuous S hGeom s L hL).ae_eq
      (actual_original_target_scalar_higher_cover_matrix_read_coeff_ae
        S k TY hTY hGeom hP j hj s L hL hLU Y IY beta c)
  · intro c i
    apply (actual_original_cover_density_to_volume_value S hGeom s L hL
      (D i (actualOriginalTargetCoefficientMap S k TY hTY Y IY c))).trans
    have ha := (actual_original_cover_density_base_absolutelyContinuous S hGeom s L hL).ae_eq
      (actual_original_target_scalar_higher_cover_matrix_derivative_read_coeff_ae
        S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i c)
    filter_upwards [ha,ae_restrict_mem hL.isClosed.measurableSet] with z hz hzL
    exact hz.trans (hdiff c z (hLU hzL) i)

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_SCALAR_ALL_LOWER_NATIVE_JET_CUTOFF_COMPACT_READS_IN_SAME_CLOSED_WEAK_GRAPH_END"
#print axioms actual_original_target_scalar_higher_local_cutoff_compact_weak_graph

end ActualOriginalTargetScalarHigherLocalCutoffCompactWeakGraph





section ActualOriginalTargetTwoFormHigherLocalCutoffCompactWeakGraph

open KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_target_two_form_higher_local_cutoff_compact_weak_graph
    (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
    (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
    (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (j : ℕ) (hj : j+1 ≤ k-1) (s : Completion.Surface d)
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (IY : Y ≃L[ℝ] TY)
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchiL : tsupport chi ⊆ L)
    (beta : Fin (CovariantSobolev.tensorRank 2 j) → Fin 4) :
    ∃ Jc : Y →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)),
    ∃ Dc : Fin 4 → Y →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)),
      IsCompactOperator (Jc : Y → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) ∧
      (∀ x, (Jc x,fun i => Dc i x) ∈
        weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ)) ∧
      ∀ c : actualOriginalTargetCore S k →₀ ℝ,
        let theta := fun z => originalAdjointMatrixReadLinear
          (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 2 j)
            (actualOriginalCoreCoefficientHigherChartTensor S 2 (k-1) hGeom hP j s (actualOriginalTargetTwoFormCoefficientMap S k c)).val
            (actualOriginalCoreCoefficientHigherChartTensor S 2 (k-1) hGeom hP j s (actualOriginalTargetTwoFormCoefficientMap S k c)).property z
            (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a)))
        (fun z => Jc (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) z) =ᵐ[volume]
          (fun z => chi z • theta z) ∧
        ∀ i, (fun z => Dc i (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) z) =ᵐ[volume]
          fun z => fderiv ℝ (fun w => chi w • theta w) z
            (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 2 j) => Model 4)
        ASDAdjoint.AdjointModel) := ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 2 j) => Model 4)
        ASDAdjoint.AdjointModel) := ContinuousMultilinearMap.normedSpace
  let InputCore := actualOriginalTargetCore S k
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let J := actualOriginalTargetTwoFormHigherCoverMatrixRead S k TY hTY hGeom hP j hj s L hL hLU Y IY beta
  let D := fun i => actualOriginalTargetTwoFormHigherCoverMatrixDerivativeRead S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i
  let V := actualOriginalCoverDensityToVolume (F := FullCoverMatrix) S hGeom s L hL
  let Jv := V.comp J
  let Dv := fun i => V.comp (D i)
  let T := (actualOriginalCoreCoefficientHigherChartTensor S 2 (k-1) hGeom hP j s).comp
    (actualOriginalTargetTwoFormCoefficientMap S k)
  let f := fun (c : InputCore →₀ ℝ) z => originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
    (CovariantSobolev.tensorRank 2 j) (T c).val (T c).property z
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))
  let A := LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear
  let theta := fun (c : InputCore →₀ ℝ) z => A (f c z)
  have hf (c : InputCore →₀ ℝ) : ContDiffOn ℝ ∞ (f c) U :=
    (actualFixedTensorEvaluation (CovariantSobolev.tensorRank 2 j)
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))).contDiff.comp_contDiffOn
      (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s)
        (CovariantSobolev.tensorRank 2 j) (T c).val (T c).property)
  have htheta (c : InputCore →₀ ℝ) : ContDiffOn ℝ ∞ (theta c) U := A.contDiff.comp_contDiffOn (hf c)
  have hdiff (c : InputCore →₀ ℝ) (z : Model 4) (hz : z ∈ U) (i : Fin 4) :
      A (fderiv ℝ (f c) z (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
        fderiv ℝ (theta c) z (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    have hd := ((hf c).contDiffAt
      ((ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart).mem_nhds hz)).differentiableAt
      (by simp)
    exact (congrArg (fun B => B (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (A.hasFDerivAt.comp z hd.hasFDerivAt).fderiv).symm
  apply actual_dense_local_cutoff_compact_weak_graph_reads
    (actualOriginalTargetCoefficientMap S k TY hTY Y IY)
    (actual_original_target_coefficient_denseRange S k TY hTY Y IY)
    U L (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
    hL hLU chi hchi hchiL Jv Dv theta htheta
  · intro c
    apply (actual_original_cover_density_to_volume_value S hGeom s L hL
      (J (actualOriginalTargetCoefficientMap S k TY hTY Y IY c))).trans
    exact (actual_original_cover_density_base_absolutelyContinuous S hGeom s L hL).ae_eq
      (actual_original_target_two_form_higher_cover_matrix_read_coeff_ae
        S k TY hTY hGeom hP j hj s L hL hLU Y IY beta c)
  · intro c i
    apply (actual_original_cover_density_to_volume_value S hGeom s L hL
      (D i (actualOriginalTargetCoefficientMap S k TY hTY Y IY c))).trans
    have ha := (actual_original_cover_density_base_absolutelyContinuous S hGeom s L hL).ae_eq
      (actual_original_target_two_form_higher_cover_matrix_derivative_read_coeff_ae
        S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i c)
    filter_upwards [ha,ae_restrict_mem hL.isClosed.measurableSet] with z hz hzL
    exact hz.trans (hdiff c z (hLU hzL) i)

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_TWO_FORM_ALL_LOWER_NATIVE_JET_CUTOFF_COMPACT_READS_IN_SAME_CLOSED_WEAK_GRAPH_END"
#print axioms actual_original_target_two_form_higher_local_cutoff_compact_weak_graph

end ActualOriginalTargetTwoFormHigherLocalCutoffCompactWeakGraph







section ActualOriginalTargetScalarHigherCutoffWeakH1Data

open KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
variable (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (j : ℕ) (hj : j+1 ≤ k-1) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (IY : Y ≃L[ℝ] TY)
variable (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchiL : tsupport chi ⊆ L)
variable (beta : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4)

local notation "Reads" => actual_original_target_scalar_higher_local_cutoff_compact_weak_graph
  S k TY hTY hGeom hP j hj s L hL hLU Y IY chi hchi hchiL beta

def actualOriginalTargetScalarHigherCompactMatrixRead :
    Y →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)) := (Reads).choose

def actualOriginalTargetScalarHigherCompactMatrixDerivativeRead :
    Fin 4 → Y →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)) := (Reads).choose_spec.choose

local notation "Jc" => actualOriginalTargetScalarHigherCompactMatrixRead
  S k TY hTY hGeom hP j hj s L hL hLU Y IY chi hchi hchiL beta
local notation "Dc" => actualOriginalTargetScalarHigherCompactMatrixDerivativeRead
  S k TY hTY hGeom hP j hj s L hL hLU Y IY chi hchi hchiL beta

theorem actual_original_target_scalar_higher_compact_matrix_read_isCompactOperator :
    IsCompactOperator (Jc : Y → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) :=
  (Reads).choose_spec.choose_spec.1

theorem actual_original_target_scalar_higher_compact_reads_mem_weakGraph (x : Y) :
    (Jc x,fun i => Dc i x) ∈
      weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ) :=
  (Reads).choose_spec.choose_spec.2.1 x

def actualOriginalTargetScalarHigherCutoffWeakH1Read :
    Y →L[ℝ] WeakH1 (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ) :=
  ((Jc).prod (ContinuousLinearMap.pi fun i => Dc i)).codRestrict
    ((weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ)).toSubmodule.restrictScalars ℝ)
    (fun x => actual_original_target_scalar_higher_compact_reads_mem_weakGraph
      S k TY hTY hGeom hP j hj s L hL hLU Y IY chi hchi hchiL beta x)

local notation "W" => actualOriginalTargetScalarHigherCutoffWeakH1Read
  S k TY hTY hGeom hP j hj s L hL hLU Y IY chi hchi hchiL beta

theorem actual_original_target_scalar_higher_cutoff_weak_h1_read_value (x : Y) :
    value (EuclideanSpace.basisFun (Fin 4) ℝ) (W x) = Jc x := rfl

theorem actual_original_target_scalar_higher_cutoff_weak_h1_read_derivative (i : Fin 4) (x : Y) :
    derivative (EuclideanSpace.basisFun (Fin 4) ℝ) i (W x) = Dc i x := rfl

theorem actual_original_target_scalar_higher_cutoff_weak_h1_read_coeff_values
    (c : actualOriginalTargetCore S k →₀ ℝ) :
    let theta := fun z => originalAdjointMatrixReadLinear
      (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 0 j)
        (actualOriginalCoreCoefficientHigherChartTensor S 0 (k-1) hGeom hP j s (actualOriginalTargetScalarCoefficientMap S k c)).val
        (actualOriginalCoreCoefficientHigherChartTensor S 0 (k-1) hGeom hP j s (actualOriginalTargetScalarCoefficientMap S k c)).property z
        (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a)))
    (fun z => value (EuclideanSpace.basisFun (Fin 4) ℝ)
      (W (actualOriginalTargetCoefficientMap S k TY hTY Y IY c)) z) =ᵐ[volume]
        (fun z => chi z • theta z) ∧
    ∀ i, (fun z => derivative (EuclideanSpace.basisFun (Fin 4) ℝ) i
      (W (actualOriginalTargetCoefficientMap S k TY hTY Y IY c)) z) =ᵐ[volume]
        fun z => fderiv ℝ (fun w => chi w • theta w) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) :=
  (Reads).choose_spec.choose_spec.2.2 c

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_SCALAR_ALL_LOWER_JET_CUTOFF_COMPLETE_WEAK_H1_DATA_SAME_VALUES_AND_COMPACT_VALUE_END"
#print axioms actualOriginalTargetScalarHigherCompactMatrixRead
#print axioms actualOriginalTargetScalarHigherCompactMatrixDerivativeRead
#print axioms actual_original_target_scalar_higher_compact_matrix_read_isCompactOperator
#print axioms actual_original_target_scalar_higher_compact_reads_mem_weakGraph
#print axioms actualOriginalTargetScalarHigherCutoffWeakH1Read
#print axioms actual_original_target_scalar_higher_cutoff_weak_h1_read_value
#print axioms actual_original_target_scalar_higher_cutoff_weak_h1_read_derivative
#print axioms actual_original_target_scalar_higher_cutoff_weak_h1_read_coeff_values

end ActualOriginalTargetScalarHigherCutoffWeakH1Data





section ActualOriginalTargetTwoFormHigherCutoffWeakH1Data

open KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
variable (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (j : ℕ) (hj : j+1 ≤ k-1) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (IY : Y ≃L[ℝ] TY)
variable (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchiL : tsupport chi ⊆ L)
variable (beta : Fin (CovariantSobolev.tensorRank 2 j) → Fin 4)

local notation "Reads" => actual_original_target_two_form_higher_local_cutoff_compact_weak_graph
  S k TY hTY hGeom hP j hj s L hL hLU Y IY chi hchi hchiL beta

def actualOriginalTargetTwoFormHigherCompactMatrixRead :
    Y →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)) := (Reads).choose

def actualOriginalTargetTwoFormHigherCompactMatrixDerivativeRead :
    Fin 4 → Y →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)) := (Reads).choose_spec.choose

local notation "Jc" => actualOriginalTargetTwoFormHigherCompactMatrixRead
  S k TY hTY hGeom hP j hj s L hL hLU Y IY chi hchi hchiL beta
local notation "Dc" => actualOriginalTargetTwoFormHigherCompactMatrixDerivativeRead
  S k TY hTY hGeom hP j hj s L hL hLU Y IY chi hchi hchiL beta

theorem actual_original_target_two_form_higher_compact_matrix_read_isCompactOperator :
    IsCompactOperator (Jc : Y → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) :=
  (Reads).choose_spec.choose_spec.1

theorem actual_original_target_two_form_higher_compact_reads_mem_weakGraph (x : Y) :
    (Jc x,fun i => Dc i x) ∈
      weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ) :=
  (Reads).choose_spec.choose_spec.2.1 x

def actualOriginalTargetTwoFormHigherCutoffWeakH1Read :
    Y →L[ℝ] WeakH1 (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ) :=
  ((Jc).prod (ContinuousLinearMap.pi fun i => Dc i)).codRestrict
    ((weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ)).toSubmodule.restrictScalars ℝ)
    (fun x => actual_original_target_two_form_higher_compact_reads_mem_weakGraph
      S k TY hTY hGeom hP j hj s L hL hLU Y IY chi hchi hchiL beta x)

local notation "W" => actualOriginalTargetTwoFormHigherCutoffWeakH1Read
  S k TY hTY hGeom hP j hj s L hL hLU Y IY chi hchi hchiL beta

theorem actual_original_target_two_form_higher_cutoff_weak_h1_read_value (x : Y) :
    value (EuclideanSpace.basisFun (Fin 4) ℝ) (W x) = Jc x := rfl

theorem actual_original_target_two_form_higher_cutoff_weak_h1_read_derivative (i : Fin 4) (x : Y) :
    derivative (EuclideanSpace.basisFun (Fin 4) ℝ) i (W x) = Dc i x := rfl

theorem actual_original_target_two_form_higher_cutoff_weak_h1_read_coeff_values
    (c : actualOriginalTargetCore S k →₀ ℝ) :
    let theta := fun z => originalAdjointMatrixReadLinear
      (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 2 j)
        (actualOriginalCoreCoefficientHigherChartTensor S 2 (k-1) hGeom hP j s (actualOriginalTargetTwoFormCoefficientMap S k c)).val
        (actualOriginalCoreCoefficientHigherChartTensor S 2 (k-1) hGeom hP j s (actualOriginalTargetTwoFormCoefficientMap S k c)).property z
        (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a)))
    (fun z => value (EuclideanSpace.basisFun (Fin 4) ℝ)
      (W (actualOriginalTargetCoefficientMap S k TY hTY Y IY c)) z) =ᵐ[volume]
        (fun z => chi z • theta z) ∧
    ∀ i, (fun z => derivative (EuclideanSpace.basisFun (Fin 4) ℝ) i
      (W (actualOriginalTargetCoefficientMap S k TY hTY Y IY c)) z) =ᵐ[volume]
        fun z => fderiv ℝ (fun w => chi w • theta w) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) :=
  (Reads).choose_spec.choose_spec.2.2 c

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_TWO_FORM_ALL_LOWER_JET_CUTOFF_COMPLETE_WEAK_H1_DATA_SAME_VALUES_AND_COMPACT_VALUE_END"
#print axioms actualOriginalTargetTwoFormHigherCompactMatrixRead
#print axioms actualOriginalTargetTwoFormHigherCompactMatrixDerivativeRead
#print axioms actual_original_target_two_form_higher_compact_matrix_read_isCompactOperator
#print axioms actual_original_target_two_form_higher_compact_reads_mem_weakGraph
#print axioms actualOriginalTargetTwoFormHigherCutoffWeakH1Read
#print axioms actual_original_target_two_form_higher_cutoff_weak_h1_read_value
#print axioms actual_original_target_two_form_higher_cutoff_weak_h1_read_derivative
#print axioms actual_original_target_two_form_higher_cutoff_weak_h1_read_coeff_values

end ActualOriginalTargetTwoFormHigherCutoffWeakH1Data






section ActualOriginalTargetScalarLowerJetFiniteCompactRead

open KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

abbrev actualOriginalTargetScalarLowerJetReadIndex (k : ℕ) : Type :=
  Σ j : Fin (k-1), Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
variable (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (IY : Y ≃L[ℝ] TY)
variable (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchiL : tsupport chi ⊆ L)

local notation "Index" => actualOriginalTargetScalarLowerJetReadIndex k

def actualOriginalTargetScalarAllLowerJetCompactRead :
    Y →L[ℝ] (Index → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) := by
  let _ : Fintype Index := inferInstanceAs (Fintype (Σ j : Fin (k-1),
    Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4))
  exact ContinuousLinearMap.pi fun t => actualOriginalTargetScalarHigherCompactMatrixRead
    S k TY hTY hGeom hP t.1.val (Nat.succ_le_iff.mpr t.1.isLt) s L hL hLU Y IY chi hchi hchiL t.2

theorem actual_original_target_scalar_all_lower_jet_read_isCompactOperator :
    IsCompactOperator (actualOriginalTargetScalarAllLowerJetCompactRead
      S k TY hTY hGeom hP s L hL hLU Y IY chi hchi hchiL :
        Y → Index → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) := by
  let _ : Fintype Index := inferInstanceAs (Fintype (Σ j : Fin (k-1),
    Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4))
  apply actual_finite_pi_compact_operator
  intro t
  exact actual_original_target_scalar_higher_compact_matrix_read_isCompactOperator
    S k TY hTY hGeom hP t.1.val (Nat.succ_le_iff.mpr t.1.isLt) s L hL hLU Y IY chi hchi hchiL t.2

def actualOriginalTargetScalarAllLowerJetWeakH1Read :
    Y →L[ℝ] (Index → WeakH1 (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ)) := by
  let _ : Fintype Index := inferInstanceAs (Fintype (Σ j : Fin (k-1),
    Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4))
  exact ContinuousLinearMap.pi fun t => actualOriginalTargetScalarHigherCutoffWeakH1Read
    S k TY hTY hGeom hP t.1.val (Nat.succ_le_iff.mpr t.1.isLt) s L hL hLU Y IY chi hchi hchiL t.2

theorem actual_original_target_scalar_all_lower_jet_weak_h1_value (x : Y) (t : Index) :
    value (EuclideanSpace.basisFun (Fin 4) ℝ)
      (actualOriginalTargetScalarAllLowerJetWeakH1Read S k TY hTY hGeom hP s L hL hLU Y IY chi hchi hchiL x t) =
    actualOriginalTargetScalarAllLowerJetCompactRead S k TY hTY hGeom hP s L hL hLU Y IY chi hchi hchiL x t := rfl

theorem actual_original_target_scalar_all_lower_jet_compact_read_component (x : Y) (t : Index) :
    actualOriginalTargetScalarAllLowerJetCompactRead S k TY hTY hGeom hP s L hL hLU Y IY chi hchi hchiL x t =
      actualOriginalTargetScalarHigherCompactMatrixRead S k TY hTY hGeom hP t.1.val
        (Nat.succ_le_iff.mpr t.1.isLt) s L hL hLU Y IY chi hchi hchiL t.2 x := rfl

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_SCALAR_ALL_LOWER_JET_FINITE_COMPONENTS_SIMULTANEOUS_COMPACT_L2_AND_WEAK_H1_READS_END"
#print axioms actualOriginalTargetScalarLowerJetReadIndex
#print axioms actualOriginalTargetScalarAllLowerJetCompactRead
#print axioms actual_original_target_scalar_all_lower_jet_read_isCompactOperator
#print axioms actualOriginalTargetScalarAllLowerJetWeakH1Read
#print axioms actual_original_target_scalar_all_lower_jet_weak_h1_value
#print axioms actual_original_target_scalar_all_lower_jet_compact_read_component

end ActualOriginalTargetScalarLowerJetFiniteCompactRead





section ActualOriginalTargetTwoFormLowerJetFiniteCompactRead

open KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

abbrev actualOriginalTargetTwoFormLowerJetReadIndex (k : ℕ) : Type :=
  Σ j : Fin (k-1), Fin (CovariantSobolev.tensorRank 2 j.val) → Fin 4

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
variable (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (IY : Y ≃L[ℝ] TY)
variable (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchiL : tsupport chi ⊆ L)

local notation "Index" => actualOriginalTargetTwoFormLowerJetReadIndex k

def actualOriginalTargetTwoFormAllLowerJetCompactRead :
    Y →L[ℝ] (Index → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) := by
  let _ : Fintype Index := inferInstanceAs (Fintype (Σ j : Fin (k-1),
    Fin (CovariantSobolev.tensorRank 2 j.val) → Fin 4))
  exact ContinuousLinearMap.pi fun t => actualOriginalTargetTwoFormHigherCompactMatrixRead
    S k TY hTY hGeom hP t.1.val (Nat.succ_le_iff.mpr t.1.isLt) s L hL hLU Y IY chi hchi hchiL t.2

theorem actual_original_target_two_form_all_lower_jet_read_isCompactOperator :
    IsCompactOperator (actualOriginalTargetTwoFormAllLowerJetCompactRead
      S k TY hTY hGeom hP s L hL hLU Y IY chi hchi hchiL :
        Y → Index → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) := by
  let _ : Fintype Index := inferInstanceAs (Fintype (Σ j : Fin (k-1),
    Fin (CovariantSobolev.tensorRank 2 j.val) → Fin 4))
  apply actual_finite_pi_compact_operator
  intro t
  exact actual_original_target_two_form_higher_compact_matrix_read_isCompactOperator
    S k TY hTY hGeom hP t.1.val (Nat.succ_le_iff.mpr t.1.isLt) s L hL hLU Y IY chi hchi hchiL t.2

def actualOriginalTargetTwoFormAllLowerJetWeakH1Read :
    Y →L[ℝ] (Index → WeakH1 (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ)) := by
  let _ : Fintype Index := inferInstanceAs (Fintype (Σ j : Fin (k-1),
    Fin (CovariantSobolev.tensorRank 2 j.val) → Fin 4))
  exact ContinuousLinearMap.pi fun t => actualOriginalTargetTwoFormHigherCutoffWeakH1Read
    S k TY hTY hGeom hP t.1.val (Nat.succ_le_iff.mpr t.1.isLt) s L hL hLU Y IY chi hchi hchiL t.2

theorem actual_original_target_two_form_all_lower_jet_weak_h1_value (x : Y) (t : Index) :
    value (EuclideanSpace.basisFun (Fin 4) ℝ)
      (actualOriginalTargetTwoFormAllLowerJetWeakH1Read S k TY hTY hGeom hP s L hL hLU Y IY chi hchi hchiL x t) =
    actualOriginalTargetTwoFormAllLowerJetCompactRead S k TY hTY hGeom hP s L hL hLU Y IY chi hchi hchiL x t := rfl

theorem actual_original_target_two_form_all_lower_jet_compact_read_component (x : Y) (t : Index) :
    actualOriginalTargetTwoFormAllLowerJetCompactRead S k TY hTY hGeom hP s L hL hLU Y IY chi hchi hchiL x t =
      actualOriginalTargetTwoFormHigherCompactMatrixRead S k TY hTY hGeom hP t.1.val
        (Nat.succ_le_iff.mpr t.1.isLt) s L hL hLU Y IY chi hchi hchiL t.2 x := rfl

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_TWO_FORM_ALL_LOWER_JET_FINITE_COMPONENTS_SIMULTANEOUS_COMPACT_L2_AND_WEAK_H1_READS_END"
#print axioms actualOriginalTargetTwoFormLowerJetReadIndex
#print axioms actualOriginalTargetTwoFormAllLowerJetCompactRead
#print axioms actual_original_target_two_form_all_lower_jet_read_isCompactOperator
#print axioms actualOriginalTargetTwoFormAllLowerJetWeakH1Read
#print axioms actual_original_target_two_form_all_lower_jet_weak_h1_value
#print axioms actual_original_target_two_form_all_lower_jet_compact_read_component

end ActualOriginalTargetTwoFormLowerJetFiniteCompactRead




end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
