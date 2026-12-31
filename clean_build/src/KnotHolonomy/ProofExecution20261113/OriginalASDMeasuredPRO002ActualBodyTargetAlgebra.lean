import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
import Mathlib.LinearAlgebra.Multilinear.Basis

open scoped Matrix Matrix.Norms.Elementwise

/- BEGIN preserved draft OriginalASDMeasuredPRO002ActualSignedTargetTensors.lean -/
section

noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDLinearizationToNativeFredholm
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private wedge_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private cutoff_smul_contDiff from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualSignedTargetTensors

abbrev V := Model 4
abbrev Ad := ASDAdjoint.AdjointModel
abbrev ScalarTensor := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) Ad
abbrev TwoTensor := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) Ad
abbrev TwoAlt := V [⋀^Fin 2]→L[ℝ] Ad

local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => V) Ad) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => V) Ad) :=
  ContinuousMultilinearMap.normedSpace

/-- The same original adjoint color basis, only reindexed by its proved
dimension three. -/
def actualTargetColor : Ad ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (stdOrthonormalBasis ℝ Ad).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr color_dimension))

def actualTargetColumn (l : Fin 6) : TargetFull →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (fun i => y.ofLp.2.ofLp (i,l))
      map_add' := by intro y z; apply PiLp.ext; intro i; rfl
      map_smul' := by intro a y; apply PiLp.ext; intro i; rfl }

theorem actualTargetColumn_value (l : Fin 6) (y : TargetFull) (i : Fin 3) :
    (actualTargetColumn l y).ofLp i = y.ofLp.2.ofLp (i,l) := rfl

def actualTargetScalar : TargetFull →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3 × Fin 6))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3 × Fin 6))).toContinuousLinearMap

def actualTargetWedge (l : Fin 6) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  KnotHolonomy.Dots.Development.ImmersedCobordism.realCovectorWedge
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) (ASDGeometry.pairFirst l))
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) (ASDGeometry.pairSecond l))

theorem actualTargetWedge_pair (l j : Fin 6) :
    actualTargetWedge l ![EuclideanSpace.single (ASDGeometry.pairFirst j) (1 : ℝ),
      EuclideanSpace.single (ASDGeometry.pairSecond j) (1 : ℝ)] =
        if j = l then 1 else 0 := by
  rw [actualTargetWedge,wedge_value]
  fin_cases l <;> fin_cases j <;>
    norm_num [ASDGeometry.pairFirst,ASDGeometry.pairSecond,PiLp.single_apply]

def actualTargetScalarTensor : TargetFull →L[ℝ] ScalarTensor :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => V)
        (actualTargetColor.symm (actualTargetScalar y))
      map_add' := by
        intro y z
        apply ContinuousMultilinearMap.ext
        intro v
        simp only [ContinuousMultilinearMap.constOfIsEmpty_apply,map_add,
          ContinuousMultilinearMap.add_apply]
      map_smul' := by
        intro a y
        apply ContinuousMultilinearMap.ext
        intro v
        simp only [RingHom.id_apply,ContinuousMultilinearMap.constOfIsEmpty_apply,
          map_smul,ContinuousMultilinearMap.smul_apply] }

def actualTargetTwoAlt : TargetFull →L[ℝ] TwoAlt :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ∑ l : Fin 6,
        (actualTargetWedge l).smulRight (actualTargetColor.symm (actualTargetColumn l y))
      map_add' := by
        intro y z
        apply ContinuousAlternatingMap.ext
        intro v
        simp only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smulRight_apply,
          ContinuousAlternatingMap.add_apply,map_add,smul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a y
        apply ContinuousAlternatingMap.ext
        intro v
        simp only [RingHom.id_apply,ContinuousAlternatingMap.sum_apply,
          ContinuousAlternatingMap.smulRight_apply,ContinuousAlternatingMap.smul_apply,
          map_smul]
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        exact smul_comm _ _ _ }

def actualTargetTwoTensor : TargetFull →L[ℝ] TwoTensor :=
  (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).comp actualTargetTwoAlt

/-- Restoration uses genuine rank-zero and alternating rank-two tensors;
the six actual two-form values and all three adjoint colors are retained. -/
theorem same_full_target_restores_its_literal_scalar_and_two_tensor_values
    (y : TargetFull) :
    actualTargetColor (actualTargetScalarTensor y Fin.elim0) = y.ofLp.1 ∧
    ∀ l : Fin 6,
      actualTargetColor (actualTargetTwoTensor y
        ![EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ),
          EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ)]) = actualTargetColumn l y := by
  constructor
  · change actualTargetColor (actualTargetColor.symm (actualTargetScalar y)) = _
    rw [actualTargetColor.apply_symm_apply]
    rfl
  · intro l
    have hPair : actualTargetTwoTensor y
        ![EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ),
          EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ)] =
        actualTargetColor.symm (actualTargetColumn l y) := by
      change (∑ j : Fin 6,
        (actualTargetWedge j).smulRight (actualTargetColor.symm (actualTargetColumn j y))) _ = _
      simp only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smulRight_apply,
        actualTargetWedge_pair,ite_smul,one_smul,zero_smul]
      simp
    rw [hPair,actualTargetColor.apply_symm_apply]

/-- Fixed affine argument transport on both actual tensor ranks. It changes
neither the rank nor the original physical field returned through the chart. -/
def actualTargetAffineScalar (L : V ≃L[ℝ] V) : TargetFull →L[ℝ] ScalarTensor :=
  (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin 0 => L.symm.toContinuousLinearMap)).comp actualTargetScalarTensor

def actualTargetAffineTwo (L : V ≃L[ℝ] V) : TargetFull →L[ℝ] TwoTensor :=
  (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin 2 => L.symm.toContinuousLinearMap)).comp actualTargetTwoTensor

theorem same_actual_affine_target_restoration_has_the_original_pair_values
    (L : V ≃L[ℝ] V) (y : TargetFull) :
    actualTargetColor (actualTargetAffineScalar L y Fin.elim0) = y.ofLp.1 ∧
    ∀ l : Fin 6,
      actualTargetColor (actualTargetAffineTwo L y
        ![L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
          L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))]) = actualTargetColumn l y := by
  have h := same_full_target_restores_its_literal_scalar_and_two_tensor_values y
  constructor
  · change actualTargetColor (actualTargetScalarTensor y (fun i => L.symm (Fin.elim0 i))) = _
    have heq : (fun i : Fin 0 => L.symm (Fin.elim0 i)) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [heq]
    exact h.1
  · intro l
    change actualTargetColor (actualTargetTwoTensor y
      (fun i => L.symm (![L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
        L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))] i))) = _
    have heq :
        (fun i : Fin 2 => L.symm (![L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
          L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))] i)) =
          ![EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ),
            EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ)] := by
      funext i
      fin_cases i <;> simp
    rw [heq]
    exact h.2 l

/-- The literal target restoration, followed by any fixed original tensor
coordinate map, has a smooth compact cutoff matrix. This is the matrix fed
to the actual order-zero native return, with the same signed coefficients. -/
theorem same_signed_target_cutoff_has_its_smooth_compact_matrix
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U Q : Set V) (g : V → TargetG4) (epsilon : ℝ)
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ g U)
    (hPos : ∀ x ∈ U, (g x).PosDef)
    (hDet : ∀ x ∈ U, (actualSignedTargetCrossBlock (g x) epsilon).det ≠ 0)
    (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (eta : V → ℝ) (hEta : ContDiff ℝ ∞ eta) (hSupport : tsupport eta ⊆ Q)
    (ret : TargetFull →L[ℝ] F) :
    let matrix := fun x : V => eta x • (ret.comp (actualSignedTargetRestore (g x) epsilon))
    ContDiff ℝ ∞ matrix ∧ HasCompactSupport matrix ∧ tsupport matrix ⊆ Q ∧
      ∀ (x : V) (y : TargetTwelve),
        matrix x y = eta x • ret (actualSignedTargetRestore (g x) epsilon y) := by
  intro matrix
  obtain ⟨_,hRestore,_,_⟩ := same_signed_target_has_its_exact_smooth_twelve_encode_restore
    U Q g epsilon hG hPos hDet hQ hQU
  have hRet : ContDiffOn ℝ ∞ (fun x => ret.comp (actualSignedTargetRestore (g x) epsilon)) U :=
    contDiffOn_const.clm_comp hRestore
  have hMatrix : ContDiff ℝ ∞ matrix :=
    cutoff_smul_contDiff hU hEta (hSupport.trans hQU) hRet
  have hMatrixSupport : tsupport matrix ⊆ Q :=
    (tsupport_smul_subset_left eta (fun x => ret.comp (actualSignedTargetRestore (g x) epsilon))).trans
      hSupport
  refine ⟨hMatrix,hQ.of_isClosed_subset (isClosed_tsupport matrix) hMatrixSupport,
    hMatrixSupport,?_⟩
  intro x y
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualSignedTargetTensors

end -- original noncomputable section
end -- isolated fragment
/- END preserved draft OriginalASDMeasuredPRO002ActualSignedTargetTensors.lean -/

/- BEGIN preserved draft OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber.lean -/
section

noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

open private euclidean_sum_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber
universe u

/-- Six ordered values in the same four-vector basis determine the whole
alternating tensor. No orientation or metric is selected by this lemma. -/
theorem same_six_actual_basis_pairs_determine_the_alternating_tensor
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (b : Module.Basis (Fin 4) ℝ E) (T U : E [⋀^Fin 2]→L[ℝ] F)
    (h : ∀ l : Fin 6,
      T ![b (ASDGeometry.pairFirst l),b (ASDGeometry.pairSecond l)] =
        U ![b (ASDGeometry.pairFirst l),b (ASDGeometry.pairSecond l)]) : T = U := by
  have hDiag (A : E [⋀^Fin 2]→L[ℝ] F) (v : E) : A ![v,v] = 0 :=
    A.map_eq_zero_of_eq ![v,v] (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
  have hSwap (A : E [⋀^Fin 2]→L[ℝ] F) (v w : E) : A ![w,v] = - A ![v,w] := by
    have hA := A.toAlternatingMap.map_swap ![v,w]
      (show (0 : Fin 2) ≠ (1 : Fin 2) by decide)
    have heq : (![v,w] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![w,v] := by
      funext i
      fin_cases i <;> rfl
    simpa only [heq,ContinuousAlternatingMap.coe_toAlternatingMap] using hA
  have h01 : T ![b 0,b 1] = U ![b 0,b 1] := by
    simpa [ASDGeometry.pairFirst,ASDGeometry.pairSecond] using h 0
  have h02 : T ![b 0,b 2] = U ![b 0,b 2] := by
    simpa [ASDGeometry.pairFirst,ASDGeometry.pairSecond] using h 1
  have h03 : T ![b 0,b 3] = U ![b 0,b 3] := by
    simpa [ASDGeometry.pairFirst,ASDGeometry.pairSecond] using h 2
  have h12 : T ![b 1,b 2] = U ![b 1,b 2] := by
    simpa [ASDGeometry.pairFirst,ASDGeometry.pairSecond] using h 5
  have h13 : T ![b 1,b 3] = U ![b 1,b 3] := by
    have h31 : T ![b 3,b 1] = U ![b 3,b 1] := by
      simpa [ASDGeometry.pairFirst,ASDGeometry.pairSecond] using h 4
    exact (hSwap T (b 3) (b 1)).trans
      ((congrArg Neg.neg h31).trans (hSwap U (b 3) (b 1)).symm)
  have h23 : T ![b 2,b 3] = U ![b 2,b 3] := by
    simpa [ASDGeometry.pairFirst,ASDGeometry.pairSecond] using h 3
  have hAll (i j : Fin 4) : T ![b i,b j] = U ![b i,b j] := by
    fin_cases i <;> fin_cases j <;>
      first | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
            | exact (hDiag T _).trans (hDiag U _).symm
            | exact (hSwap T _ _).trans ((congrArg Neg.neg h01).trans (hSwap U _ _).symm)
            | exact (hSwap T _ _).trans ((congrArg Neg.neg h02).trans (hSwap U _ _).symm)
            | exact (hSwap T _ _).trans ((congrArg Neg.neg h03).trans (hSwap U _ _).symm)
            | exact (hSwap T _ _).trans ((congrArg Neg.neg h12).trans (hSwap U _ _).symm)
            | exact (hSwap T _ _).trans ((congrArg Neg.neg h13).trans (hSwap U _ _).symm)
            | exact (hSwap T _ _).trans ((congrArg Neg.neg h23).trans (hSwap U _ _).symm)
  have hM : T.toContinuousMultilinearMap.toMultilinearMap =
      U.toContinuousMultilinearMap.toMultilinearMap := by
    apply Module.Basis.ext_multilinear (fun _ : Fin 2 => b)
    intro beta
    have heq : (fun i : Fin 2 => b (beta i)) = ![b (beta 0),b (beta 1)] := by
      funext i
      fin_cases i <;> rfl
    change T (fun i => b (beta i)) = U (fun i => b (beta i))
    rw [heq]
    exact hAll (beta 0) (beta 1)
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun A : MultilinearMap ℝ (fun _ : Fin 2 => E) F => A v) hM

/-- A self-dual full row in the retained signed affine coordinates returns
to the literal original native self-dual fiber. The original orientation,
cover tangent map, adjoint trivialization and metric readout are unchanged. -/
theorem same_actual_signed_target_row_returns_to_the_original_native_fiber
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (L : Model 4 ≃L[ℝ] Model 4),
      let C := S.atlas.charts s
      let q := ASDAdjoint.coverPoint nu C.chart z
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let dir := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
        (L (EuclideanSpace.single i (1 : ℝ)))
      let epsilon := if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1
      let g := affineCoverGram (CovariantSobolev.metricGram gc z.val) L
      ∀ y : TargetFull, ActualSignedSelfDual g epsilon y →
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (actualTargetAffineTwo L y)) ∈
            nativeSelfDualValues S q := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s z L C q gc dir epsilon g y hy
  let e := L.trans (actualOriginalCoverNativeFrameEquiv S hGeom s z)
  let F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q :=
    (C.fiberIsometry z).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
      ((actualTargetTwoAlt y).compContinuousLinearMap e.symm.toContinuousLinearMap)
  have hTensor : F.toContinuousMultilinearMap =
      actualOriginalCoverTensorReturnAt S hGeom s z 2 (actualTargetAffineTwo L y) := by
    apply ContinuousMultilinearMap.ext
    intro v
    rfl
  have hPair (l : Fin 6) :
      actualTargetColor (C.fiberIsometry z
        (F ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)])) =
          actualTargetColumn l y := by
    change actualTargetColor ((C.fiberIsometry z) ((C.fiberIsometry z).symm
      (actualTargetTwoAlt y (fun i => e.symm
        (![e (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
          e (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))] i))))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    have heq :
        (fun i : Fin 2 => e.symm
          (![e (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
            e (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))] i)) =
        ![EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ),
          EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ)] := by
      funext i
      fin_cases i <;> simp
    rw [heq]
    exact (same_full_target_restores_its_literal_scalar_and_two_tensor_values y).2 l
  have hSelf : ASDGeometry.hodgeAt S.completion S.metricData.metric q F = F := by
    let basis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map e.toLinearEquiv
    have hBasis (i : Fin 4) : basis i = dir i := by
      change e (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
      rw [EuclideanSpace.basisFun_apply]
      rfl
    apply same_six_actual_basis_pairs_determine_the_alternating_tensor basis
      (ASDGeometry.hodgeAt S.completion S.metricData.metric q F) F
    intro l
    simp only [hBasis]
    change ASDGeometry.hodgeAt S.completion S.metricData.metric q F
        ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] =
      F ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)]
    apply (C.fiberIsometry z).injective
    apply actualTargetColor.injective
    rw [same_original_hodge_has_its_actual_affine_cover_row S hGeom s z L F l]
    change actualTargetColor (C.fiberIsometry z
        (epsilon • ∑ j : Fin 6,
          FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g l j •
            F ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)])) =
      actualTargetColor (C.fiberIsometry z
        (F ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)]))
    simp only [map_smul,map_sum]
    have hPairSum :
        (∑ j : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g l j •
          actualTargetColor (C.fiberIsometry z
            (F ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)]))) =
        ∑ j : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g l j •
          actualTargetColumn j y := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg
        (FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g l j • ·) (hPair j)
    rw [hPairSum,hPair l]
    apply PiLp.ext
    intro i
    have hi := congrFun (hy i) l
    simp only [PiLp.smul_apply,euclidean_sum_apply,actualTargetColumn_value,smul_eq_mul]
    simpa only [actualSignedHodge,Matrix.mulVec,dotProduct,Matrix.smul_apply,
      smul_eq_mul,Finset.mul_sum,mul_assoc] using hi
  refine ⟨F,?_,?_⟩
  · change ASDGeometry.hodgeAt S.completion S.metricData.metric q F - F = 0
    exact sub_eq_zero.mpr hSelf
  · change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
      q ASDDomains.coefficientBasis F.toContinuousMultilinearMap = _
    rw [hTensor]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber

end -- original noncomputable section
end -- isolated fragment
/- END preserved draft OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber.lean -/

/- BEGIN preserved draft OriginalASDMeasuredPRO002ActualSignedCovariantTarget.lean -/
section

noncomputable section
open Set Function
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open private encode_coordinate from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyHasItsExactTwelveSelfDualCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualSignedCovariantTarget

/-- The literal exterior row of the same four covariant derivative vectors. -/
def actualExteriorRow (Z : Fin 4 → TargetTwelve) (a : Fin 3) (l : Fin 6) : ℝ :=
  (Z (ASDGeometry.pairFirst l)).ofLp (a,ASDGeometry.pairSecond l) -
    (Z (ASDGeometry.pairSecond l)).ofLp (a,ASDGeometry.pairFirst l)

/-- The exact inverse metric trace and signed self-dual two-form of those
same four rows. The factor one half is the original self-dual projection. -/
def actualCovariantTarget (g : TargetG4) (epsilon : ℝ)
    (Z : Fin 4 → TargetTwelve) : TargetFull := WithLp.toLp 2
  (WithLp.toLp 2 (fun a : Fin 3 =>
    ∑ j : Fin 4, ∑ i : Fin 4, g⁻¹ j i * (Z j).ofLp (a,i)),
  WithLp.toLp 2 (fun z : Fin 3 × Fin 6 =>
    (actualExteriorRow Z z.1 z.2 + epsilon *
      ∑ l : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
        g z.2 l * actualExteriorRow Z z.1 l) / 2))

/-- The full scalar and two-form row has exactly the supplied signed twelve
principal coordinates, for either actual orientation. -/
theorem same_signed_covariant_target_encodes_the_literal_principal_row
    (g : TargetG4) (epsilon : ℝ) (Z : Fin 4 → TargetTwelve) :
    actualSignedTargetEncode (actualCovariantTarget g epsilon Z) =
      ∑ j : Fin 4, signedPrincipal g epsilon j (Z j) := by
  apply PiLp.ext
  rintro ⟨a,r⟩
  have h := same_signed_principal_has_its_literal_trace_and_self_dual_rows g epsilon Z a
  refine Fin.cases ?_ (fun i => ?_) r
  · change (actualSignedTargetEncode (actualCovariantTarget g epsilon Z)).ofLp (a,0) = _
    rw [actualSignedTargetEncode,encode_coordinate]
    exact h.1.symm
  · change (actualSignedTargetEncode (actualCovariantTarget g epsilon Z)).ofLp (a,i.succ) = _
    rw [actualSignedTargetEncode,encode_coordinate,h.2 i]
    change 2 * ((actualExteriorRow Z a (Fin.castAdd 3 i) + epsilon *
      ∑ l : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
        g (Fin.castAdd 3 i) l * actualExteriorRow Z a l) / 2) =
      actualExteriorRow Z a (pair3 i) + epsilon *
        ∑ l : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
          g (pair3 i) l * actualExteriorRow Z a l
    have hPair : pair3 i = Fin.castAdd 3 i := rfl
    rw [hPair]
    ring

/-- The same signed Hodge involution makes the actual projected two-form
self-dual, with no preferred positive orientation requirement. -/
theorem same_actual_covariant_target_is_selfdual
    (g : TargetG4) (epsilon : ℝ)
    (hSquare : actualSignedHodge g epsilon * actualSignedHodge g epsilon = 1)
    (Z : Fin 4 → TargetTwelve) :
    ActualSignedSelfDual g epsilon (actualCovariantTarget g epsilon Z) := by
  intro a
  let H := actualSignedHodge g epsilon
  let ext : Fin 6 → ℝ := actualExteriorRow Z a
  have hRow : (fun l : Fin 6 => (actualCovariantTarget g epsilon Z).ofLp.2.ofLp (a,l)) =
      (1 / 2 : ℝ) • (ext + H *ᵥ ext) := by
    funext l
    simp only [actualCovariantTarget,WithLp.ofLp_toLp,Pi.smul_apply,Pi.add_apply,
      H,ext,actualSignedHodge,Matrix.mulVec,dotProduct,Matrix.smul_apply,
      smul_eq_mul,Finset.mul_sum]
    ring
  rw [hRow,Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_mulVec,hSquare,
    Matrix.one_mulVec,add_comm]

/-- Restoration of the same signed twelve differential coefficients is the
literal full scalar/self-dual row, not merely an isomorphic substitute. -/
theorem same_signed_principal_row_restores_its_actual_covariant_target
    (g : TargetG4) (epsilon : ℝ) (hPos : g.PosDef)
    (hDet : (actualSignedTargetCrossBlock g epsilon).det ≠ 0)
    (hSquare : actualSignedHodge g epsilon * actualSignedHodge g epsilon = 1)
    (Z : Fin 4 → TargetTwelve) :
    actualSignedTargetRestore g epsilon (∑ j : Fin 4, signedPrincipal g epsilon j (Z j)) =
      actualCovariantTarget g epsilon Z := by
  have hInv := (same_signed_target_has_its_exact_smooth_twelve_encode_restore
    Set.univ ∅ (fun _ : EuclideanSpace ℝ (Fin 4) => g) epsilon
    contDiffOn_const (fun _ _ => hPos) (fun _ _ => hDet)
    isCompact_empty (empty_subset _)).2.2.2 (0 : EuclideanSpace ℝ (Fin 4))
      (Set.mem_univ _) hSquare
  rw [←same_signed_covariant_target_encodes_the_literal_principal_row]
  exact hInv.2 _ (same_actual_covariant_target_is_selfdual g epsilon hSquare Z)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualSignedCovariantTarget

end -- original noncomputable section
end -- isolated fragment
/- END preserved draft OriginalASDMeasuredPRO002ActualSignedCovariantTarget.lean -/

