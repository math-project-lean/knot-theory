import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryTensorReadout
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryFixedFrameLeviCivita

/-!
SOURCE_ONLY.  The genuine outward translate of the SAME physical tensor
has the original ordinary reference and Christoffel coefficient formula.
The actual physical LC pullback and reference-gauge identities are used
on the strict end.  A moving physical field family is chosen only to
evaluate the SAME original native covariant tensor; its derivative terms
cancel explicitly.  No invariant Raw chart or global model metric is
introduced, and no covariant term is omitted.

This supplies the tensor-coordinate part of the all-c ordinary system.
The actual scalar/SD2 output normalization, weight term, pair equation,
quantitative PDE carrier and high-jet reconstruction are not asserted by
this module.  It adds no final Input premise.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryCovariantCoefficients
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndReferenceCalculus NativeEndPhysicalInverse
open PositiveWeightSupply NativeGlobalTangentValues NativeModelCovariantPartials
open NativeEndParameterMetricTranslation
open NativeRiemannianParameterGram NativeModelTensorCoefficients NativeModelScalarCoordinates
open NativeModelCovariantAlgebra NativeEndHilbertAlongMap
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualEndLocalIsometry
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryReferenceCoefficients ActualOrdinaryConnectionOperator
open ActualTranslatedNormalTensorJet
open ActualOrdinaryEndGauge ActualOrdinaryEndGeometry
open ActualTranslatedOrdinaryTensorReadout ActualOrdinaryFixedFrameLeviCivita

private theorem basis_update_sum {p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) W)
    (index : Fin p → Fin 4) (slot : Fin p) (G : Fin 4 → ℝ) :
    a (Function.update (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) slot
      (∑ l, G l • EuclideanSpace.basisFun (Fin 4) ℝ l)) =
      ∑ l, G l • a (fun j => EuclideanSpace.basisFun (Fin 4) ℝ
        (Function.update index slot l j)) := by
  classical
  change a.toContinuousLinearMap _ slot (∑ l, G l • EuclideanSpace.basisFun (Fin 4) ℝ l) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul]
  congr 1
  apply congrArg a
  funext j
  by_cases hj : j = slot
  · subst j; simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

private theorem inverseChart_tangent_chartVector
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (X : ASDConfiguration.VectorField (G := S.completion)) :
    actualParameterTangent S.completion (extChartAt (𝓡 4) q).symm z (chartVector q X z) =
      X ((extChartAt (𝓡 4) q).symm z) := by
  rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (chartVector q X z)]
  simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr]
  exact (vector_eq_chartFrame_sum q X z hz).symm

include hS

private theorem translated_tangent_pullback
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d ((extChartAt (𝓡 4) q).symm z).val)
    (X : ASDConfiguration.VectorField (G := S.completion)) :
    actualParameterTangent S.completion (actualTranslatedOrdinaryBase S side anchor c hc q) z
      (chartVector q (_root_.VectorField.mpullback (𝓡 4) (𝓡 4)
        (nativePhysicalEndTranslation S.completion side anchor c hc) X) z) =
      X (actualTranslatedOrdinaryBase S side anchor c hc q z) := by
  rw [actualTranslatedOrdinary_parameterTangent S side anchor c hc q z hz hend,
    inverseChart_tangent_chartVector S q z hz]
  have hi := actualPhysicalEndTranslation_isInvertible S.completion nu S.metricData hS.metric
    side anchor c hc ((extChartAt (𝓡 4) q).symm z) ⟨hend,ht⟩
  exact hi.self_apply_inverse _

private theorem translated_contraction_germ {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p)
    (X : Fin p → ASDConfiguration.VectorField (G := S.completion))
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d ((extChartAt (𝓡 4) q).symm z).val) :
    actualTranslatedOrdinarySection S side anchor c hc q (fun a => T a (fun j => X j a)) =ᶠ[𝓝 z]
      (fun y => actualTranslatedOrdinaryTensor S side anchor c hc q T y
        (fun j => chartVector q (_root_.VectorField.mpullback (𝓡 4) (𝓡 4)
          (nativePhysicalEndTranslation S.completion side anchor c hc) (X j)) y)) := by
  have hf := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) q hz.1).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz.1)
  have htail : (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalEndTail S.completion side := ⟨hend,ht⟩
  filter_upwards [(nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q).mem_nhds hz,
    hf.continuousAt ((actualPhysicalEndTail_isOpen S.completion side).mem_nhds htail)] with y hy hyt
  rw [actualTranslatedOrdinaryTensor_apply]
  change actualOrdinaryEndGauge S side q y (nativeEndHilbertCoefficient S.bundle side
      (actualTranslatedOrdinaryBase S side anchor c hc q y)
      (T _ (fun j => X j _))) = _
  apply congrArg (fun A => actualOrdinaryEndGauge S side q y
    (nativeEndHilbertCoefficient S.bundle side (actualTranslatedOrdinaryBase S side anchor c hc q y) A))
  apply congrArg (T _)
  funext j
  exact (translated_tangent_pullback S hS side anchor c hc q y hy.1 hyt.1 hyt.2 (X j)).symm

private theorem translated_covariant_contraction {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (X : Fin p → ASDConfiguration.VectorField (G := S.completion))
    (hX : ∀ j, ASDConfiguration.SmoothVectorField (X j))
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d ((extChartAt (𝓡 4) q).symm z).val) (i : Fin 4) :
    let F := actualTranslatedOrdinaryBase S side anchor c hc q
    let Y := fun j => chartVector q (_root_.VectorField.mpullback (𝓡 4) (𝓡 4)
      (nativePhysicalEndTranslation S.completion side anchor c hc) (X j))
    let a := actualTranslatedOrdinaryTensor S side anchor c hc q T
    actualTranslatedOrdinaryFiberMap S side anchor c hc q z
      (S.nativeAdjoint.val (fun b => T b (fun j => X j b)) (F z)
        (actualParameterTangent S.completion F z (EuclideanSpace.basisFun (Fin 4) ℝ i))) =
      fderiv ℝ (fun y => a y (fun j => Y j y)) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
        actualOrdinaryReferenceMatrix S q i z (a z (fun j => Y j z)) := by
  intro F Y a
  have hcontract := smoothTensor_contraction_contMDiff AdjointModel T hT X hX
  have h := actualTranslatedOrdinarySection_reference_derivative S hS side anchor c hc q
    (fun b => T b (fun j => X j b)) hcontract z hz hend ht i
  have he := translated_contraction_germ S hS side anchor c hc q T X z hz hend ht
  rw [he.fderiv_eq,he.eq_of_nhds] at h
  rw [actualTranslatedOrdinaryFiberMap_apply,
    actualTranslatedOrdinary_parameterTangent S side anchor c hc q z hz.1 hend]
  exact h.symm

private theorem translated_covariant_vector_formula {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d ((extChartAt (𝓡 4) q).symm z).val)
    (i : Fin 4) (index : Fin p → Fin 4) :
    actualTranslatedOrdinaryTensor S side anchor c hc q
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) z
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (Fin.cases i index j)) =
      fderiv ℝ (actualModelTensorCoefficient (actualTranslatedOrdinaryTensor S side anchor c hc q T) index)
        z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
      actualOrdinaryReferenceMatrix S q i z
        (actualModelTensorCoefficient (actualTranslatedOrdinaryTensor S side anchor c hc q T) index z) -
      ∑ slot : Fin p, ∑ l : Fin 4, christoffel S.metricData.metric q z l i (index slot) •
        actualModelTensorCoefficient (actualTranslatedOrdinaryTensor S side anchor c hc q T)
          (Function.update index slot l) z := by
  classical
  let F := actualTranslatedOrdinaryBase S side anchor c hc q
  let G := nativePhysicalEndTranslation S.completion side anchor c hc
  let x := (extChartAt (𝓡 4) q).symm z
  let L := actualParameterTangent S.completion F z
  let L0 := actualParameterTangent S.completion (extChartAt (𝓡 4) q).symm z
  let I := actualTranslatedOrdinaryFiberMap S side anchor c hc q z
  let a := actualTranslatedOrdinaryTensor S side anchor c hc q T
  let b : Fin (p+1) → Model 4 := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (Fin.cases i index j)
  obtain ⟨X,hXs,hXvalue⟩ := exists_globalSmoothTangentValues (F z)
    (fun j : Fin (p+1) => L (b j))
  let Xp := fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4) G (X j)
  let Y := fun j => chartVector q (Xp j)
  have hG := nativePhysicalEndTranslation_contMDiffAt S.completion side anchor c hc x hend
  have hi := actualPhysicalEndTranslation_isInvertible S.completion nu S.metricData hS.metric
    side anchor c hc x ⟨hend,ht⟩
  have hXp (j : Fin (p+1)) : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun y => (⟨y,Xp j y⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))) x :=
    (hXs j (G x)).mpullback_vectorField_preimage (f := G) (m := ∞) (n := ∞) hG hi (by simp)
  have hXpvalue (j : Fin (p+1)) : Xp j x = chartFrame q z (Fin.cases i index j) := by
    change (mfderiv (𝓡 4) (𝓡 4) G x).inverse (X j (F z)) = _
    apply hi.inverse_apply_eq.mpr
    rw [hXvalue j,actualTranslatedOrdinary_parameterTangent S side anchor c hc q z hz.1 hend]
    rfl
  have hy (j : Fin (p+1)) : Y j z = b j := by
    have hsame : chartVector q (Xp j) z =
        chartVector q (nativeFixedChartField q (Fin.cases i index j)) z := by
      unfold chartVector
      dsimp only
      rw [hXpvalue j,nativeFixedChartField_on_chart q z hz.1]
    exact hsame.trans (nativeFixedChartField_coordinates q z hz.1 _)
  have hY (j : Fin (p+1)) : DifferentiableAt ℝ (Y j) z :=
    (chartVector_contDiffAt q (Xp j) z hz.1 (hXp j)).differentiableAt (by simp)
  have haz : DifferentiableAt ℝ a z :=
    (actualTranslatedOrdinaryTensor_contDiffAt S side anchor c hc q T hT z hz hend).differentiableAt
      (by simp)
  have hcontract := translated_covariant_contraction S hS side anchor c hc q T hT
    (fun j : Fin p => X j.succ) (fun j => hXs j.succ) z hz hend ht i
  change I (S.nativeAdjoint.val (fun y => T y (fun j : Fin p => X j.succ y)) (F z) (L (b 0))) =
    fderiv ℝ (fun y => a y (fun j : Fin p => Y j.succ y)) z (b 0) +
      actualOrdinaryReferenceMatrix S q i z (a z (fun j : Fin p => Y j.succ z)) at hcontract
  let Gamma (slot : Fin p) : Model 4 :=
    ∑ l : Fin 4, christoffel S.metricData.metric q z l i (index slot) •
      EuclideanSpace.basisFun (Fin 4) ℝ l
  have hLC (slot : Fin p) :
      L (fderiv ℝ (Y slot.succ) z (b 0)+Gamma slot) =
        leviCivitaFormula S.metricData.metric (X slot.succ) (X 0) (F z) := by
    have hfixed := actualFixedChart_basisValues_leviCivita S.metricData.metric q z hz.1
      (Xp 0) (Xp slot.succ) (hXp slot.succ) i (index slot) (hXpvalue 0) (hy slot.succ)
    have hrep : L0 (fderiv ℝ (Y slot.succ) z (b 0)+Gamma slot) =
        ∑ l : Fin 4, ((fderiv ℝ (Y slot.succ) z (b 0)) l+
          christoffel S.metricData.metric q z l i (index slot)) • chartFrame q z l := by
      rw [map_add]
      conv_lhs =>
        arg 1
        rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr
          (fderiv ℝ (Y slot.succ) z (b 0))]
      simp only [Gamma,map_sum,map_smul,EuclideanSpace.basisFun_repr,add_smul,Finset.sum_add_distrib]
      rfl
    have hlocal : L0 (fderiv ℝ (Y slot.succ) z (b 0)+Gamma slot) =
        leviCivitaFormula S.metricData.metric (Xp slot.succ) (Xp 0) x :=
      hrep.trans hfixed.symm
    have htransport := actualTranslatedOrdinary_parameterTangent S side anchor c hc q z
      hz.1 hend (fderiv ℝ (Y slot.succ) z (b 0)+Gamma slot)
    exact htransport.trans ((congrArg (fun v => mfderiv (𝓡 4) (𝓡 4) G x v) hlocal).trans
      (actualPhysicalEndTranslation_leviCivita_mpullback S hS side anchor c hc x
        ⟨hend,ht⟩ (X 0) (X slot.succ) (hXs 0 (F z)) (hXs slot.succ (F z))))
  have hcorr (slot : Fin p) :
      I (T (F z) (Function.update (fun j : Fin p => X j.succ (F z)) slot
        (leviCivitaFormula S.metricData.metric (X slot.succ) (X 0) (F z)))) =
      a z (Function.update (fun j : Fin p => Y j.succ z) slot
        (fderiv ℝ (Y slot.succ) z (b 0)+Gamma slot)) := by
    change I (T (F z) _) = I (T (F z) (fun j => L
      ((Function.update (fun j : Fin p => Y j.succ z) slot
        (fderiv ℝ (Y slot.succ) z (b 0)+Gamma slot)) j)))
    apply congrArg I
    apply congrArg (T (F z))
    funext j
    by_cases hj : j = slot
    · subst j
      simp only [Function.update_self]
      exact (hLC slot).symm
    · simp only [Function.update_of_ne hj]
      exact (translated_tangent_pullback S hS side anchor c hc q z hz.1 hend ht (X j.succ)).symm
  have hn := nativeCovariantTensor_on_differentiable_fields AdjointModel S.metricData.metric
    S.nativeAdjoint.val T hT X (F z) (fun j => (hXs j (F z)).mdifferentiableAt (by simp))
  rw [nativeCovariantStep_eq_action] at hn
  simp only [nativeTensorStepAction] at hn
  have hargs : (fun j => X j (F z)) = (fun j => L (b j)) := funext hXvalue
  rw [hargs,hXvalue 0] at hn
  change I (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT (F z)
    (fun j => L (b j))) = _
  rw [hn,map_sub,map_sum,hcontract]
  simp_rw [hcorr]
  rw [actualModelTensor_fderiv_apply a (fun j : Fin p => Y j.succ) z (b 0) haz
    (fun j => hY j.succ)]
  simp_rw [ContinuousMultilinearMap.map_update_add]
  rw [Finset.sum_add_distrib]
  simp only [hy] at *
  have hder : fderiv ℝ (actualModelTensorCoefficient a index) z (b 0) =
      (fderiv ℝ a z (b 0)) (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) := by
    exact actualModelTensorCoefficient_fderiv a z haz i index
  dsimp only [a,b,Fin.cases_zero,Fin.cases_succ] at hder ⊢
  rw [hder]
  have hcGamma (slot : Fin p) : a z (Function.update
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) slot (Gamma slot)) =
      ∑ l : Fin 4, christoffel S.metricData.metric q z l i (index slot) •
        actualModelTensorCoefficient a (Function.update index slot l) z :=
    basis_update_sum (a z) index slot _
  dsimp only [a] at hcGamma
  simp_rw [hcGamma]
  dsimp only [actualModelTensorCoefficient]
  abel

/-- Exact original scalar covariant formula after every genuine outward
shift.  The connectionCoefficient and Christoffel functions contain no c.
The input is the SAME original smooth tensor, not an unrelated readout. -/
theorem actualTranslatedOrdinaryScalar_covariant_formula {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d ((extChartAt (𝓡 4) q).symm z).val)
    (i : Fin 4) (index : Fin p → Fin 4) (out : Fin coefficientDimension) :
    actualTranslatedOrdinaryScalar S side anchor c hc q
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
      (Fin.cases i index) out z =
      fderiv ℝ (actualTranslatedOrdinaryScalar S side anchor c hc q T index out) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) +
      (∑ input : Fin coefficientDimension,
        connectionCoefficient AdjointModel S.nativeAdjoint.val coefficientBasis q i out input z *
          actualTranslatedOrdinaryScalar S side anchor c hc q T index input z) -
      ∑ slot : Fin p, ∑ l : Fin 4, christoffel S.metricData.metric q z l i (index slot) *
        actualTranslatedOrdinaryScalar S side anchor c hc q T (Function.update index slot l) out z := by
  let a := actualTranslatedOrdinaryTensor S side anchor c hc q T
  have hv := translated_covariant_vector_formula S hS side anchor c hc q T hT z hz hend ht i index
  have hs := congrArg (fun A : AdjointModel => coefficientBasis.repr A out) hv
  have hdiff : DifferentiableAt ℝ a z :=
    (actualTranslatedOrdinaryTensor_contDiffAt S side anchor c hc q T hT z hz hend).differentiableAt
      (by simp)
  rw [map_sub,map_add,Finsupp.sub_apply,Finsupp.add_apply,
    actualOrdinaryReferenceMatrix_eq_original S q i z hz,
    ordinaryReferenceOperator_repr S q z hz i,
    ← nativeModelScalarTensorCoefficient_fderiv coefficientBasis a z hdiff i index out] at hs
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul] at hs
  exact hs

#print axioms actualTranslatedOrdinaryScalar_covariant_formula
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryCovariantCoefficients
end
