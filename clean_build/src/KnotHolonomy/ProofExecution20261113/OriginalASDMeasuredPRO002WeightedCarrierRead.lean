import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002WeightedCarrierRead

universe v

section Graph
variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A concrete carrier containing a native coordinate and its physical read. -/
def ReadGraph (F : X →L[ℝ] H) : Submodule ℝ (X × H) := F.toLinearMap.graph

def readGraphEquiv (F : X →L[ℝ] H) : X ≃L[ℝ] ReadGraph F where
  toFun x := ⟨(x,F x),rfl⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change F x.val.1 = x.val.2
      exact x.property.symm
  map_add' x y := by
    apply Subtype.ext
    exact Prod.ext rfl (F.map_add x y)
  map_smul' c x := by
    apply Subtype.ext
    exact Prod.ext rfl (F.map_smul c x)
  continuous_toFun := (continuous_id.prodMk F.continuous).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

def readGraphValue (F : X →L[ℝ] H) : ReadGraph F →L[ℝ] H :=
  (ContinuousLinearMap.snd ℝ X H).comp (ReadGraph F).subtypeL

theorem readGraphValue_equiv (F : X →L[ℝ] H) (x : X) :
    readGraphValue F (readGraphEquiv F x) = F x := rfl

instance readGraphComplete (F : X →L[ℝ] H) [CompleteSpace X] [CompleteSpace H] :
    CompleteSpace (ReadGraph F) := by
  have hClosed : IsClosed (ReadGraph F : Set (X × H)) :=
    isClosed_eq continuous_snd (F.continuous.comp continuous_fst)
  exact hClosed.completeSpace_coe

end Graph

/-- Exact conjugation is proved with abstract carriers before constructing
literal weighted read graphs, keeping the numerical multiplier opaque. -/
private theorem equivalent_graph_defects
    {X Y Xw Yw : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Xw] [NormedSpace ℝ Xw] [CompleteSpace Xw]
    [NormedAddCommGroup Yw] [NormedSpace ℝ Yw] [CompleteSpace Yw]
    (SX : X ≃L[ℝ] Xw) (TY : Y ≃L[ℝ] Yw) :
∀ (Q : X →L[ℝ] Y) (L R : Y →L[ℝ] X),
  let DL := ContinuousLinearMap.id ℝ X - L.comp Q
  let DR := ContinuousLinearMap.id ℝ Y - Q.comp R
  IsCompactOperator DL → IsCompactOperator DR →
  let Qw := TY.toContinuousLinearMap.comp (Q.comp SX.symm.toContinuousLinearMap)
  let Lw := SX.toContinuousLinearMap.comp (L.comp TY.symm.toContinuousLinearMap)
  let Rw := SX.toContinuousLinearMap.comp (R.comp TY.symm.toContinuousLinearMap)
  ContinuousLinearMap.id ℝ Xw - Lw.comp Qw =
    SX.toContinuousLinearMap.comp (DL.comp SX.symm.toContinuousLinearMap) ∧
  ContinuousLinearMap.id ℝ Yw - Qw.comp Rw =
    TY.toContinuousLinearMap.comp (DR.comp TY.symm.toContinuousLinearMap) ∧
  IsCompactOperator (ContinuousLinearMap.id ℝ Xw - Lw.comp Qw) ∧
  IsCompactOperator (ContinuousLinearMap.id ℝ Yw - Qw.comp Rw) ∧
  Q.IsFredholm ∧ Qw.IsFredholm ∧ Q.index = Qw.index := by
  intro Q L R DL DR hDL hDR Qw Lw Rw
  have hGlobal :=
    OriginalASDParametrixGlobalGluing.same_global_real_asd_parametrices_supply_fredholm_and_weighted_index
      X Y Xw Yw Q L R SX TY hDL hDR
  refine ⟨?_,?_,hGlobal.2.2.2.1,hGlobal.2.2.2.2,
    hGlobal.1,hGlobal.2.1,hGlobal.2.2.1⟩
  · apply ContinuousLinearMap.ext
    intro x
    simp only [Qw,Lw,DL,sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply,map_sub]
  · apply ContinuousLinearMap.ext
    intro y
    simp only [Qw,Rw,DR,sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply,map_sub]

/-- Positive bounded original weights act on the literal unweighted L2
values. The returned graph carriers and maps retain these physical values;
they are not a choice of unrelated target reads. -/
theorem same_weight_has_actual_graph_carriers_and_the_two_conjugated_defects
    {P F : Type} [MeasurableSpace P]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure P) (φ : P → ℝ) (hφ : Measurable φ)
    (hφBound : ∀ p, 0 < φ p ∧ φ p ≤ 1)
    (X : Type v) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (value : X →L[ℝ] Lp F 2 μ) :
    let Y := Lp F 2 μ
    ∃ (Xw Yw : Type v) (gxw : NormedAddCommGroup Xw) (gyw : NormedAddCommGroup Yw),
      letI : NormedAddCommGroup Xw := gxw
      letI : NormedAddCommGroup Yw := gyw
      ∃ (sxw : NormedSpace ℝ Xw) (syw : NormedSpace ℝ Yw),
        letI : NormedSpace ℝ Xw := sxw
        letI : NormedSpace ℝ Yw := syw
        ∃ (cxw : CompleteSpace Xw) (cyw : CompleteSpace Yw)
          (SX : X ≃L[ℝ] Xw) (TY : Y ≃L[ℝ] Yw)
          (readSource : Xw →L[ℝ] Y) (readTarget : Yw →L[ℝ] Y),
          (∀ x : X, (fun p => readSource (SX x) p) =ᵐ[μ]
            fun p => φ p • value x p) ∧
          (∀ f : Y, (fun p => readTarget (TY f) p) =ᵐ[μ]
            fun p => φ p • f p) ∧
          ∀ (Q : X →L[ℝ] Y) (L R : Y →L[ℝ] X),
            let DL := ContinuousLinearMap.id ℝ X - L.comp Q
            let DR := ContinuousLinearMap.id ℝ Y - Q.comp R
            IsCompactOperator DL → IsCompactOperator DR →
            let Qw := TY.toContinuousLinearMap.comp (Q.comp SX.symm.toContinuousLinearMap)
            let Lw := SX.toContinuousLinearMap.comp (L.comp TY.symm.toContinuousLinearMap)
            let Rw := SX.toContinuousLinearMap.comp (R.comp TY.symm.toContinuousLinearMap)
            ContinuousLinearMap.id ℝ Xw - Lw.comp Qw =
              SX.toContinuousLinearMap.comp (DL.comp SX.symm.toContinuousLinearMap) ∧
            ContinuousLinearMap.id ℝ Yw - Qw.comp Rw =
              TY.toContinuousLinearMap.comp (DR.comp TY.symm.toContinuousLinearMap) ∧
            IsCompactOperator (ContinuousLinearMap.id ℝ Xw - Lw.comp Qw) ∧
            IsCompactOperator (ContinuousLinearMap.id ℝ Yw - Qw.comp Rw) ∧
            Q.IsFredholm ∧ Qw.IsFredholm ∧ Q.index = Qw.index := by
  classical
  intro Y
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  have hφLp : MemLp φ ∞ μ := memLp_top_of_bound hφ.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_pos (hφBound p).1]
      exact (hφBound p).2)
  let SM : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  let M : Y →L[ℝ] Y := SM.holderL μ ∞ 2 2 (hφLp.toLp φ)
  have hM (f : Y) : (fun p => M f p) =ᵐ[μ] fun p => φ p • f p := by
    filter_upwards [SM.coeFn_holder (r := 2) (hφLp.toLp φ) f,hφLp.coeFn_toLp]
      with p hMul hφp
    change SM.holder 2 (hφLp.toLp φ) f p = _
    rw [hMul,hφp]
    rfl
  let Xw := ReadGraph (M.comp value)
  let Yw := ULift.{v} (ReadGraph M)
  let SX : X ≃L[ℝ] Xw := readGraphEquiv (M.comp value)
  let up : ReadGraph M ≃L[ℝ] Yw :=
    (LinearIsometryEquiv.ulift ℝ (ReadGraph M)).toContinuousLinearEquiv.symm
  let TY : Y ≃L[ℝ] Yw := (readGraphEquiv M).trans up
  let readSource : Xw →L[ℝ] Y := readGraphValue (M.comp value)
  let readTarget : Yw →L[ℝ] Y := (readGraphValue M).comp up.symm.toContinuousLinearMap
  refine ⟨Xw,Yw,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,SX,TY,readSource,readTarget,?_,?_,?_⟩
  · intro x
    exact hM (value x)
  · intro f
    have he : readTarget (TY f) = M f := by
      change readGraphValue M (up.symm (up (readGraphEquiv M f))) = M f
      rw [up.symm_apply_apply,readGraphValue_equiv]
    rw [he]
    exact hM f
  · exact equivalent_graph_defects (X := X) (Y := Y) (Xw := Xw) (Yw := Yw) SX TY

#print axioms same_weight_has_actual_graph_carriers_and_the_two_conjugated_defects

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002WeightedCarrierRead
