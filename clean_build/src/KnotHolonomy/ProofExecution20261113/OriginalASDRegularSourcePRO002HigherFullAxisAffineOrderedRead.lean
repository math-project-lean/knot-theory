import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead

private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev Word := List (Fin 4)

/-- The exact original affine coordinate is nonsingular for the two actual
restricted flat measures. Its determinant is retained, with no positivity
assumption on det L itself. -/
theorem same_original_affine_coordinate_is_nonsingular_on_its_actual_restrictions
    (center : V) (L : V ≃L[ℝ] V) (U : Set V) :
    Measure.QuasiMeasurePreserving (fun z : V => center + L z)
      ((volume : Measure V).restrict ((fun z : V => center + L z) ⁻¹' U))
      ((volume : Measure V).restrict U) := by
  have h : Measure.QuasiMeasurePreserving (fun z : V => center + L z)
      (volume : Measure V) (volume : Measure V) := by
    refine ⟨(continuous_const.add L.continuous).measurable,?_⟩
    have hMap := same_affine_coordinate_pushes_volume_by_its_original_determinant center L
    change Measure.map (fun z : V => center + L z) volume = _ at hMap
    rw [hMap]
    exact Measure.smul_absolutelyContinuous
  exact h.restrict (fun z hz => hz)

/-- The actual affine normalization acts on every ordered weak derivative
and every tensor argument slot. The bounded zero read is the original
coordinate precomposition, and the explicit finite sum gives all derivative
reads on the same normalized window. This is a forward completed read; it
asserts no admission of a new native tensor. -/
theorem same_actual_affine_normalization_reads_all_ordered_tensor_jets
    (p : ℕ) (center : V) (L : V ≃L[ℝ] V) (U : Set V) (hU : IsOpen U) :
    let flat := (volume : Measure V).restrict U
    let Uhat := (fun z : V => center + L z) ⁻¹' U
    let flatHat := (volume : Measure V).restrict Uhat
    ∃ pull : Lp (FullRead p) 2 flat →L[ℝ] Lp (FullRead p) 2 flatHat,
      (∀ f : Lp (FullRead p) 2 flat,
        (fun z => pull f z) =ᵐ[flatHat] fun z => f (center + L z)) ∧
      ∀ (k : ℕ) (jets : Word → Lp (FullRead p) 2 flat),
        OrderedWeakJets U k jets →
        let slots := (affineTensorSlotRead p L.toContinuousLinearMap).compLpL 2 flatHat
        let out := fun word : Word => slots
          (∑ a : Fin word.length → Fin 4,
            (∏ j : Fin word.length,
              (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)) •
                pull (jets (List.ofFn a)))
        OrderedWeakJets Uhat k out ∧ out [] = slots (pull (jets [])) := by
  classical
  intro flat Uhat flatHat
  let I := TensorHSReadout.Index 4 Colors p
  let r := Fintype.card I
  let A := EuclideanSpace ℝ (Fin r)
  let e : FullRead p ≃ₗᵢ[ℝ] A :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin I)
  let forward := e.toContinuousLinearEquiv.toContinuousLinearMap
  let backward := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let forwardLp := forward.compLpL 2 flat
  let backwardLp := backward.compLpL 2 flatHat
  have hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap| :=
    abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  have hMap := same_affine_coordinate_pushes_volume_by_its_original_determinant center L
  change Measure.map (fun z : V => center + L z) volume = _ at hMap
  obtain ⟨parentPull,hPull,hBack,hZero,hBackZero,hInv,hBackInv,hAll⟩ :=
    OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets.the_same_affine_pullback_transports_the_whole_finite_ordered_weak_jet_in_both_directions
      r center L hJac hMap U hU
  let pull : Lp (FullRead p) 2 flat →L[ℝ] Lp (FullRead p) 2 flatHat :=
    backwardLp.comp (parentPull.toContinuousLinearMap.comp forwardLp)
  have hNonsingular :=
    same_original_affine_coordinate_is_nonsingular_on_its_actual_restrictions center L U
  have hLiteral (f : Lp (FullRead p) 2 flat) :
      (fun z => pull f z) =ᵐ[flatHat] fun z => f (center + L z) := by
    filter_upwards [backward.coeFn_compLpL (parentPull (forwardLp f)),
      hPull (forwardLp f),hNonsingular.ae (forward.coeFn_compLpL f)] with z hb hp hf
    change backwardLp (parentPull (forwardLp f)) z = _
    rw [hb,hp,hf]
    exact e.symm_apply_apply (f (center + L z))
  refine ⟨pull,hLiteral,?_⟩
  intro k jets hWeak slots out
  let inJets : Word → Lp A 2 flat := fun word => forwardLp (jets word)
  have hIn : OrderedWeakJets U k inJets :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet forward U k jets hWeak
  let parentOut : Word → Lp A 2 flatHat := fun word =>
    ∑ a : Fin word.length → Fin 4,
      (∏ j : Fin word.length,
        (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)) •
          parentPull (inJets (List.ofFn a))
  obtain ⟨C,hC,hForward,hBackward,hBound,hBackBound⟩ := hAll k
  have hParent : OrderedWeakJets Uhat k parentOut := by
    intro word i hi v hv hc hs
    exact ((hForward inJets).mp
      (fun word i hi v hv => hIn word i hi v hv.1 hv.2.1 hv.2.2))
        word i hi v ⟨hv,hc,hs⟩
  have hReturned :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet backward Uhat k parentOut hParent
  have hSlots := same_affine_tensor_slots_keep_every_ordered_weak_identity
    p L.toContinuousLinearMap Uhat k (fun word => backwardLp (parentOut word)) hReturned
  have hOut (word : Word) : slots (backwardLp (parentOut word)) = out word := by
    apply congrArg slots
    simp only [parentOut,map_sum,map_smul]
    rfl
  constructor
  · have hFun : (fun word => slots (backwardLp (parentOut word))) = out := funext hOut
    rw [←hFun]
    exact hSlots
  · rw [←hOut []]
    have h := congrArg backwardLp (hZero inJets)
    change backwardLp (parentOut []) = pull (jets []) at h
    rw [h]

/-- On an already admitted literal tensor read, the bounded normalized read
has exactly the original tensor with L in every argument. No inverse or
measurability of a newly reconstructed native tensor is used here. -/
theorem same_affine_completed_read_has_all_literal_tensor_slots
    (p : ℕ) (center : V) (L : V ≃L[ℝ] V) (U : Set V)
    (f : Lp (FullRead p) 2 ((volume : Measure V).restrict U))
    (fhat : Lp (FullRead p) 2
      ((volume : Measure V).restrict ((fun z : V => center + L z) ⁻¹' U)))
    (hRead : (fun z => fhat z) =ᵐ[(volume : Measure V).restrict
      ((fun z : V => center + L z) ⁻¹' U)] fun z => f (center + L z))
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hTensor : (fun z => f z) =ᵐ[(volume : Measure V).restrict U]
      fun z => fullTensorCoefficients p (T z)) :
    (fun z => (affineTensorSlotRead p L.toContinuousLinearMap).compLpL 2
      ((volume : Measure V).restrict ((fun z : V => center + L z) ⁻¹' U)) fhat z) =ᵐ[
        (volume : Measure V).restrict ((fun z : V => center + L z) ⁻¹' U)]
      fun z => fullTensorCoefficients p
        ((T (center + L z)).compContinuousLinearMap (fun _ => L.toContinuousLinearMap)) := by
  have hNonsingular :=
    same_original_affine_coordinate_is_nonsingular_on_its_actual_restrictions center L U
  filter_upwards [(affineTensorSlotRead p L.toContinuousLinearMap).coeFn_compLpL fhat,
    hRead,hNonsingular.ae hTensor] with z hs hr ht
  rw [hs,hr,ht]
  exact same_affine_tensor_read_is_the_literal_change_in_every_slot p L.toContinuousLinearMap _

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
