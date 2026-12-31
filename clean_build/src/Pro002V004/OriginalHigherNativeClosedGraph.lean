import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.LinearIsometry

noncomputable section
open Set Function ContinuousLinearMap
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Pro002V004.OriginalHigherNativeClosedGraph

/-- A genuine high native solution for every vector in the complete low
solution-and-forcing space has a unique bounded linear choice. Its graph
is closed because the same faithful high zero read equals the given
continuous cutoff zero read. Thus boundedness is derived from actual
native admission, not added as a local regularity assumption. -/
theorem same_high_native_membership_supplies_the_unique_bounded_return
    {D High H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup High] [NormedSpace ℝ High] [CompleteSpace High]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (highZero : High →L[ℝ] H) (hFaithful : Injective highZero)
    (cutoffZero : D →L[ℝ] H)
    (hNative : ∀ z : D, ∃ high : High, highZero high = cutoffZero z) :
    ∃ R : D →L[ℝ] High,
      highZero.comp R = cutoffZero ∧
      (∀ R' : D →L[ℝ] High, highZero.comp R' = cutoffZero → R' = R) ∧
      ∀ (z : D) (high : High), highZero high = cutoffZero z →
        high = R z ∧ ‖high‖ ≤ ‖R‖ * ‖z‖ := by
  classical
  choose ret hRet using hNative
  let f : D →ₗ[ℝ] High :=
    { toFun := ret
      map_add' := by
        intro x y
        apply hFaithful
        simp only [map_add,hRet]
      map_smul' := by
        intro a x
        apply hFaithful
        simp only [map_smul,hRet,RingHom.id_apply] }
  have hRead (z : D) : highZero (f z) = cutoffZero z := hRet z
  have hGraph : (f.graph : Set (D × High)) =
      {p : D × High | highZero p.2 = cutoffZero p.1} := by
    ext p
    simp only [LinearMap.mem_graph_iff,Set.mem_setOf_eq]
    constructor
    · intro h
      rw [h,hRead]
    · intro h
      exact hFaithful (h.trans (hRead p.1).symm)
  have hClosed : IsClosed (f.graph : Set (D × High)) := by
    rw [hGraph]
    exact isClosed_eq (highZero.continuous.comp continuous_snd)
      (cutoffZero.continuous.comp continuous_fst)
  let R : D →L[ℝ] High := ⟨f,f.continuous_of_isClosed_graph hClosed⟩
  have hR : highZero.comp R = cutoffZero := by
    ext z
    exact hRead z
  refine ⟨R,hR,?_,?_⟩
  · intro R' hR'
    ext z
    apply hFaithful
    exact (congrArg (fun A : D →L[ℝ] H => A z) hR').trans (hRead z).symm
  · intro z high hHigh
    have hSame : high = R z := hFaithful (hHigh.trans (hRead z).symm)
    refine ⟨hSame,?_⟩
    rw [hSame]
    exact R.le_opNorm z

/-- The preceding construction applies directly to a supplied closed
linear relation between the original low solution and its higher forcing.
The same cutoff map is restricted to that relation, and its resulting
operator norm is one fixed local constant. -/
theorem same_closed_solution_relation_has_one_native_high_return_bound
    {Data High H : Type*}
    [NormedAddCommGroup Data] [NormedSpace ℝ Data] [CompleteSpace Data]
    [NormedAddCommGroup High] [NormedSpace ℝ High] [CompleteSpace High]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : Submodule ℝ Data) (hD : IsClosed (D : Set Data))
    (highZero : High →L[ℝ] H) (hFaithful : Injective highZero)
    (cutoffZero : Data →L[ℝ] H)
    (hNative : ∀ z : D, ∃ high : High, highZero high = cutoffZero z.val) :
    ∃ R : D →L[ℝ] High,
      highZero.comp R = cutoffZero.comp D.subtypeL ∧
      (∀ R' : D →L[ℝ] High,
        highZero.comp R' = cutoffZero.comp D.subtypeL → R' = R) ∧
      ∀ (z : D) (high : High), highZero high = cutoffZero z.val →
        high = R z ∧ ‖high‖ ≤ ‖R‖ * ‖z‖ := by
  letI : CompleteSpace D := hD.completeSpace_coe
  exact same_high_native_membership_supplies_the_unique_bounded_return
    highZero hFaithful (cutoffZero.comp D.subtypeL) hNative

/-- Once actual strip translations are supplied as isometries, transporting
the same bounded high return preserves its one fixed norm bound. The
translation identities themselves are separate geometric facts; no
uniform analytic constant is assumed here. -/
theorem same_native_return_keeps_its_bound_under_actual_isometric_translations
    {D D' High High' : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup D'] [NormedSpace ℝ D']
    [NormedAddCommGroup High] [NormedSpace ℝ High]
    [NormedAddCommGroup High'] [NormedSpace ℝ High']
    (R : D →L[ℝ] High) (sourceShift : D' ≃ₗᵢ[ℝ] D)
    (highShift : High ≃ₗᵢ[ℝ] High') :
    let shifted := highShift.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (R.comp sourceShift.toContinuousLinearEquiv.toContinuousLinearMap)
    (∀ z : D', shifted z = highShift (R (sourceShift z))) ∧
      (∀ z : D', ‖shifted z‖ ≤ ‖R‖ * ‖z‖) ∧ ‖shifted‖ ≤ ‖R‖ := by
  intro shifted
  have hBound (z : D') : ‖shifted z‖ ≤ ‖R‖ * ‖z‖ := by
    change ‖highShift (R (sourceShift z))‖ ≤ _
    rw [highShift.norm_map]
    exact (R.le_opNorm (sourceShift z)).trans_eq (by rw [sourceShift.norm_map])
  exact ⟨fun _ => rfl,hBound,shifted.opNorm_le_bound (norm_nonneg R) hBound⟩

#print axioms same_high_native_membership_supplies_the_unique_bounded_return
#print axioms same_closed_solution_relation_has_one_native_high_return_bound
#print axioms same_native_return_keeps_its_bound_under_actual_isometric_translations
end Pro002V004.OriginalHigherNativeClosedGraph
end
