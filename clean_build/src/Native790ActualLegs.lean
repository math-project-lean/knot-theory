import Native790FamilyBudget
import OriginalJoinedTransformed
import GloballyRegularOriginalLegs
import FullCapIntrinsicMetricLaws
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem native790_shifted_leg (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (F : AxisNormalBox ≃L[ℝ] E) (V : Set E) (c : ℝ→E) (sc : ContDiff ℝ 1 c) (w : AxisNormalPlane)
    (tube : ∀ t,F (rawPieceCutoff (F.symm ∘ c) t)+normalOffset F.toContinuousLinearMap w∈V)
    (avoid : ∀ t∈Icc (0:ℝ) 1,rawPieceCutoff (F.symm ∘ c) t+(0,w)∉normalAxis) :
    ambientPathLength 𝓘(ℝ,E) G {z|z∈V ∧ F.symm z∉normalAxis}
      (c 0+normalOffset F.toContinuousLinearMap w) (c 1+normalOffset F.toContinuousLinearMap w)
      (shiftedCost 𝓘(ℝ,E) G (PartialEquiv.refl E) F.toContinuousLinearMap (rawPieceCutoff (F.symm ∘ c)) w) := by
  let γ := fun t=>F (rawPieceCutoff (F.symm ∘ c) t)+normalOffset F.toContinuousLinearMap w
  have sm : ContDiff ℝ 1 γ := (F.contDiff.comp
    (rawPieceCutoff_global _ (fun t _=>((F.symm.contDiff.comp sc).contDiffAt)))).add contDiff_const
  have ins : MapsTo γ (Icc (0:ℝ) 1) {z|z∈V ∧ F.symm z∉normalAxis} := by
    intro t ht
    refine ⟨tube t,?_⟩
    simpa only [γ,normalOffset,ContinuousLinearEquiv.coe_coe,←map_add,F.symm_apply_apply] using avoid t ht
  have leg := ambientPathLength.leg (I:=𝓘(ℝ,E)) (G:=G) γ (fun t _=>sm.contMDiff t) ins
  have e0 : γ 0=c 0+normalOffset F.toContinuousLinearMap w := by
    simp [γ,rawPieceCutoff,Real.smoothTransition.zero]
  have e1 : γ 1=c 1+normalOffset F.toContinuousLinearMap w := by
    simp [γ,rawPieceCutoff,Real.smoothTransition.one]
  rw [e0,e1] at leg
  exact leg
 theorem native790_connector_leg (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (F : AxisNormalBox ≃L[ℝ] E) (V : Set E) (a : E) (w : AxisNormalPlane)
    (tube : ∀ t,connectorCutoffCoordinate a (normalOffset F.toContinuousLinearMap) w t∈V)
    (avoid : ∀ s∈Icc (0:ℝ) 1,F.symm a+s • (0,w)∉normalAxis) :
    ambientPathLength 𝓘(ℝ,E) G {z|z∈V ∧ F.symm z∉normalAxis} a
      (a+normalOffset F.toContinuousLinearMap w)
      (connectorCost 𝓘(ℝ,E) G (PartialEquiv.refl E) F.toContinuousLinearMap (F.symm a) w) := by
  let γ := connectorCutoffCoordinate a (normalOffset F.toContinuousLinearMap) w
  have sm : ContDiff ℝ 1 γ := contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  have ins : MapsTo γ (Icc (0:ℝ) 1) {z|z∈V ∧ F.symm z∉normalAxis} := by
    intro t _
    refine ⟨tube t,?_⟩
    have h := avoid (Real.smoothTransition t) ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
    simpa only [γ,connectorCutoffCoordinate,normalOffset,ContinuousLinearEquiv.coe_coe,map_add,map_smul,F.symm_apply_apply] using h
  have leg := ambientPathLength.leg (I:=𝓘(ℝ,E)) (G:=G) γ (fun t _=>sm.contMDiff t) ins
  have e0 : γ 0=a := by simp [γ,connectorCutoffCoordinate,Real.smoothTransition.zero]
  have e1 : γ 1=a+normalOffset F.toContinuousLinearMap w := by simp [γ,connectorCutoffCoordinate,Real.smoothTransition.one]
  rw [e0,e1] at leg
  have cost : connectorCost 𝓘(ℝ,E) G (PartialEquiv.refl E) F.toContinuousLinearMap (F.symm a) w =
      ∫ t in (0:ℝ)..1,ambientSpeed 𝓘(ℝ,E) G γ t := by
    unfold connectorCost physicalChartLength
    simp only [ContinuousLinearEquiv.coe_coe,F.apply_symm_apply]
    rfl
  rw [cost]
  exact leg
#print axioms native790_shifted_leg
#print axioms native790_connector_leg
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
