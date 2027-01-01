import Native790ActualLegs
import OriginalLengthInfimumCriterion
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem native790_actual_joined_twoSided (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle 𝓘(ℝ,E) E=>G z.proj z.2 z.2))
    (F : AxisNormalBox ≃L[ℝ] E) (V : Set E) (ov : IsOpen V) (a b : E)
    (ha : F.symm a∉normalAxis) (hb : F.symm b∉normalAxis)
    {l : ℝ} (path : ambientPathLength 𝓘(ℝ,E) G V a b l)
    (eps : ℝ) (he : 0<eps) :
    ∃ j,ambientPathLength 𝓘(ℝ,E) G {z|z∈V ∧ F.symm z∉normalAxis} a b j ∧ |j-l|<eps := by
  let I := 𝓘(ℝ,E)
  let e := PartialEquiv.refl E
  obtain ⟨L,order,len,reg⟩ := trueCompetitor_normalizedFiniteLegs I G cg V path
  let C := fun i : Fin L.length => F.symm ∘ L.get i
  have sc (i : Fin L.length) : ContDiff ℝ 1 (C i) :=
    F.symm.contDiff.comp (contMDiff_iff_contDiff.mp (reg _ (List.get_mem L i)).1)
  have inside (i : Fin L.length) (t : ℝ) : F (C i t)∈V := by
    obtain ⟨K,_,sub,ran⟩ := (reg _ (List.get_mem L i)).2
    simpa only [C,comp_apply,F.apply_symm_apply] using sub (ran ⟨t,rfl⟩)
  have ends := ambientPathLength_endpoints I path
  obtain ⟨w,ti,ta,tb,bd,av,ca,cb⟩ := native790_family_budget G cg F V ov L.length C sc inside
    (F.symm a) (F.symm b) (by simpa only [F.apply_symm_apply] using ends.1)
    (by simpa only [F.apply_symm_apply] using ends.2) ha hb eps he
  let k := fun c : ℝ→E=>shiftedCost I G e F.toContinuousLinearMap (rawPieceCutoff (F.symm ∘ c)) w
  have mid : ambientPathLength I G {z|z∈V ∧ F.symm z∉normalAxis}
      (a+normalOffset F.toContinuousLinearMap w) (b+normalOffset F.toContinuousLinearMap w) (L.map k).sum := by
    apply transportedOriginalLegs I G V _ (fun z=>z+normalOffset F.toContinuousLinearMap w) k order
    intro c hc
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    exact native790_shifted_leg G F V _ (contMDiff_iff_contDiff.mp (reg _ (List.get_mem L i)).1) w (ti i) (av i)
  have start := native790_connector_leg G F V a w (by simpa only [F.apply_symm_apply] using ta) ca
  have finish := ambientPathLength_reverse I G _ (native790_connector_leg G F V b w
    (by simpa only [F.apply_symm_apply] using tb) (fun s hs=>by
      have h := cb (1-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
      simpa only [sub_sub_cancel] using h))
  have base : (∑ i,physicalChartLength I G e (fun t=>F (C i t)))=l := by
    rw [←len,originalListSumFin]
    apply Finset.sum_congr rfl
    intro i _
    simp only [physicalChartLength,originalLegLen,C,comp_apply,F.apply_symm_apply]
    rfl
  rw [base] at bd
  have total : |connectorCost I G e F.toContinuousLinearMap (F.symm a) w+
      connectorCost I G e F.toContinuousLinearMap (F.symm b) w+(L.map k).sum-l|<eps := by
    rw [originalListSumFin]
    exact bd
  refine ⟨_,(start.join mid).join finish,?_⟩
  simpa only [add_assoc,add_comm,add_left_comm] using total
#print axioms native790_actual_joined_twoSided
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
