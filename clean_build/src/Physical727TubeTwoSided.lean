import Arbitrary727NormalTwoSided
import ChartCostAtoms
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem true727C1AxisTwoSided
    (G : ∀ x : M,TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : PartialEquiv M E) (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (ud : UniqueMDiffOn 𝓘(ℝ,E) e.target)
    (F : AxisNormalBox →L[ℝ] E) (m : ℕ) (c : Fin m → ℝ → AxisNormalBox)
    (sc : ∀ i,ContDiff ℝ 1 (c i)) (p q : AxisNormalBox) (hp : p∉normalAxis) (hq : q∉normalAxis)
    (R : ℝ) (hR : 0<R)
    (tube : ∀ w∈Metric.ball (0:AxisNormalPlane) R,
      (∀ i t,F (c i t)+normalOffset F w∈e.target) ∧
      (∀ t,connectorCutoffCoordinate (F p) (normalOffset F) w t∈e.target) ∧
      (∀ t,connectorCutoffCoordinate (F q) (normalOffset F) w t∈e.target))
    (eps : ℝ) (he : 0<eps) :
    ∃ w : AxisNormalPlane, ‖w‖<R ∧
      |connectorCost I G e F p w + connectorCost I G e F q w + (∑ i,shiftedCost I G e F (c i) w) -
        (∑ i,physicalChartLength I G e (fun t=>F (c i t)))|<eps ∧
      (∀ i,∀ t∈Icc (0:ℝ) 1,c i t+(0,w)∉normalAxis) ∧
      (∀ t∈Icc (0:ℝ) 1,p+t • (0,w)∉normalAxis) ∧
      (∀ t∈Icc (0:ℝ) 1,q+(1-t) • (0,w)∉normalAxis) := by
  let cost := fun w => connectorCost I G e F p w + connectorCost I G e F q w + ∑ i,shiftedCost I G e F (c i) w
  have cp := connectorCost_contAt I G cg e hi ud F p R hR (fun w hw=> (tube w hw).2.1)
  have cq := connectorCost_contAt I G cg e hi ud F q R hR (fun w hw=> (tube w hw).2.2)
  have cls (i : Fin m) : ContinuousAt (shiftedCost I G e F (c i)) 0 :=
    shiftedCost_contAt I G cg e hi ud F _ (sc i) R hR (fun w hw=> (tube w hw).1 i)
  have sums (s : Finset (Fin m)) : ContinuousAt (fun w : AxisNormalPlane=>∑ i ∈ s,shiftedCost I G e F (c i) w) 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuousAt_const : ContinuousAt (fun _ : AxisNormalPlane=>(0:ℝ)) 0)
    | insert i s hi ih => simpa only [Finset.sum_insert hi,Pi.add_def] using (cls i).add ih
  have total : ContinuousAt cost 0 := by
    simpa only [cost,Pi.add_def] using (cp.add cq).add (sums Finset.univ)
  have normals (i : Fin m) : DifferentiableOn ℝ (fun t=>(c i t).2) (Icc 0 1) :=
    ((sc i).snd.differentiable (by simp)).differentiableOn
  obtain ⟨w,hw,bd,ea,eb,ec⟩ := arbitrary727NormalCurveTwoSided m c normals p q hp hq cost total R eps hR he
  have e0 : cost 0 = ∑ i,physicalChartLength I G e (fun t=>F (c i t)) := by
    simp only [cost,connectorCost_zero,shiftedCost_zero,zero_add]
  rw [e0] at bd
  exact ⟨w,hw,bd,ea,eb,ec⟩
#print axioms true727C1AxisTwoSided
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
