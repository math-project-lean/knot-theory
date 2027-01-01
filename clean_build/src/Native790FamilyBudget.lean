import Physical727TubeTwoSided
import Incoming712RawFamilyTube
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem native790_family_budget
    (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle 𝓘(ℝ,E) E=>G z.proj z.2 z.2))
    (F : AxisNormalBox ≃L[ℝ] E) (V : Set E) (ov : IsOpen V)
    (m:ℕ) (c : Fin m → ℝ → AxisNormalBox) (sc : ∀ i,ContDiff ℝ 1 (c i))
    (inside : ∀ i t,F (c i t)∈V) (p q : AxisNormalBox)
    (pin : F p∈V) (qin : F q∈V) (hp : p∉normalAxis) (hq : q∉normalAxis)
    (eps : ℝ) (he : 0<eps) :
    let I := 𝓘(ℝ,E)
    let e := PartialEquiv.refl E
    ∃ w : AxisNormalPlane,
      (∀ i t,F (rawPieceCutoff (c i) t)+normalOffset F.toContinuousLinearMap w∈V) ∧
      (∀ t,connectorCutoffCoordinate (F p) (normalOffset F.toContinuousLinearMap) w t∈V) ∧
      (∀ t,connectorCutoffCoordinate (F q) (normalOffset F.toContinuousLinearMap) w t∈V) ∧
      |connectorCost I G e F.toContinuousLinearMap p w + connectorCost I G e F.toContinuousLinearMap q w +
        (∑ i,shiftedCost I G e F.toContinuousLinearMap (rawPieceCutoff (c i)) w) -
        (∑ i,physicalChartLength I G e (fun t=>F (c i t)))|<eps ∧
      (∀ i,∀ t∈Icc (0:ℝ) 1,rawPieceCutoff (c i) t+(0,w)∉normalAxis) ∧
      (∀ t∈Icc (0:ℝ) 1,p+t • (0,w)∉normalAxis) ∧
      (∀ t∈Icc (0:ℝ) 1,q+(1-t) • (0,w)∉normalAxis) := by
  let I := 𝓘(ℝ,E)
  let e := PartialEquiv.refl E
  obtain ⟨R,hr,tube⟩ := rawFiniteFamily_uniformTube F.toContinuousLinearMap V ov m c
    (fun i=>(sc i).continuous.continuousOn) (fun i t _=>inside i t) p q pin qin
  obtain ⟨w,hw,bd,av,cp,cq⟩ := true727C1AxisTwoSided I G cg e
    contMDiff_id.contMDiffOn uniqueMDiffOn_univ F.toContinuousLinearMap m
    (fun i=>rawPieceCutoff (c i)) (fun i=>rawPieceCutoff_global _ (fun t _=>(sc i).contDiffAt))
    p q hp hq R hr (fun _ _=>⟨fun _ _=>mem_univ _,fun _=>mem_univ _,fun _=>mem_univ _⟩) eps he
  have eqi (i : Fin m) :
      physicalChartLength I G e (fun t=>F (rawPieceCutoff (c i) t)) =
      physicalChartLength I G e (fun t=>F (c i t)) := by
    exact smoothReparam_physicalLength_eq I G cg (fun t=>F (c i t))
      (fun t _=>((F.contDiff.comp (sc i)).contMDiff) t)
  have eqsum := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun i _=>eqi i)
  simp only [ContinuousLinearEquiv.coe_coe] at bd
  rw [eqsum] at bd
  obtain ⟨ti,ta,tb⟩ := tube w (by simpa only [Metric.mem_ball,dist_zero_right] using hw)
  exact ⟨w,ti,ta,tb,bd,av,cp,cq⟩
#print axioms native790_family_budget
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
