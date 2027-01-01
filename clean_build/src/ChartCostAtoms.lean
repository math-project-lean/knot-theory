import OriginalArbitraryTranslationLength
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
def physicalChartLength (G : ∀ x : M,TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (e : PartialEquiv M E) (γ : ℝ→E) : ℝ := ∫ t in (0:ℝ)..1,ambientSpeed I G (fun s=>e.symm (γ s)) t
def normalOffset (F : AxisNormalBox →L[ℝ] E) (w : AxisNormalPlane) : E := F (0,w)
def connectorCost (G : ∀ x : M,TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (e : PartialEquiv M E) (F : AxisNormalBox →L[ℝ] E) (a : AxisNormalBox) (w : AxisNormalPlane) : ℝ :=
  physicalChartLength I G e (connectorCutoffCoordinate (F a) (normalOffset F) w)
def shiftedCost (G : ∀ x : M,TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (e : PartialEquiv M E) (F : AxisNormalBox →L[ℝ] E) (c : ℝ→AxisNormalBox) (w : AxisNormalPlane) : ℝ :=
  physicalChartLength I G e (fun t=>F (c t)+normalOffset F w)
theorem connectorCost_zero (G : ∀ x : M,TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (e : PartialEquiv M E) (F : AxisNormalBox →L[ℝ] E) (a : AxisNormalBox) : connectorCost I G e F a 0=0 := by
  have h : normalOffset F 0=0 := F.map_zero
  unfold connectorCost physicalChartLength connectorCutoffCoordinate
  simp only [h,smul_zero,add_zero]
  exact actualConstantPhysicalLength_zero I G _
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem shiftedCost_zero (G : ∀ x : M,TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (e : PartialEquiv M E) (F : AxisNormalBox →L[ℝ] E) (c : ℝ→AxisNormalBox) :
    shiftedCost I G e F c 0=physicalChartLength I G e (fun t=>F (c t)) := by
  unfold shiftedCost
  have h : normalOffset F 0=0 := F.map_zero
  simp only [h,add_zero]
variable (G : ∀ x : M,TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : PartialEquiv M E) (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (ud : UniqueMDiffOn 𝓘(ℝ,E) e.target) (F : AxisNormalBox →L[ℝ] E)
private theorem contAt_ball_local (f : AxisNormalPlane → ℝ) {R:ℝ} (hr:0<R)
    (h : Continuous (fun w : Metric.ball (0:AxisNormalPlane) R=>f w.val)) : ContinuousAt f 0 := by
  have h0 : (0:AxisNormalPlane)∈Metric.ball 0 R := Metric.mem_ball_self hr
  have within : ContinuousWithinAt f (Metric.ball (0:AxisNormalPlane) R) 0 := by
    apply (continuousWithinAt_iff_continuousAt_domRestrict f h0).2
    change ContinuousAt (fun w : Metric.ball (0:AxisNormalPlane) R=>f w.val)
      (⟨(0:AxisNormalPlane),h0⟩ : Metric.ball (0:AxisNormalPlane) R)
    exact h.continuousAt
  exact within.continuousAt (Metric.ball_mem_nhds _ hr)
include cg hi ud in
theorem connectorCost_contAt (a : AxisNormalBox) (R : ℝ) (hr : 0<R)
    (tube : ∀ w∈Metric.ball (0:AxisNormalPlane) R,∀ t,connectorCutoffCoordinate (F a) (normalOffset F) w t∈e.target) :
    ContinuousAt (connectorCost I G e F a) 0 := by
  apply contAt_ball_local _ hr
  have co : Continuous (fun w : Metric.ball (0:AxisNormalPlane) R=>normalOffset F w.val) :=
    F.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  exact actualConnectorPhysicalLength_continuous I G cg e hi ud (F a) _ co (fun w=>tube w.val w.property)
include cg hi ud in
theorem shiftedCost_contAt (c : ℝ→AxisNormalBox) (sc : ContDiff ℝ 1 c) (R : ℝ) (hr : 0<R)
    (tube : ∀ w∈Metric.ball (0:AxisNormalPlane) R,∀ t,F (c t)+normalOffset F w∈e.target) :
    ContinuousAt (shiftedCost I G e F c) 0 := by
  apply contAt_ball_local _ hr
  have co : Continuous (fun w : Metric.ball (0:AxisNormalPlane) R=>normalOffset F w.val) :=
    F.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  exact originalTranslatedC1Length_continuous I G cg e hi ud _ (F.contDiff.comp sc) _ co (fun w=>tube w.val w.property)
#print axioms connectorCost_contAt
#print axioms shiftedCost_contAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
