import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02OpenFiberwiseStar
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y]
def fiberScale (a : ℝ × TangentBundle I Y) : TangentBundle I Y := ⟨a.2.proj,a.1 • a.2.2⟩
theorem continuous_fiberScale : Continuous (fiberScale (I:=I) (Y:=Y)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let e := trivializationAt E (TangentSpace I) a.2.proj
  have hc := (FiberBundle.continuousAt_totalSpace E (Prod.snd : ℝ × TangentBundle I Y → TangentBundle I Y)).mp (continuous_snd.continuousAt (x:=a))
  apply (FiberBundle.continuousAt_totalSpace E _).mpr
  refine ⟨hc.1,?_⟩
  apply (continuousAt_fst.smul hc.2).congr_of_eventuallyEq
  have h0 : a.2.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  filter_upwards [hc.1.preimage_mem_nhds (e.open_baseSet.mem_nhds h0)] with x hx
  change (e ⟨x.2.proj,x.1 • x.2.2⟩).2 = x.1 • (e x.2).2
  rw [←Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx,←Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx,map_smul]
#print axioms continuous_fiberScale
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
