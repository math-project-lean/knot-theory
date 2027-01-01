import SC25SupportChartPrism

/-! Ordinary/admissible comparison on literal convex subsets of an
original cap chart, using the same affine contraction on both complexes. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold P013SmoothPrism

def convexChartHomotopy (V : Set E4) (hV : Convex ℝ V) (b : V) :
    (ContinuousMap.id V).Homotopy (ContinuousMap.const V b) where
  toFun q := ⟨(1-q.1.val) • q.2.val + q.1.val • b.val,
    hV q.2.property b.property (sub_nonneg.mpr q.1.property.2) q.1.property.1
      (sub_add_cancel _ _)⟩
  continuous_toFun := by fun_prop
  map_zero_left := by intro y; apply Subtype.ext; simp
  map_one_left := by intro y; apply Subtype.ext; simp

theorem convexChartHomotopy_apply (V : Set E4) (hV : Convex ℝ V) (b : V)
    (q : unitInterval × V) :
    (convexChartHomotopy V hV b q).val =
      (1-q.1.val) • q.2.val + q.1.val • b.val := rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def chartDomainInclusion (p : SC01.Filled x d n) (V : Set E4)
    (hV : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) : C(V,SC01.Filled x d n) := by
  letI := capFilledChartedSpace x d n hn
  exact ⟨fun y => (extChartAt (𝓡∂4) p).symm y.val,
    (continuousOn_extChartAt_symm (I:=𝓡∂4) p).comp_continuous
      continuous_subtype_val (fun y => hV y.property)⟩

theorem chartDomainInclusion_source (p : SC01.Filled x d n) (V : Set E4)
    (hV : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) (y : V) :
    letI := capFilledChartedSpace x d n hn
    chartDomainInclusion x d n hn p V hV y ∈ (extChartAt (𝓡∂4) p).source := by
  letI := capFilledChartedSpace x d n hn
  exact (extChartAt (𝓡∂4) p).map_target (hV y.property)

theorem chartDomainInclusion_readback (p : SC01.Filled x d n) (V : Set E4)
    (hV : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) (y : V) :
    letI := capFilledChartedSpace x d n hn
    extChartAt (𝓡∂4) p (chartDomainInclusion x d n hn p V hV y) = y.val := by
  letI := capFilledChartedSpace x d n hn
  exact (extChartAt (𝓡∂4) p).right_inv (hV y.property)

theorem convex_chart_prism_extension (p : SC01.Filled x d n) (V : Set E4)
    (hV : Convex ℝ V) (b : V)
    (htarget : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) :
    letI := capFilledChartedSpace x d n hn
    ChartPrismExtension (𝓡∂4) (chartDomainInclusion x d n hn p V htarget)
      (convexChartHomotopy V hV b).toContinuousMap := by
  letI := capFilledChartedSpace x d n hn
  apply original_chart_prism_extension x d n hn p
    (chartDomainInclusion x d n hn p V htarget)
    (convexChartHomotopy V hV b).toContinuousMap
    (chartDomainInclusion_source x d n hn p V htarget)
    (fun z : E4 × ℝ => (1-z.2) • z.1 + z.2 • b.val)
  · fun_prop
  · intro q
    rw [chartDomainInclusion_readback, chartDomainInclusion_readback]
    rfl

theorem convex_chart_quasiIso (p : SC01.Filled x d n) (V : Set E4)
    (hV : Convex ℝ V) (b : V)
    (htarget : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) :
    QuasiIso (P013Local.absoluteInclusion x d n hn
      (chartDomainInclusion x d n hn p V htarget)) := by
  let ι := chartDomainInclusion x d n hn p V htarget
  let H := convexChartHomotopy V hV b
  have hE : ∀ (t : unitInterval) (y : V), y ∈ (∅ : Set V) → H (t,y) ∈ (∅ : Set V) := by
    intro t y hy
    exact hy.elim
  exact P022SelectedLocal.absolute_quasiIso x d n hn ∅ ι b H hE
    (P013Local.certificate x d n hn ∅ ι b H hE
      (convex_chart_prism_extension x d n hn p V hV b htarget))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
