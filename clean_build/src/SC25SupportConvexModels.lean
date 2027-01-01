import SC25SupportConvexComparison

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
open SourceCapFilledChartedSpace P013SmoothPrism

def convexModelHomotopy (V : Set E4) (hV : Convex ℝ V)
    {X : Type} [TopologicalSpace X] (e : X ≃ₜ V) (b : V) :
    (ContinuousMap.id X).Homotopy (ContinuousMap.const X (e.symm b)) where
  toFun q := e.symm (convexChartHomotopy V hV b (q.1,e q.2))
  continuous_toFun := e.symm.continuous.comp
    ((convexChartHomotopy V hV b).continuous.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  map_zero_left := by intro y; simp
  map_one_left := by intro y; simp

theorem convexModelHomotopy_readback (V : Set E4) (hV : Convex ℝ V)
    {X : Type} [TopologicalSpace X] (e : X ≃ₜ V) (b : V) (q : unitInterval × X) :
    (e (convexModelHomotopy V hV e b q)).val =
      (1-q.1.val) • (e q.2).val + q.1.val • b.val := by
  change (e (e.symm (convexChartHomotopy V hV b (q.1,e q.2)))).val = _
  rw [e.apply_symm_apply]
  rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem convex_chart_model_quasiIso {X : Type} [TopologicalSpace X]
    (ι : C(X,SC01.Filled x d n))
    (p : SC01.Filled x d n) (V : Set E4) (hV : Convex ℝ V) (e : X ≃ₜ V) (b : V)
    (htarget : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target)
    (hι : ∀ y, ι y = chartDomainInclusion x d n hn p V htarget (e y)) :
    QuasiIso (P013Local.absoluteInclusion x d n hn ι) := by
  letI := capFilledChartedSpace x d n hn
  let H := convexModelHomotopy V hV e b
  have hE : ∀ (t : unitInterval) (y : X), y ∈ (∅ : Set X) → H (t,y) ∈ (∅ : Set X) := by
    intro t y hy
    exact hy.elim
  have hsrc : ∀ y, ι y ∈ (extChartAt (𝓡∂4) p).source := by
    intro y
    rw [hι]
    exact chartDomainInclusion_source x d n hn p V htarget (e y)
  have hr : ∀ y, extChartAt (𝓡∂4) p (ι y) = (e y).val := by
    intro y
    rw [hι]
    exact chartDomainInclusion_readback x d n hn p V htarget (e y)
  have he : ChartPrismExtension (𝓡∂4) ι H.toContinuousMap := by
    apply original_chart_prism_extension x d n hn p ι H.toContinuousMap hsrc
      (fun z : E4 × ℝ => (1-z.2) • z.1 + z.2 • b.val)
    · fun_prop
    · intro q
      rw [hr, hr]
      exact (convexModelHomotopy_readback V hV e b q).symm
  exact P022SelectedLocal.absolute_quasiIso x d n hn ∅ ι (e.symm b) H hE
    (P013Local.certificate x d n hn ∅ ι (e.symm b) H hE he)

/-- Empty intersections have their exact empty singular chain complex. -/
theorem empty_local_quasiIso {X : Type} [TopologicalSpace X] [IsEmpty X]
    (ι : C(X,SC01.Filled x d n)) :
    QuasiIso (P013Local.absoluteInclusion x d n hn ι) :=
  (P022SelectedLocal.emptyAbsoluteEquiv x d n hn ∅ ι).quasiIso_hom

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
