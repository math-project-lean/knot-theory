import GG39bNativeChartClosure

/-! Cross-chart finite derivative bounds on the genuine nested finite cover.
No new coordinate maps are chosen: each guarded function uses the specified
native chart, and near the inner support all jets are exactly those of the
original scalar in that same coordinate chart. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Set Function Topology Filter
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bChartOverlap
open GG39bSquareCover GG39bNativeClosure GG39bFixedGrid

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {s : Set M}

def guarded (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (i j : ι) (x : M) : ℝ :=
  p.guard i x * p.scalar j x

theorem guarded_smooth (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (i j : ι) :
    ContMDiff I 𝓘(ℝ) ∞ (guarded e p i j) :=
  (p.guard_smooth i).mul (p.smooth j)

theorem guarded_support (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (i j : ι) :
    tsupport (guarded e p i j) ⊆ (e i).source :=
  tsupport_mul_subset_left.trans (p.guard_support i)

def overlapCoordinate (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (ij : ι × ι) : F → ℝ :=
  coordinate (e ij.1) (guarded e p ij.1 ij.2)

theorem overlapCoordinate_compact [CompactSpace M]
    (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (ij : ι × ι) :
    HasCompactSupport (overlapCoordinate e p ij) :=
  coordinate_compact _ _ (HasCompactSupport.of_compactSpace _)
    (guarded_support e p ij.1 ij.2)

theorem overlapCoordinate_smooth [CompactSpace M]
    (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source))
    (he : ∀ i, ContMDiffOn 𝓘(ℝ,F) I ∞ (e i).symm (e i).target) (ij : ι × ι) :
    ContDiff ℝ ∞ (overlapCoordinate e p ij) :=
  coordinate_smooth _ _ (HasCompactSupport.of_compactSpace _)
    (guarded_support e p ij.1 ij.2) (guarded_smooth e p ij.1 ij.2) (he ij.1)

/-- The extension agrees in a neighborhood, hence has the exact same complete
finite jet as the original native scalar pulled back by the original chart. -/
theorem overlapCoordinate_eventuallyEq (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (i j : ι)
    (z : F) (hz : z ∈ (e i).target) (hx : (e i).symm z ∈ tsupport (p.scalar i)) :
    overlapCoordinate e p (i,j) =ᶠ[𝓝 z] (fun y => p.scalar j ((e i).symm y)) := by
  have hg : ∀ᶠ x in 𝓝 ((e i).symm z), p.guard i x = 1 :=
    (p.guard_one_nhds i).filter_mono (nhds_le_nhdsSet hx)
  have hec : ContinuousAt (e i).symm z :=
    (e i).symm.continuousOn.continuousAt ((e i).open_target.mem_nhds hz)
  have hgc := Filter.Tendsto.eventually hec hg
  filter_upwards [hgc, (e i).open_target.mem_nhds hz] with y hy hyt
  simp [overlapCoordinate, coordinate, hyt, guarded, hy]

theorem overlapCoordinate_jet_eq (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (i j : ι)
    (z : F) (hz : z ∈ (e i).target) (hx : (e i).symm z ∈ tsupport (p.scalar i))
    (k : ℕ) :
    iteratedFDeriv ℝ k (overlapCoordinate e p (i,j)) z =
      iteratedFDeriv ℝ k (fun y => p.scalar j ((e i).symm y)) z :=
  ((overlapCoordinate_eventuallyEq e p i j z hz hx).iteratedFDeriv ℝ k).eq_of_nhds

theorem overlapTranslated_eventuallyEq (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (i j : ι)
    (a : ℝ) (q : F × ℝ) (hz : q.1 ∈ (e i).target)
    (hx : (e i).symm q.1 ∈ tsupport (p.scalar i)) :
    chartTranslated (overlapCoordinate e p (i,j)) a =ᶠ[𝓝 q]
      (fun y => p.scalar j ((e i).symm y.1) * translated a y.2) := by
  have h := (overlapCoordinate_eventuallyEq e p i j q.1 hz hx).comp_tendsto
    (continuous_fst.continuousAt : ContinuousAt (Prod.fst : F × ℝ → F) q)
  filter_upwards [h] with y hy
  exact congrArg (fun r => r * translated a y.2) hy

theorem native_overlap_finite_order_bound [CompactSpace M]
    (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source))
    (he : ∀ i, ContMDiffOn 𝓘(ℝ,F) I ∞ (e i).symm (e i).target)
    (m k : ℕ) (hk : k ≤ m) (i j : ι) (a : ℝ) (q : F × ℝ)
    (hz : q.1 ∈ (e i).target) (hx : (e i).symm q.1 ∈ tsupport (p.scalar i)) :
    ‖iteratedFDeriv ℝ k
      (fun y => p.scalar j ((e i).symm y.1) * translated a y.2) q‖ ≤
      chartDerivativeBound (overlapCoordinate e p) m := by
  rw [← ((overlapTranslated_eventuallyEq e p i j a q hz hx).iteratedFDeriv ℝ k).eq_of_nhds]
  exact chartTranslated_derivative_bound (overlapCoordinate e p)
    (overlapCoordinate_compact e p) (overlapCoordinate_smooth e p he) m k hk (i,j) a q

#print axioms native_overlap_finite_order_bound
#print axioms overlapCoordinate_jet_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bChartOverlap
