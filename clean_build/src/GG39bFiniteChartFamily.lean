import GG39bChartOverlap
import GG39bFiniteOrbitPartition

/-! Bounds for any specified finite smooth family in the original finite
charts. In particular this closes the finite positive-deck averages and their
guards in the unchanged P015 chart coordinates, without treating an orbit
union as if it were itself a single chart. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Set Function Topology Filter
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bFiniteChartFamily
open GG39bSquareCover GG39bNativeClosure GG39bFixedGrid

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {s : Set M}

def guarded (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (f : κ → M → ℝ)
    (i : ι) (j : κ) (x : M) : ℝ := p.guard i x * f j x

theorem guarded_smooth (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (f : κ → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j)) (i : ι) (j : κ) :
    ContMDiff I 𝓘(ℝ) ∞ (guarded e p f i j) := (p.guard_smooth i).mul (hf j)

theorem guarded_support (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (f : κ → M → ℝ) (i : ι) (j : κ) :
    tsupport (guarded e p f i j) ⊆ (e i).source :=
  tsupport_mul_subset_left.trans (p.guard_support i)

def coordinate (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (f : κ → M → ℝ) (ij : ι × κ) : F → ℝ :=
  GG39bNativeClosure.coordinate (e ij.1) (guarded e p f ij.1 ij.2)

theorem coordinate_compact [CompactSpace M] (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (f : κ → M → ℝ) (ij : ι × κ) :
    HasCompactSupport (coordinate e p f ij) :=
  GG39bNativeClosure.coordinate_compact _ _ (HasCompactSupport.of_compactSpace _)
    (guarded_support e p f ij.1 ij.2)

theorem coordinate_smooth [CompactSpace M] (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (f : κ → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j))
    (he : ∀ i, ContMDiffOn 𝓘(ℝ,F) I ∞ (e i).symm (e i).target) (ij : ι × κ) :
    ContDiff ℝ ∞ (coordinate e p f ij) :=
  GG39bNativeClosure.coordinate_smooth _ _ (HasCompactSupport.of_compactSpace _)
    (guarded_support e p f ij.1 ij.2) (guarded_smooth e p f hf ij.1 ij.2) (he ij.1)

theorem coordinate_eventuallyEq (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (f : κ → M → ℝ)
    (i : ι) (j : κ) (z : F) (hz : z ∈ (e i).target)
    (hx : (e i).symm z ∈ tsupport (p.scalar i)) :
    coordinate e p f (i,j) =ᶠ[𝓝 z] (fun y => f j ((e i).symm y)) := by
  have hg : ∀ᶠ x in 𝓝 ((e i).symm z), p.guard i x = 1 :=
    (p.guard_one_nhds i).filter_mono (nhds_le_nhdsSet hx)
  have hec : ContinuousAt (e i).symm z :=
    (e i).symm.continuousOn.continuousAt ((e i).open_target.mem_nhds hz)
  have hgc := Filter.Tendsto.eventually hec hg
  filter_upwards [hgc, (e i).open_target.mem_nhds hz] with y hy hyt
  simp [coordinate, GG39bNativeClosure.coordinate, hyt, guarded, hy]

theorem translated_eventuallyEq (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (f : κ → M → ℝ)
    (i : ι) (j : κ) (a : ℝ) (q : F × ℝ) (hz : q.1 ∈ (e i).target)
    (hx : (e i).symm q.1 ∈ tsupport (p.scalar i)) :
    chartTranslated (coordinate e p f (i,j)) a =ᶠ[𝓝 q]
      (fun y => f j ((e i).symm y.1) * translated a y.2) := by
  have h := (coordinate_eventuallyEq e p f i j q.1 hz hx).comp_tendsto
    (continuous_fst.continuousAt : ContinuousAt (Prod.fst : F × ℝ → F) q)
  filter_upwards [h] with y hy
  exact congrArg (fun r => r * translated a y.2) hy

theorem native_finite_order_bound [CompactSpace M]
    (e : ι → OpenPartialHomeomorph M F)
    (p : Data I M ι s (fun i => (e i).source)) (f : κ → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j))
    (he : ∀ i, ContMDiffOn 𝓘(ℝ,F) I ∞ (e i).symm (e i).target)
    (m k : ℕ) (hk : k ≤ m) (i : ι) (j : κ) (a : ℝ) (q : F × ℝ)
    (hz : q.1 ∈ (e i).target) (hx : (e i).symm q.1 ∈ tsupport (p.scalar i)) :
    ‖iteratedFDeriv ℝ k (fun y => f j ((e i).symm y.1) * translated a y.2) q‖ ≤
      chartDerivativeBound (coordinate e p f) m := by
  rw [← ((translated_eventuallyEq e p f i j a q hz hx).iteratedFDeriv ℝ k).eq_of_nhds]
  exact chartTranslated_derivative_bound (coordinate e p f)
    (coordinate_compact e p f) (coordinate_smooth e p f hf he) m k hk (i,j) a q

#print axioms native_finite_order_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bFiniteChartFamily
