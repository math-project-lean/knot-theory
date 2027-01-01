import Lean.Util.CollectAxioms
import P043EuclideanMetricPullback
import P037DiffeomorphicNativeAtlas

/-! Exact Levi-Civita naturality for two actual native manifold covers.
The fixed model dimension is supplied explicitly to the already checked
Euclidean coefficient pullback, before introducing source tensor fibres. -/
open Lean Elab Command

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalFlatLocalEnergy
open P037NativeAtlas
universe v w w' a b
variable
  {M N : Type v} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type b} [TopologicalSpace H'] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') {m : ℕ} {ι κ : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (D : κ→PartialDiffeomorph J 𝓘(ℝ,NativeE m) N (NativeE m) ∞)
  (newcovers : ∀p : N,∃j,p∈(D j).source)
variable (metricOld : NativeMetricData (M:=M) (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) (metricNew : NativeMetricData (M:=N) (P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)) (i : ι) (j : κ)
variable (f : NativeE m→NativeE m) (U : Set (NativeE m)) (hU : IsOpen U)
  (hUi : U⊆((P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)).domain i) (hmap : MapsTo f U (((P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)).domain j))
  (hf : ContDiffOn ℝ ∞ f U)
  (hmetric : ∀(z : NativeE m),z∈U→∀(v w : NativeE m),
    NativeMetricData.tensor (M:=N) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)) metricNew j (f z) (fderiv ℝ f z v) (fderiv ℝ f z w)=
      NativeMetricData.tensor (M:=M) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) metricOld i z v w)

include metricOld metricNew hU hUi hmap hf hmetric in
theorem lc_pullback (z : NativeE m) (hz : z∈U) (v w : NativeE m) :
    fderiv ℝ f z ((P043EuclideanMetricPullback.coefficient (m:=m) (NativeMetricData.tensor (M:=M) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) metricOld i)) z v w)=fderiv ℝ (fderiv ℝ f) z v w+
      (P043EuclideanMetricPullback.coefficient (m:=m) (NativeMetricData.tensor (M:=N) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)) metricNew j)) (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) := by
  refine P043EuclideanMetricPullback.coefficient_pullback (m:=m)
    (NativeMetricData.tensor (M:=M) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) metricOld i)
    (NativeMetricData.tensor (M:=N) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)) metricNew j) f z ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v w
  ·
    exact hf.contDiffAt (hU.mem_nhds hz)
  ·
    exact (NativeMetricData.smooth (M:=M) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) metricOld i).contDiffAt
      ((((P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)).domain_open i).mem_nhds (hUi hz))
  ·
    exact (NativeMetricData.smooth (M:=N) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)) metricNew j).contDiffAt
      ((((P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)).domain_open j).mem_nhds (hmap hz))
  · exact NativeMetricData.symmetric (M:=M) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) metricOld i z (hUi hz)
  · exact NativeMetricData.positive (M:=M) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) metricOld i z (hUi hz)
  · filter_upwards [(((P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)).domain_open j).mem_nhds (hmap hz)] with y hy
    exact NativeMetricData.symmetric (M:=N) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)) metricNew j y hy
  · exact NativeMetricData.positive (M:=N) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)) metricNew j (f z) (hmap hz)
  ·
    filter_upwards [hU.mem_nhds hz] with y hy
    exact hmetric y hy

#print lc_pullback
#print axioms P037NativeAtlas.ofDiffeomorphicCover
#print axioms P043EuclideanMetricPullback.coefficient_pullback
#print axioms lc_pullback
run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let axs ← Lean.collectAxioms ``lc_pullback
  let bad := axs.filter (fun a => !allowed.contains a)
  unless bad.isEmpty do
    throwError "Forbidden recursive axioms for lc_pullback: {bad}"
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalFlatLocalEnergy
