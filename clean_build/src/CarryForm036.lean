import PatchIndex036
import TopTest036
import NativeHomotopy036
import GridTests036
import TraceTerms036
import JoinedCells036
import SmoothPrimitive036
import AxisTranslation036
import VerticalAxis036
import SliceFrame036
import ConeDegree036
import Stokes22036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {N : Type v} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold (eu) ∞ N]

theorem pb_zero_at (a : NForm N k) {f : M → N} (hf : ContMDiff (eu) (eu) ∞ f)
    {p : M} (h : a.val (f p) = 0) : (pb hf k a).val p = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change a.val (f p) (mfderiv (eu) (eu) f p ∘ v) = 0
  rw [h]
  rfl

theorem pb_carried (e : PartialDiffeomorph (eu) (eu) M N ∞) (hs : e.source = univ)
    (he : ContMDiff (eu) (eu) ∞ e) (a : NForm N k)
    (K : Set M) (hc : IsClosed K) (ha : ∀ p, a.val p ≠ 0 → p ∈ e '' K) :
    supportF (pb he k a) ⊆ K := by
  refine closure_minimal ?_ hc
  intro p hp
  obtain ⟨q,hq,heq⟩ := ha (e p) (fun h => hp (pb_zero_at a he h))
  have hi := e.toPartialEquiv.injOn
  rw [show e.toPartialEquiv.source = univ from hs] at hi
  exact hi (mem_univ _) (mem_univ _) heq ▸ hq

theorem pair22_carried (a b : NForm M 2) {K : Set M} (ha : ∀ p, a.val p ≠ 0 → p ∈ K) :
    ∀ p, (pair22 a b).val p ≠ 0 → p ∈ K := by
  intro p hp
  apply ha
  intro hx
  apply hp
  apply ContinuousAlternatingMap.ext
  intro v
  change SC03.complexWedge₂₂ ((conjugate a).val p) (b.val p) v = 0
  have hh : (conjugate a).val p = 0 := by
    apply ContinuousAlternatingMap.ext
    intro u
    rw [conj_at,hx]
    exact star_zero _
  rw [hh]
  simp [SC03.complexWedge₂₂_apply]

#print axioms pb_zero_at
#print axioms pb_carried
#print axioms pair22_carried
end Knot036.Tail
end
