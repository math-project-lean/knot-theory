import CyclicProject036
import PushIn036
import FormExterior036
import NativeIterate036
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
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


open SC01 Manifold
open scoped Manifold
universe u v w
local notation "eu" => 𝓘(ℝ,Plane)
local notation "hc" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold hc ∞ M] [T2Space M]

variable {N : Type v} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold (eu) ∞ N]
  {k : ℕ}
local notation "HFm" => (fun r => ↥(NativeSmooth (M:=M) hc r))
local notation "PB" => nativeSmoothPullback
local notation "dr" => nativeD

theorem pb_equal_germ {f g : N → N} (hf : ContMDiff (eu) (eu) ∞ f)
    (hg : ContMDiff (eu) (eu) ∞ g) (a : NForm N k) (q : N) (h : f =ᶠ[𝓝 q] g) :
    (PB (eu) (eu) hf k a).val q = (PB (eu) (eu) hg k a).val q := by
  change (a.val (f q)).compContinuousLinearMap (mfderiv (eu) (eu) f q) =
    (a.val (g q)).compContinuousLinearMap (mfderiv (eu) (eu) g q)
  rw [h.mfderiv_eq]
  generalize ht : mfderiv (eu) (eu) g q = T
  have he := h.eq_of_nhds
  generalize g q = z at T he ⊢
  subst z
  rfl

theorem lift_closed (j : N → M) (hj : ContMDiff (eu) hc ∞ j)
    (hr : ∀ K : Set N, IsCompact K → ∃ F : M → N, ContMDiff hc (eu) ∞ F ∧
      ∀ q ∈ K, F ∘ j =ᶠ[𝓝 q] id) (a : NForm N k) (ha : dr (eu) k a = 0)
    (K : Set N) (hK : IsCompact K) :
    ∃ b : HFm k, dr hc k b = 0 ∧ ∀ q ∈ K, (PB hc (eu) hj k b).val q = a.val q := by
  obtain ⟨F,hF,h⟩ := hr K hK
  refine ⟨PB (eu) hc hF k a, ?_, ?_⟩
  · rw [← LinearMap.comp_apply, nativeD_pullback, LinearMap.comp_apply, ha,map_zero]
  intro q hq
  rw [← LinearMap.comp_apply, Knot036Recovered.comp]
  refine (pb_equal_germ (hF.comp hj) contMDiff_id a q (h q hq)).trans ?_
  rw [Knot036Recovered.identity]
  rfl

#print axioms pb_equal_germ
#print axioms lift_closed
end Knot036.Tail
end
