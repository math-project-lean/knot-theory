import InternalSmooth036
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
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


open SC01
open Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {N : Type v} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold (eu) ∞ N]
variable (c : PartialDiffeomorph (eu) (eu) N M ∞) (hc : c.source = univ)

variable [T2Space M] {X : Type*} [AddCommGroup X] [Module ℂ X]

def interior_push (g : X →ₗ[ℂ] NForm N k)
    (K : Set N) (hK : IsCompact K) (ha : ∀ v q, (g v).val q ≠ 0 → q ∈ K) :
    X →ₗ[ℂ] NForm M k where
  toFun v := ⟨_, internal_smooth c hc (g v) K hK (ha v)⟩
  map_add' u v := by
    apply Subtype.ext
    funext q
    change internal c hc (g (u+v)) q = internal c hc (g u) q + internal c hc (g v) q
    rw [map_add]
    unfold internal
    split
    · exact ContinuousAlternatingMap.ext fun _ => rfl
    rw [zero_add]
  map_smul' r v := by
    apply Subtype.ext
    funext q
    change internal c hc (g (r • v)) q = r • internal c hc (g v) q
    rw [map_smul]
    unfold internal
    split
    · exact ContinuousAlternatingMap.ext fun _ => rfl
    apply ContinuousAlternatingMap.ext
    intro w
    change (0:ℂ) = r • (0:ℂ)
    rw [smul_zero]

theorem interior_location (g : X →ₗ[ℂ] NForm N k) (K : Set N) (hK : IsCompact K)
    (ha : ∀ v q, (g v).val q ≠ 0 → q ∈ K) (v : X) :
    ∀ q, (interior_push c hc g K hK ha v).val q ≠ 0 → q ∈ c '' K :=
  fun q h => Classical.byContradiction fun hn => h (internal_zero c hc (g v) K (ha v) q hn)

#print axioms interior_push
#print axioms interior_location
end Knot036.Tail
end
