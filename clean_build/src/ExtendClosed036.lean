import InteriorFamily036
import FormPoint036
import PostCommute036
import SmoothHomotopy036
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
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {N : Type v} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold (eu) ∞ N]
variable (c : PartialDiffeomorph (eu) (eu) N M ∞) (hc : c.source = univ)

include hc in
theorem internal_step [T2Space M] {T : M → M} {R : N → N} (hs : ContMDiff (eu) (eu) ∞ c)
    (hT : ContMDiff (eu) (eu) ∞ T) (hR : ContMDiff (eu) (eu) ∞ R)
    (ht : Injective T) (hr : Surjective R) (he : T ∘ c = c ∘ R)
    (b : NForm M k) (K : Set N) (hK : IsCompact K)
    (h : ∀ q, b.val q ≠ 0 → q ∈ c '' K) (z : ℂ)
    (hd : dForm (pb hs k b) = 0) (hg : pb hR k (pb hs k b) = z • pb hs k b) :
    dForm b = 0 ∧ pb hT k b = z • b := by
  have h0 (q) (hq : q ∉ c '' K) : b.val q = 0 := by
    by_contra hh
    exact hq (h q hh)
  have ho (q) (hq : q ∉ c.target) : q ∉ c '' K := by
    rintro ⟨a,_,rfl⟩
    exact hq (c.toPartialEquiv.map_source (show a ∈ c.source by rw [hc]; exact mem_univ _))
  constructor
  · apply post_ext c hc hs
    · rw [← pb_d,hd,map_zero]
    exact fun q hq => d_away (hK.image hs.continuous).isClosed h0 q (ho q hq)
  · apply post_ext c hc hs
    · rw [post_commutes c hT hR hs he b,hg,map_smul]
    intro q hq
    have he' := post_out c hc ht hr he hq
    apply ContinuousAlternatingMap.ext
    intro v
    change b.val (T q) (fun i => mfderiv (eu) (eu) T q (v i)) = z • b.val q v
    rw [h0 _ (ho q hq),h0 _ (ho _ he')]
    change (0:ℂ) = z • (0:ℂ)
    exact (smul_zero z).symm

variable {X : Type*} [AddCommGroup X] [Module ℂ X]
include hc in
theorem extend_closed_family [T2Space M] {T : M → M} {R : N → N}
    (hs : ContMDiff (eu) (eu) ∞ c)
    (hT : ContMDiff (eu) (eu) ∞ T) (hR : ContMDiff (eu) (eu) ∞ R)
    (ht : Injective T) (hr : Surjective R) (he : T ∘ c = c ∘ R)
    (g : X →ₗ[ℂ] NForm N k) (K : Set N) (hK : IsCompact K)
    (h : ∀ v q, (g v).val q ≠ 0 → q ∈ K) (z : ℂ)
    (hg : ∀ v, dForm (g v) = 0 ∧ pb hR k (g v) = z • g v) :
    ∃ G : X →ₗ[ℂ] NForm M k, (∀ v, pb hs k (G v) = g v ∧ dForm (G v) = 0 ∧
      pb hT k (G v) = z • G v) ∧ (∀ v q, (G v).val q ≠ 0 → q ∈ c '' K) := by
  let G := interior_push c hc g K hK h
  have hv := interior_location c hc g K hK h
  refine ⟨G,?_,hv⟩
  intro v
  have hm : pb hs k (G v) = g v :=
    internal_restrict c hc (g v) (internal_smooth c hc _ K hK (h v)) hs
  refine ⟨hm,internal_step c hc hs hT hR ht hr he (G v) K hK (hv v) z ?_ ?_⟩
  · rw [hm]
    exact (hg v).1
  · rw [hm]
    exact (hg v).2

#print axioms internal_step
#print axioms extend_closed_family
end Knot036.Tail
end
