import InternalRaw036
import FormCover036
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

theorem post_smooth (hc : c.source = univ) : ContMDiff (eu) (eu) ∞ c := by
  have h := c.contMDiffOn
  rw [hc] at h
  exact contMDiffOn_univ.mp h

theorem face_away {a : NRaw M k} {S : Set M} (ho : IsClosed S)
    (ha : ∀ p ∉ S, a p = 0) (f : Plane → M) (x : Plane) (hf : ContinuousAt f x)
    (hx : f x ∉ S) : face f a =ᶠ[𝓝 x] 0 := by
  filter_upwards [hf (ho.isOpen_compl.mem_nhds hx)] with y hy
  apply ContinuousAlternatingMap.ext
  intro v
  rw [face_at,ha _ hy]
  rfl

theorem internal_smooth [T2Space M] (a : NForm N k) (K : Set N) (hK : IsCompact K)
    (ha : ∀ q, a.val q ≠ 0 → q ∈ K) :
    internal c hc a ∈ NativeSmooth (M:=M) (eu) k := by
  apply form_of_cover mainPatch (fun p => ⟨p,mem_chart_source Plane p⟩)
  intro p z hz
  let e := mainPatch p
  have hs := post_smooth c hc
  have hm : z ∈ e.target := hz
  have ht : ContMDiffAt (eu) (eu) ∞ e.symm z :=
    e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hm)
  by_cases h : e.symm z ∈ c.target
  · let U := e.target ∩ e.symm ⁻¹' c.target
    have ho : IsOpen U := e.symm.contMDiffOn.continuousOn.isOpen_inter_preimage
      e.open_target c.open_target
    have hv : ContMDiffOn (eu) (eu) ∞ (c.symm ∘ e.symm) U :=
      c.symm.contMDiffOn.comp (e.symm.contMDiffOn.mono inter_subset_left) (fun _ hy => hy.2)
    have hf : ContDiffOn ℝ ∞ (coord e (internal c hc a)) U :=
      (face_smooth a _ U ho hv).congr fun y hy => internal_face c hc a _ _
        (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hy.1)) hy.2
    exact (hf.contDiffAt (ho.mem_nhds ⟨hm,h⟩)).contDiffWithinAt
  have hh : e.symm z ∉ c '' K := by
    rintro ⟨u,_,he⟩
    exact h (he ▸ c.toPartialEquiv.map_source (show u ∈ c.source by rw [hc]; exact mem_univ _))
  have he := face_away (hK.image hs.continuous).isClosed (internal_zero c hc a K ha)
    e.symm z ht.continuousAt hh
  exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

#print axioms post_smooth
#print axioms face_away
#print axioms internal_smooth
end Knot036.Tail
end
