import GlueRaw036
import InternalSmooth036
import NativeIterate036
import PlotsPull036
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

theorem post_commutes {f : M → M} {g : N → N} (hf : ContMDiff (eu) (eu) ∞ f)
    (hg : ContMDiff (eu) (eu) ∞ g) (hs : ContMDiff (eu) (eu) ∞ c)
    (he : f ∘ c = c ∘ g) (a : NForm M k) :
    pb hs k (pb hf k a) = pb hg k (pb hs k a) := by
  have eq {r s : N → M} (hr : ContMDiff (eu) (eu) ∞ r)
      (hs' : ContMDiff (eu) (eu) ∞ s) (e : r = s) :
      pb hr k = pb hs' k := by subst s; rfl
  exact (DFunLike.congr_fun (Knot036Recovered.comp (eu) (eu) (eu) hf hs k) a).trans
    ((DFunLike.congr_fun (eq _ _ he) a).trans
      (DFunLike.congr_fun (Knot036Recovered.comp (eu) (eu) (eu) hs hg k) a).symm)

include hc in
theorem post_out {f : M → M} {g : N → N} (hf : Injective f) (hg : Surjective g)
    (he : f ∘ c = c ∘ g) {q : M} (hq : q ∉ c.target) : f q ∉ c.target := by
  intro h
  obtain ⟨x,hx⟩ := hg (c.symm (f q))
  have hv : f (c x) = c (g x) := congrFun he x
  have hq' : c x = q := hf (hv.trans ((congrArg c hx).trans (c.toPartialEquiv.right_inv h)))
  exact hq (hq' ▸ c.toPartialEquiv.map_source (show x ∈ c.source by rw [hc]; exact mem_univ _))

theorem internal_restrict (a : NForm N k) (h : internal c hc a ∈
    SC01.NativeSmooth (M:=M) (eu) k) (hs : ContMDiff (eu) (eu) ∞ c) :
    pb hs k ⟨_,h⟩ = a := by
  apply Subtype.ext
  apply coord_ext mainPatch (fun q => ⟨q,mem_chart_source Plane q⟩)
  intro p z hz
  have hz' := (mainPatch p).symm.contMDiffOn.contMDiffAt ((mainPatch p).open_target.mem_nhds hz)
  exact (face_pb _ hs hz').trans (internal_read c hc a hz')

#print axioms post_commutes
#print axioms post_out
#print axioms internal_restrict
end Knot036.Tail
end
