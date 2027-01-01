import GlueRaw036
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

theorem assemble_smooth {ι : Type v} (C : ι → Patch M)
    (hc : ∀ p, ∃ i, p ∈ (C i).source) (a : ι → Plane → PE k)
    (hs : ∀ i, ContDiffOn ℝ ∞ (a i) (C i).target)
    (h : ∀ i j, let e := (C i).symm.trans (C j)
      ∀ z ∈ e.source, (a j (e z)).compContinuousLinearMap (fderiv ℝ e z) = a i z) :
    ∃ b : NForm M k, ∀ i z, z ∈ (C i).target → coord (C i) b.val z = a i z := by
  obtain ⟨b,hb⟩ := glue_raw C hc a h
  exact ⟨⟨b,form_of_cover C hc b (fun i => (hs i).congr (hb i))⟩,hb⟩

theorem one_chart (c : Patch M) (h : c.source = univ)
    (a : Plane → PE k) (hs : ContDiffOn ℝ ∞ a c.target) :
    ∃ b : NForm M k, ∀ z ∈ c.target, coord c b.val z = a z := by
  have hh : ∀ z ∈ c.target, ((c.symm.trans c) : Plane → Plane) =ᶠ[𝓝 z] id := by
    intro z hz
    exact (c.open_target.eventually_mem hz).mono (fun y hy => c.toPartialEquiv.right_inv hy)
  obtain ⟨b,hb⟩ := assemble_smooth (fun _ : Unit => c)
    (fun p => ⟨(),by simpa only [h] using mem_univ p⟩) (fun _ => a) (fun _ => hs) (by
      intro _ _ e z hz
      have he := hh z hz.1
      change (a ((c.symm.trans c) z)).compContinuousLinearMap
        (fderiv ℝ (c.symm.trans c) z) = a z
      rw [he.fderiv_eq,he.self_of_nhds,fderiv_id]
      exact ContinuousAlternatingMap.ext fun v => rfl)
  exact ⟨b,hb ()⟩

theorem coord_pb_arrow (a : NForm M k) (f : M → M) (hf : ContMDiff (eu) (eu) ∞ f)
    (c d : Patch M) (z : Plane) (hz : z ∈ c.target) (hd : f (c.symm z) ∈ d.source) :
    coord c (pb hf k a).val z =
      (coord d a.val (d (f (c.symm z)))).compContinuousLinearMap
        (fderiv ℝ (fun y => d (f (c.symm y))) z) := by
  have hh := c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hz)
  exact (face_pb a hf hh).trans (coord_pull d _ _ z ((hf.contMDiffAt).comp z hh) hd)

#print axioms assemble_smooth
#print axioms one_chart
#print axioms coord_pb_arrow
end Knot036.Tail
end
