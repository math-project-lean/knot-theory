import ComplexForm036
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

theorem chart_detect {a b : NForm M k}
    (h : ∀ c : Patch M, ∀ z ∈ c.target, coord c a.val z = coord c b.val z) : a = b :=
  Subtype.ext (coord_ext (mainPatch (M:=M)) (fun p => ⟨p,mem_chart_source _ _⟩)
    (fun i => h _))

theorem conjugate_d (a : NForm M k) :
    dForm (conjugate a) = conjugate (dForm a) := by
  apply chart_detect
  intro c z hz
  rw [coord_d _ _ _ hz]
  apply ContinuousAlternatingMap.ext
  intro v
  change _ = star ((coord c (dForm a).val z) v)
  rw [coord_d _ _ _ hz]
  have hd (b : NForm M k) := ((coord_smooth b c).contDiffAt
    (c.open_target.mem_nhds hz)).differentiableAt (by simp)
  rw [extDeriv_apply (hd _),extDeriv_apply (hd _),star_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  let g := fun x => coord c a.val x (i.removeNth v)
  let J : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have hg : DifferentiableAt ℝ g z := (hd a).continuousAlternatingMap_apply
    (g:=fun j _ => (i.removeNth v) j) (fun j => differentiableAt_const _)
  have he : (fun y => coord c (conjugate a).val y (i.removeNth v)) = J ∘ g := rfl
  rw [he,fderiv_comp z J.differentiableAt hg,J.fderiv,ContinuousLinearMap.comp_apply]
  change _ = J (((-1:ℤ)^i.val) • fderiv ℝ g z (v i))
  rw [map_zsmul]

#print axioms chart_detect
#print axioms conjugate_d
end Knot036.Tail
end
