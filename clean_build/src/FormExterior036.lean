import FormCover036
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeComplex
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

abbrev dForm (a : NForm M k) : NForm M (k+1) := nativeD (eu) k a

theorem dForm_twice (a : NForm M k) : dForm (dForm a) = 0 :=
  LinearMap.congr_fun (nativeD_sq (M:=M) (eu) k) a

theorem ext_main (a : NForm M k) (p : M) (z : Plane) (hz : z ∈ (mainPatch p).target) :
    coord (mainPatch p) (dForm a).val z = extDeriv (coord (mainPatch p) a.val) z := by
  rw [standard_coord, standard_coord]
  have he : (extChartAt (eu) p).target = (mainPatch p).target :=
    Set.ext fun y => ⟨fun h => h.2,fun h => ⟨Set.mem_univ y,h⟩⟩
  have hm : z ∈ (extChartAt (eu) p).target := he.symm ▸ hz
  refine (nativeCoordinate_nativeRawD (eu) k a p z hm).trans ?_
  rw [he,extDerivWithin,extDeriv,fderivWithin_of_isOpen (mainPatch p).open_target hz]

theorem face_d (a : NForm M k) (f : Plane → M) (z : Plane)
    (hfoo : ∀ᶠ x in 𝓝 z, ContMDiffAt (eu) (eu) ∞ f x) :
    face f (dForm a).val z = extDeriv (face f a.val) z := by
  have hf := hfoo.self_of_nhds
  let c := mainPatch (f z)
  have hx : f z ∈ c.source := mem_chart_source _ _
  let g : Plane → Plane := c ∘ f
  have hg : ContDiffAt ℝ ∞ g z := contMDiffAt_iff_contDiffAt.mp
    ((c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hx)).comp z hf)
  have hd : DifferentiableAt ℝ (coord c a.val) (g z) := ((coord_smooth a c).contDiffAt
    (c.open_target.mem_nhds (c.toPartialEquiv.map_source hx))).differentiableAt (by simp)
  have he : face f a.val =ᶠ[𝓝 z] (fun x => (coord c a.val (g x)).compContinuousLinearMap
      (fderiv ℝ g x)) := by
    filter_upwards [hfoo, hf.continuousAt (c.open_source.mem_nhds hx)] with x hfx hx'
    exact coord_pull c f a.val x hfx hx'
  rw [he.extDeriv_eq, extDeriv_pullback hd hg (by simp),coord_pull c f _ z hf hx,
    ext_main a (f z) _ (c.toPartialEquiv.map_source hx)]
  rfl

theorem coord_d (a : NForm M k) (c : Patch M) (z : Plane) (hz : z ∈ c.target) :
    coord c (dForm a).val z = extDeriv (coord c a.val) z :=
  face_d a c.symm z ((c.open_target.eventually_mem hz).mono (fun x hx =>
    c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hx)))

#print axioms dForm
#print axioms dForm_twice
#print axioms ext_main
#print axioms face_d
#print axioms coord_d
end Knot036.Tail
end
