import InternalSmooth036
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

variable {N : Type v} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold (eu) ∞ N]
variable (c : PartialDiffeomorph (eu) (eu) N M ∞) (hc : c.source = univ)

theorem coord_point (c : Patch M) (p : M) (hi : p ∈ c.source) {b d : NRaw M k}
    (h : coord c b (c p) = coord c d (c p)) : b p = d p := by
  let z := c p
  have hz : z ∈ c.target := c.toPartialEquiv.map_source hi
  have hp : c.symm z = p := c.toPartialEquiv.left_inv hi
  have hlocal : ((c.symm : Plane → M) ∘ (c : M → Plane)) =ᶠ[𝓝 p] id := by
    filter_upwards [c.open_source.mem_nhds hi] with y hy
    exact c.toPartialEquiv.left_inv hy
  have hderiv : (mfderiv eu eu c.symm z).comp (mfderiv eu eu c p) =
      (tangentSpaceCast eu p (c.symm z)).toContinuousLinearMap := by
    calc
      _ = mfderiv eu eu ((c.symm : Plane → M) ∘ (c : M → Plane)) p :=
        (mfderiv_comp p (c.symm.mdifferentiableAt (by simp) hz)
          (c.mdifferentiableAt (by simp) hi)).symm
      _ = _ := by rw [hlocal.mfderiv_eq, mfderiv_id, ContinuousLinearMap.comp_id]; rfl
  apply ContinuousAlternatingMap.ext
  intro v
  let u (l : Fin k) : Plane :=
    NormedSpace.fromTangentSpace z (mfderiv eu eu c p (v l))
  have hvalue := congrArg (fun A : PE k => A u) h
  change face c.symm b z u = face c.symm d z u at hvalue
  rw [face_at, face_at] at hvalue
  have hargs : (fun l => mfderiv eu eu c.symm z ((NormedSpace.fromTangentSpace z).symm (u l))) =
      fun l => tangentSpaceCast eu p (c.symm z) (v l) := by
    funext l
    simp only [u, ContinuousLinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun hderiv (v l)
  rw [hargs] at hvalue
  generalize c.symm z = q at hp hvalue
  subst q
  exact hvalue


theorem d_away {a : NForm M k} {S : Set M} (ho : IsClosed S)
    (ha : ∀ p ∉ S, a.val p = 0) (p : M) (hp : p ∉ S) : (dForm a).val p = 0 := by
  let e := mainPatch p
  have hm : p ∈ e.source := mem_chart_source Plane p
  have hx := e.toPartialEquiv.map_source hm
  have hh : e.symm (e p) = p := e.toPartialEquiv.left_inv hm
  have hg : coord e a.val =ᶠ[𝓝 (e p)] 0 :=
    face_away ho ha e.symm _ (e.symm.contMDiffOn.continuousOn.continuousAt
      (e.open_target.mem_nhds hx)) (by rwa [hh])
  apply coord_point e p hm (b:=(dForm a).val) (d:=0)
  rw [coord_d a e _ hx,hg.extDeriv_eq]
  apply ContinuousAlternatingMap.ext
  intro v
  change extDeriv (fun _ : Plane => (0 : PE k)) (e p) v = (0 : ℂ)
  rw [extDeriv_apply (differentiableAt_const _)]
  simp

include hc in
theorem post_ext (hs : ContMDiff (eu) (eu) ∞ c) (a b : NForm M k)
    (hi : pb hs k a = pb hs k b)
    (ho : ∀ p ∉ c.target, a.val p = b.val p) : a = b := by
  apply Subtype.ext
  funext p
  by_cases hp : p ∈ c.target
  · let e := mainPatch p
    have he : p ∈ e.source := mem_chart_source Plane p
    have ht := e.toPartialEquiv.map_source he
    have hpe : e.symm (e p) ∈ c.target := by rwa [show e.symm (e p) = p from e.toPartialEquiv.left_inv he]
    have hf : ContMDiffAt (eu) (eu) ∞ e.symm (e p) :=
      e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds ht)
    have hu := (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hpe)).comp (e p) hf
    have hg : c ∘ (c.symm ∘ e.symm) =ᶠ[𝓝 (e p)] e.symm := by
      filter_upwards [hf.continuousAt (c.open_target.mem_nhds hpe)] with y hy
      exact c.toPartialEquiv.right_inv hy
    apply coord_point e p he (b:=a.val) (d:=b.val)
    exact (face_germ hg _).symm.trans ((face_pb a hs hu).symm.trans
      ((congrArg (fun w : NForm N k => face (c.symm ∘ e.symm) w.val (e p)) hi).trans
        ((face_pb b hs hu).trans (face_germ hg _))))
  exact ho p hp

#print axioms coord_point
#print axioms d_away
#print axioms post_ext
end Knot036.Tail
end
