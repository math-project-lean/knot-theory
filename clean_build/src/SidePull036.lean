import PlotExtend036
import FormSide036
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

theorem side_precomp (f : PS → M) (g : PS → PS) (a : NRaw M k)
    (x : PS) (hf : MDifferentiableAt (euS) (eu) f (g x)) (hg : DifferentiableAt ℝ g x) :
    side (f ∘ g) a x = (side f a (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [side_at,mfderiv_comp x hf (mdifferentiableAt_iff_differentiableAt.mpr hg),mfderiv_eq_fderiv]
  rfl

theorem side_slice (f : PS → M) (t : ℝ) (a : NRaw M k) (x : Plane)
    (hf : ContMDiffAt (euS) (eu) ∞ f (x,t)) :
    face (fun y => f (y,t)) a x =
    (side f a (x,t)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Plane ℝ) := by
  let g := fun y : Plane => (y,t)
  have hg : HasFDerivAt g (ContinuousLinearMap.inl ℝ Plane ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  change face (f ∘ g) a x = _
  apply ContinuousAlternatingMap.ext
  intro v
  rw [face_at,mfderiv_comp x (hf.mdifferentiableAt (by simp))
    (mdifferentiableAt_iff_differentiableAt.mpr hg.differentiableAt),mfderiv_eq_fderiv,hg.fderiv]
  rfl

def sweep (H : M × ℝ → M) (f : Plane → M) := fun z : PS => H (f z.1,z.2)
theorem sweep_smooth {H : M × ℝ → M} (hH : ContMDiff (piH) (eu) ∞ H)
    {f : Plane → M} (hf : ContMDiff (eu) (eu) ∞ f) :
    ContMDiff (euS) (eu) ∞ (sweep H f) :=
  hH.comp ((hf.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff)

theorem sweep_germ (H : M × ℝ → M) {f g : Plane → M} {x : Plane} (hf : f =ᶠ[𝓝 x] g)
    (t : ℝ) : sweep H f =ᶠ[𝓝 (x,t)] sweep H g := by
  filter_upwards [continuous_fst.continuousAt.eventually hf] with y hy
  exact congrArg (fun u => H (u,y.2)) hy

#print axioms side_precomp
#print axioms side_slice
#print axioms sweep
#print axioms sweep_smooth
#print axioms sweep_germ
end Knot036.Tail
end
