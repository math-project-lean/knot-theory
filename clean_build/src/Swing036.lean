import PrismBase036
import SidePull036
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

def swing (H : M × ℝ → M) (a : NForm M (k+1)) (f : Plane → M) (x : Plane) :=
  lower (side (sweep H f) a.val) x

theorem swing_germ (H : M × ℝ → M) (a : NForm M (k+1)) {f g : Plane → M} {x : Plane}
    (he : f =ᶠ[𝓝 x] g) : swing H a f x = swing H a g x := by
  unfold swing lower
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only [along]
  rw [side_germ (sweep_germ H he t) a.val]

theorem swing_smooth {H : M × ℝ → M} (hH : ContMDiff (piH) (eu) ∞ H)
    (a : NForm M (k+1)) {f : Plane → M} (hf : ContMDiff (eu) (eu) ∞ f) :
    ContDiff ℝ ∞ (swing H a f) :=
  lower_smooth (side_smooth a _ (sweep_smooth hH hf))

theorem swing_der (g : Plane → Plane) (x : Plane) (t : ℝ)
    (hg : DifferentiableAt ℝ g x) :
    HasFDerivAt (fun z : PS => (g z.1,z.2))
      (((fderiv ℝ g x).comp (ContinuousLinearMap.fst ℝ Plane ℝ)).prod
        (ContinuousLinearMap.snd ℝ Plane ℝ)) (x,t) :=
  (hg.hasFDerivAt.comp (x,t) (hasFDerivAt_fst)).prodMk (hasFDerivAt_snd)

theorem swing_comp {H : M × ℝ → M} (hH : ContMDiff (piH) (eu) ∞ H)
    (a : NForm M (k+1)) {f : Plane → M} (hf : ContMDiff (eu) (eu) ∞ f)
    (g : Plane → Plane) (x : Plane) (hg : DifferentiableAt ℝ g x) :
    swing H a (f ∘ g) x =
      (swing H a f (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  have hs := sweep_smooth hH hf
  let L : PE k →L[ℝ] PE k := ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ g x)
  change swing H a (f ∘ g) x = L (lower (side (sweep H f) a.val) (g x))
  unfold swing lower
  rw [← L.integral_comp_comm (along_sum (side_smooth a _ hs) (g x))]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  let r := fun z : PS => (g z.1,z.2)
  have hd := swing_der g x t hg
  change along (side (sweep H f ∘ r) a.val) (x,t) = _
  apply ContinuousAlternatingMap.ext
  intro v
  rw [along_at,side_precomp _ r _ (x,t) (hs.mdifferentiable (by simp) _) hd.differentiableAt]
  unfold r
  rw [hd.fderiv]
  let w : Fin (k+1) → PS := Fin.cons (0,1) (fun j => (v j,0))
  change side (sweep H f) a.val (g x,t)
    (fun i => (fderiv ℝ g x ((w i).1),
      (w i).2)) =
    along (side (sweep H f) a.val) (g x,t) (fun i => fderiv ℝ g x (v i))
  rw [along_at]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [w]

#print axioms swing
#print axioms swing_germ
#print axioms swing_smooth
#print axioms swing_der
#print axioms swing_comp
end Knot036.Tail
end
