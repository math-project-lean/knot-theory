import FormFace036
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

def along (a : PS → PSC (k+1)) (z : PS) : PE k :=
  ((a z).curryLeft (0,1)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Plane ℝ)
def crossSec (a : PS → PSC k) (x : Plane) (t : ℝ) : PE k :=
  (a (x,t)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Plane ℝ)
def lower (a : PS → PSC (k+1)) (x : Plane) : PE k :=
  ∫ t in Icc (0:ℝ) 1, along a (x,t)

theorem along_at (a : PS → PSC (k+1)) (z : PS) (v : Fin k → Plane) :
    along a z v = a z (Fin.cons (0,1) (fun i => (v i,0))) := rfl

theorem along_smooth {a : PS → PSC (k+1)} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (along a) := by
  let A : PSC (k+1) →L[ℝ] (PS →L[ℝ] PSC k) :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  let B : PSC k →L[ℝ] PE k :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ Plane ℝ)
  let L : PSC (k+1) →L[ℝ] PE k :=
    B.comp ((ContinuousLinearMap.apply ℝ (PSC k) ((0,1) : PS)).comp A)
  change ContDiff ℝ ∞ (L ∘ a)
  exact L.contDiff.comp ha

theorem along_sum {a : PS → PSC (k+1)} (ha : ContDiff ℝ ∞ a) (x : Plane) :
    IntegrableOn (fun t => along a (x,t)) (Icc (0:ℝ) 1) :=
  (((along_smooth ha).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    |>.integrableOn_compact isCompact_Icc)

theorem lower_smooth {a : PS → PSC (k+1)} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (lower a) :=
  contDiff_integral_Icc_of_contDiff ⊤ (fun x t => along a (x,t)) (along_smooth ha)

theorem lower_eval {a : PS → PSC (k+1)} (ha : ContDiff ℝ ∞ a) (x : Plane)
    (v : Fin k → Plane) :
    lower a x v = ∫ t in Icc (0:ℝ) 1, a (x,t) (Fin.cons (0,1) (fun i => (v i,0))) := by
  exact ((ContinuousAlternatingMap.apply ℝ Plane ℂ v).integral_comp_comm (along_sum ha x)).symm

theorem prism_top {a : PS → PSC (k+1)} (ha : ContDiff ℝ ∞ a)
    (x : Plane) (v : Fin (k+1) → Plane) :
    (∫ t in Icc (0:ℝ) 1,
      (fderiv ℝ (fun y : PS => a y (fun i => (v i,0))) (x,t)) (0,1)) =
    crossSec a x 1 v - crossSec a x 0 v := by
  let g := fun y : PS => a y (fun i => (v i,0))
  have hg : ContDiff ℝ ∞ g :=
    (ContinuousAlternatingMap.apply ℝ PS ℂ (fun i => (v i,0))).contDiff.comp ha
  have hd (t : ℝ) : HasDerivAt (fun t => g (x,t)) ((fderiv ℝ g (x,t)) (0,1)) t := by
    have ht : HasDerivAt (fun s : ℝ => (x,s)) (0,1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
    exact ((hg.differentiable (by simp) (x,t)).hasFDerivAt).comp_hasDerivAt t ht
  have hi : Continuous (fun t : ℝ => (fderiv ℝ g (x,t)) (0,1)) :=
    ((hg.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hi.intervalIntegrable 0 1)

#print axioms along
#print axioms crossSec
#print axioms lower
#print axioms along_at
#print axioms along_smooth
#print axioms along_sum
#print axioms lower_smooth
#print axioms lower_eval
#print axioms prism_top
end Knot036.Tail
end
