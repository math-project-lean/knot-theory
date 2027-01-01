import ChartPulse
import Velocity036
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
local notation "eu" => 𝓘(ℝ, Plane)

variable [IsManifold eu ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ, Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ, ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ, V)
local notation "tr" => 𝓘(ℝ, ℝ)
local notation "yvP" => (yv).prod (tr)
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Plane) (Y × ℝ) M ∞)
  (r : M → ℝ)
local notation "metricV" => (V →L[ℝ] V →L[ℝ] ℝ)
variable [CompactSpace Y] [T2Space M]

theorem rank_one_side (a : NForm M 2) (g : PS → ℝ) (f : ℝ → M) (q : PS)
    (hg : DifferentiableAt ℝ g q) (hf : MDifferentiableAt (tr) (eu) f (g q)) :
    side (f ∘ g) a.val q = 0 := by
  have hComp : vel (euS) (eu) (f ∘ g) q =
      (vel (tr) (eu) f (g q)).comp (vel (euS) (tr) g q) :=
    vel_comp (euS) (tr) (eu) hf (mdifferentiableAt_iff_differentiableAt.mpr hg)
  let A := a.val (f (g q))
  let L := vel (tr) (eu) f (g q)
  let axis : Plane := L 1
  apply ContinuousAlternatingMap.ext
  intro v
  let d : Fin 2 → ℝ := fun j ↦
    vel (euS) (tr) g q (v j)
  have hVec :
      (fun j : Fin 2 ↦ mfderiv (euS) (eu) (f ∘ g) q
        (v j)) =
      fun j ↦ d j • axis := by
    funext j
    change vel (euS) (eu) (f ∘ g) q (v j) = _
    rw [hComp, ContinuousLinearMap.comp_apply]
    change L (d j) = d j • L 1
    rw [← map_smul]
    simp only [smul_eq_mul, mul_one]
  change A (fun j => mfderiv (euS) (eu) (f ∘ g) q (v j)) = 0
  rw [hVec]
  change A (fun j ↦ d j • axis) = 0
  have hDiag : A (fun _ : Fin 2 ↦ axis) = 0 :=
    A.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hScale := A.toAlternatingMap.map_smul_univ d (fun _ : Fin 2 ↦ axis)
  change A (fun j ↦ d j • axis) = (∏ j, d j) • A (fun _ : Fin 2 ↦ axis) at hScale
  rw [hScale, hDiag, smul_zero]

#print axioms rank_one_side

end Knot036.Tail
end
