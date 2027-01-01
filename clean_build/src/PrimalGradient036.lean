import FlatPatch036
import FrameFactsCap036
import CompactDivergence036
import PlusPhysical036
import WeakGradient036
import SignalRule036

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
open Knot036.Coh Knot036.Gaussian

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
local notation "O" => NativeOrdered 4 1 W

variable {U : Set Plane} {ρ : Plane → ℝ} {R : Plane → Frame4} {Γ : TangentConn}
    {H : Plane → NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W}
    {P : (Plane → NativeOrdered 4 1 W) → Plane → W × NativeAlternating 4 2 W}
    {T : Plane → (W × NativeAlternating 4 2 W) →L[ℝ] Fibre}


/-- Vanishing of the primal trace implies the weak gradient test for the
complex-valued view of the one-form. -/
theorem primal_gradient (d : flat_patch U ρ R Γ H P T) (L : W →L[ℝ] ℂ)
    (s : Plane → O) (hs : ContDiffOn ℝ ∞ s U) (he : ∀ z ∈ U, (P s z).1 = 0) :
    gradient_test U ρ R (fun z ↦ view1 L (s z)) := by
  let A : O →L[ℝ] (Plane →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ Plane W ℂ L).comp Knot036.Cutoff.asLine
  let s' : Plane → Plane →L[ℝ] ℂ := A ∘ s
  have hSmooth : ContDiffOn ℝ ∞ s' U := hs.continuousLinearMap_comp A
  have hRead (a : O) (v : Plane) : A a v = L (a ![v]) := by
    change L (Knot036.Cutoff.asLine a v) = L (a ![v])
    rw [Knot036.Cutoff.asLine_apply]
  have hValue (z v : Plane) : s' z v = L (s z ![v]) := hRead (s z) v
  have hTrace (z : Plane) (hz : z ∈ U) :
      (∑ j, (fderiv ℝ s' z (R z (unit j)) (R z (unit j)) -
        s' z (Γ z (R z (unit j)) (R z (unit j))))) = 0 := by
    have hDiff := (hs.contDiffAt (d.1.domain.mem_nhds hz)).differentiableAt (by simp)
    have hDeriv : fderiv ℝ s' z = A.comp (fderiv ℝ s z) :=
      (A.hasFDerivAt.comp z hDiff.hasFDerivAt).fderiv
    have hAt (u v : Plane) : fderiv ℝ s' z u v = L (fderiv ℝ s z u ![v]) := by
      rw [hDeriv, ContinuousLinearMap.comp_apply, hRead]
    have hTraceW : (∑ j, (fderiv ℝ s z (R z (unit j)) ![R z (unit j)] -
        s z ![Γ z (R z (unit j)) (R z (unit j))])) = 0 := by
      have hSlot := (d.2 z hz).2.2.1.1 s
      change (P s z).1 = -∑ j, (fderiv ℝ s z (R z (unit j)) ![R z (unit j)] -
        s z ![Γ z (R z (unit j)) (R z (unit j))]) at hSlot
      rw [he z hz] at hSlot
      exact neg_eq_zero.mp hSlot.symm
    simp only [hAt, hValue, ← map_sub, ← map_sum, hTraceW, map_zero]
  intro f hf hk hu
  have hInt := compact_divergence d.1 f s' hf.contDiffOn hSmooth hk hu hTrace
  refine Eq.trans ?_ hInt
  apply setIntegral_congr_fun d.1.domain.measurableSet
  intro z hz
  dsimp only
  rw [Real.sq_sqrt (d.2 z hz).1.le]
  simp only [frameVector, view1_value, hValue]

#print axioms primal_gradient

end Knot036.Tail
end
