import GradientLift036
import LineField036
import GradientAlternation036
import FlatPatch036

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
local notation "AA" => NativeAlternating 4 2 W
local notation "TT" => W × NativeAlternating 4 2 W
variable {U : Set Plane} {ρ : Plane → ℝ} {R : Plane → Frame4} {Γ : TangentConn}
    {H : Plane → NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W}
    {P : (Plane → NativeOrdered 4 1 W) → Plane → W × NativeAlternating 4 2 W}
    {T : Plane → (W × NativeAlternating 4 2 W) →L[ℝ] Fibre}


theorem gradient_test_lift (d : flat_patch U ρ R Γ H P T)
    (f : Plane → W) (hf : ContDiff ℝ ∞ f) :
    ∃ s : Plane → O, ContDiff ℝ ∞ s ∧ tsupport s ⊆ tsupport f ∧
      ∀ z ∈ U, (P s z).2 = 0 ∧
        (P s z).1 = -∑ j, (fderiv ℝ (fderiv ℝ f) z (R z (unit j)) (R z (unit j)) -
          fderiv ℝ f z (Γ z (R z (unit j)) (R z (unit j)))) := by
  obtain ⟨s, hs, hSupport, hGrad, hSym⟩ := gradient_lift f hf
  let L : O →L[ℝ] Plane →L[ℝ] W := Knot036.Cutoff.asLine
  have hRead : (fun z => L (s z)) = fderiv ℝ f := by
    funext z
    apply ContinuousLinearMap.ext
    intro w
    exact (Knot036.Cutoff.asLine_apply (s z) w).trans (hGrad z w)
  have hSlot (z u v : Plane) :
      fderiv ℝ s z u ![v] = fderiv ℝ (fderiv ℝ f) z u v := by
    have hDiff : fderiv ℝ (fderiv ℝ f) z = L.comp (fderiv ℝ s z) := by
      rw [← hRead]
      exact (L.hasFDerivAt.comp z (hs.differentiable (by simp) z).hasFDerivAt).fderiv
    calc
      _ = L (fderiv ℝ s z u) v := (Knot036.Cutoff.asLine_apply _ _).symm
      _ = _ := congrArg (fun D : Plane →L[ℝ] Plane →L[ℝ] W => D u v) hDiff.symm
  refine ⟨s, hs, hSupport, fun z hz => ?_⟩
  have hLaw := (d.2 z hz).2.2.1
  obtain ⟨a, hAlt, hOutput⟩ := hLaw.2.1 s
  have hZero : a = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : (![v 0, v 1] : Fin 2 → Plane) = v := by
      funext j
      fin_cases j <;> rfl
    rw [← hv]
    exact (hAlt (v 0) (v 1)).trans (sub_eq_zero.mpr (hSym z (v 0) (v 1)))
  refine ⟨?_, ?_⟩
  · simpa only [hZero, map_zero, add_zero, smul_zero] using hOutput
  · simpa only [hSlot, hGrad, frameVector] using hLaw.1 s

theorem gradient_ortho (d : flat_patch U ρ R Γ H P T) (b : Plane → TT)
    (hb : ∀ z ∈ U, H z (b z).2 = (b z).2) (hp : local_dual_eq U ρ P T b)
    (f : Plane → W) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hs : tsupport f ⊆ U) :
    (∫ z in U, ρ z * inner ℝ (b z).1
      (-∑ j, (fderiv ℝ (fderiv ℝ f) z (R z (unit j)) (R z (unit j)) -
        fderiv ℝ f z (Γ z (R z (unit j)) (R z (unit j)))))) = 0 := by
  obtain ⟨s, hSmooth, hSupport, hRead⟩ := gradient_test_lift d f hf
  have hCompact : HasCompactSupport s :=
    IsCompact.of_isClosed_subset hk (isClosed_tsupport _) hSupport
  refine Eq.trans ?_ (hp s hSmooth hCompact (hSupport.trans hs))
  apply setIntegral_congr_fun d.1.domain.measurableSet
  intro z hz
  have hSlots := test_slots d s hz (b z) (hb z hz)
  have hValues := hRead z hz
  have hEq : inner ℝ (T z (b z)) (T z (P s z)) =
      inner ℝ (b z).1
        (-∑ j, (fderiv ℝ (fderiv ℝ f) z (R z (unit j)) (R z (unit j)) -
          fderiv ℝ f z (Γ z (R z (unit j)) (R z (unit j))))) := by
    simpa only [hValues.1, hValues.2, show ∀ v, (0 : AA) v = 0 from fun _ => rfl, inner_zero_right,
      Finset.sum_const_zero, mul_zero, add_zero] using hSlots
  exact congrArg (fun v : ℝ => ρ z * v) hEq.symm

#print axioms gradient_test_lift
#print axioms gradient_ortho

end Knot036.Tail
end
