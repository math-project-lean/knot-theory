import FlatPatch036
import FrameFactsCap036
import CoordinateSymbol
import CapColour036
import ChartDivergence036
import NativeStokes036
import PlusPhysical036
import SixComplex036
import LocalOrthogonal036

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

variable {U : Set Plane} {ρ : Plane → ℝ} {R : Plane → Frame4} {Γ : TangentConn}
  {H : Plane → NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W}
  {P : (Plane → NativeOrdered 4 1 W) → Plane → W × NativeAlternating 4 2 W}
  {T : Plane → (W × NativeAlternating 4 2 W) →L[ℝ] Fibre}

/-- The complex-valued view commutes with exterior differentiation of a one-form. -/
theorem view_diff (L : W →L[ℝ] ℂ) (s : Plane → O) (z : Plane)
    (hs : DifferentiableAt ℝ s z) (u v : Plane) :
    extDeriv (fun y ↦ view1 L (s y)) z ![u, v] =
      L (fderiv ℝ s z u ![v] - fderiv ℝ s z v ![u]) := by
  let a : Plane → PE 1 := (view1 L) ∘ s
  have ha : DifferentiableAt ℝ a z := (view1 L).differentiableAt.comp z hs
  have hEval (w x : Plane) :
      fderiv ℝ (fun y ↦ a y ![w]) z x = L (fderiv ℝ s z x ![w]) := by
    let E := (ContinuousAlternatingMap.apply ℝ Plane ℂ (![w] : Fin 1 → Plane)).comp (view1 L)
    have hD : fderiv ℝ (fun y ↦ a y ![w]) z = E.comp (fderiv ℝ s z) :=
      (E.hasFDerivAt.comp z hs.hasFDerivAt).fderiv
    rw [hD]
    exact view1_value L (fderiv ℝ s z x) ![w]
  have hzero : (0 : Fin 2).removeNth (![u, v] : Fin 2 → Plane) = ![v] := by
    funext i
    fin_cases i <;> rfl
  have hone : (1 : Fin 2).removeNth (![u, v] : Fin 2 → Plane) = ![u] := by
    funext i
    fin_cases i <;> rfl
  have hu : (![u, v] : Fin 2 → Plane) 0 = u := rfl
  have hv : (![u, v] : Fin 2 → Plane) 1 = v := rfl
  change extDeriv a z ![u, v] = _
  rw [extDeriv_apply ha, Fin.sum_univ_two, hzero, hone, hu, hv]
  change (1 : ℤ) • fderiv ℝ (fun y ↦ a y ![v]) z u +
    (-1 : ℤ) • fderiv ℝ (fun y ↦ a y ![u]) z v = _
  rw [map_sub]
  simp only [one_smul, neg_one_zsmul, hEval, sub_eq_add_neg]

/-- The difference between a primal lift and the exterior derivative is
anti-self-dual in the oriented frame. -/
theorem primal_polar (d : flat_patch U ρ R Γ H P T) (L : W →L[ℝ] ℂ)
    (s : Plane → O) (z : Plane) (hz : z ∈ U) (hs : DifferentiableAt ℝ s z)
    (t : AA) (he : (P s z).2 = Real.sqrt 2 • ((1 / 2 : ℝ) • (t + H z t)))
    (k : Fin 6) :
    let v := fun j ↦ components (frameVector (R z)) (view2 L t) j -
      components (frameVector (R z)) (extDeriv (fun y ↦ view1 L (s y)) z) j
    v (complementaryPair k) = -v k := by
  let e := frameVector (R z)
  obtain ⟨b, hb, hOutput⟩ := (d.2 z hz).2.2.1.2.1 s
  let c := Real.sqrt (2 : ℝ) * (1 / 2 : ℝ)
  have hc : c ≠ 0 := by
    dsimp [c]
    positivity
  have hScaled : c • (t + H z t) = c • (b + H z b) := by
    simpa only [c, smul_smul] using he.symm.trans hOutput
  have hProjection : t + H z t = b + H z b := by
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using
      congrArg (fun a : AA ↦ c⁻¹ • a) hScaled
  have hStar (a : AA) (j : Fin 6) :
      H z a ![e (pairFirst j), e (pairSecond j)] =
        a ![e (pairFirst (complementaryPair j)), e (pairSecond (complementaryPair j))] :=
    (d.2 z hz).2.2.2 a j
  have hExt (j : Fin 6) :
      components e (extDeriv (fun y ↦ view1 L (s y)) z) j =
        components e (view2 L b) j := by
    simp only [components, view_diff L s z hs, view2_value, hb]
  have hPair :
      components e (view2 L t) k + components e (view2 L t) (complementaryPair k) =
        components e (view2 L b) k + components e (view2 L b) (complementaryPair k) := by
    have hEval := congrArg (fun a : AA ↦ L (a ![e (pairFirst k), e (pairSecond k)])) hProjection
    change L (t ![e (pairFirst k), e (pairSecond k)] +
      H z t ![e (pairFirst k), e (pairSecond k)]) =
      L (b ![e (pairFirst k), e (pairSecond k)] +
        H z b ![e (pairFirst k), e (pairSecond k)]) at hEval
    rw [map_add, map_add, hStar t k, hStar b k] at hEval
    simpa only [components, view2_value] using hEval
  change components e (view2 L t) (complementaryPair k) -
      components e (extDeriv (fun y ↦ view1 L (s y)) z) (complementaryPair k) =
    -(components e (view2 L t) k - components e (extDeriv (fun y ↦ view1 L (s y)) z) k)
  rw [hExt (complementaryPair k), hExt k]
  calc
    _ = (components e (view2 L t) k + components e (view2 L t) (complementaryPair k)) -
        (components e (view2 L b) k + components e (view2 L b) (complementaryPair k)) -
        (components e (view2 L t) k - components e (view2 L b) k) := by abel
    _ = _ := by rw [hPair, sub_self, zero_sub]

/-- A fixed point of the Hodge operator has equal complementary coefficients. -/
theorem dual_polar (d : flat_patch U ρ R Γ H P T) (L : W →L[ℝ] ℂ)
    (z : Plane) (hz : z ∈ U) (t : AA) (he : H z t = t) (k : Fin 6) :
    components (frameVector (R z)) (view2 L t) (complementaryPair k) =
      components (frameVector (R z)) (view2 L t) k := by
  have hStar := (d.2 z hz).2.2.2 t k
  rw [he] at hStar
  simpa only [components, view2_value] using congrArg L hStar.symm

#print axioms view_diff
#print axioms primal_polar
#print axioms dual_polar

end Knot036.Tail
end
