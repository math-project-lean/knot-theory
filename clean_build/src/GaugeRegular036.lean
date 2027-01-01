import ActualRegular036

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

theorem gauge_regular {d : ℕ} (hd : d = 4) (U : Set (NativeE d)) (hu : IsOpen U)
    (L : (NativeE d → Fibre) → NativeE d → Fibre) (hL : regularOp hd U L)
    (r : NativeE d → ℝ) (hr : ContDiffOn ℝ ∞ r U) (hpos : ∀ z ∈ U, r z ≠ 0) :
    regularOp hd U (fun f z => (r z)⁻¹ • L (fun y => r y • f y) z) := by
  subst d
  unfold regularOp at hL ⊢
  obtain ⟨R, B, hR, hB, hOp⟩ := hL
  let A : FirstMatrix := frameSymbol primary (frameMap R)
  let c (j : Fin 4) (z : Plane) : ℝ := (r z)⁻¹ * fderiv ℝ r z (unit j)
  let B' : ZeroMatrix := fun z => B z + ∑ j : Fin 4, c j z • A j z
  have hA (j : Fin 4) : ContDiffOn ℝ ∞ (A j) U := frame_symbol_smooth hR primary j
  have hDr : ContDiffOn ℝ ∞ (fderiv ℝ r) U := hr.fderiv_of_isOpen hu (by simp)
  have hc (j : Fin 4) : ContDiffOn ℝ ∞ (c j) U :=
    (hr.inv hpos).mul (hDr.clm_apply contDiffOn_const)
  have hB' : ContDiffOn ℝ ∞ B' U :=
    hB.add (ContDiffOn.sum (fun j _ => (hc j).smul (hA j)))
  refine ⟨R, B', hR, hB', ?_⟩
  intro f hf z hz
  have hrd : DifferentiableAt ℝ r z :=
    (hr.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)
  have hDer (j : Fin 4) :
      fderiv ℝ (fun y => r y • f y) z (unit j) =
        r z • fderiv ℝ f z (unit j) + fderiv ℝ r z (unit j) • f z := by
    rw [fderiv_fun_smul hrd hfd] <;> rfl
  change (r z)⁻¹ • L (fun y => r y • f y) z = operate A B' f z
  rw [hOp (fun y => r y • f y) (hr.smul hf) z hz]
  change (r z)⁻¹ •
      (B z (r z • f z) + ∑ j : Fin 4, A j z (fderiv ℝ (fun y => r y • f y) z (unit j))) =
    (B z + ∑ j : Fin 4, c j z • A j z) (f z) + ∑ j : Fin 4, A j z (fderiv ℝ f z (unit j))
  simp only [hDer, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, map_add, map_smul, smul_add, Finset.smul_sum,
    inv_smul_smul₀ (hpos z hz)]
  simp only [c, smul_smul, Finset.sum_add_distrib]
  abel

theorem regular_smooth {d : ℕ} (hd : d = 4) (U : Set (NativeE d)) (hu : IsOpen U)
    (L : (NativeE d → Fibre) → NativeE d → Fibre) (hL : regularOp hd U L)
    (f : NativeE d → Fibre) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (L f) U := by
  subst d
  unfold regularOp at hL
  obtain ⟨R, B, hR, hB, hOp⟩ := hL
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hu (by simp)
  have hSmooth : ContDiffOn ℝ ∞ (operate (frameSymbol primary (frameMap R)) B f) U :=
    (hB.clm_apply hf).add (ContDiffOn.sum (fun j _ =>
      (frame_symbol_smooth hR primary j).clm_apply (hD.clm_apply contDiffOn_const)))
  exact hSmooth.congr (hOp f hf)

#print axioms gauge_regular
#print axioms regular_smooth

end Knot036.Tail
end
