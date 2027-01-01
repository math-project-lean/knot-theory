import DiracData036
import TriangleTrace036

noncomputable section

open Filter
open Topology
open scoped ContDiff

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem line_derivative_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Plane → E) (y v : Plane) (hF : DifferentiableAt ℝ F y) :
    HasDerivAt (fun t : ℝ => F (y + t • v)) (fderiv ℝ F y v) 0 := by
  let γ : ℝ → Plane := fun t => y + t • v
  have hd : HasDerivAt γ v 0 := by
    simpa only [γ, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  have h0 : γ 0 = y := by simp [γ]
  exact hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h0.symm

private theorem connection_line (C : FibreConn) (y v w : Plane) (hC : DifferentiableAt ℝ C y) :
    HasDerivAt (fun t : ℝ => C (y + t • v) w) (fderiv ℝ C y v w) 0 :=
  by
    have hh := hC.hasFDerivAt.clm_apply (hasFDerivAt_const w y)
    have e := line_derivative_zero (fun u => C u w) y v hh.differentiableAt
    rw [hh.fderiv] at e
    simpa only [ContinuousLinearMap.comp_zero, add_zero, zero_add, ContinuousLinearMap.comp_apply] using! e

private theorem trace_fderiv (H : ZeroMatrix) (z v : Plane) (hH : DifferentiableAt ℝ H z) :
    fderiv ℝ (fun x => flatTr (H x)) z v = flatTr (fderiv ℝ H z v) :=
  congrArg (fun L : Plane →L[ℝ] ℝ => L v)
    (flatTr.hasFDerivAt.comp z hH.hasFDerivAt).fderiv

theorem triangle_curve (C : FibreConn) (H : ZeroMatrix) (y n m : Plane)
    (hC : ContDiffAt ℝ ∞ C y) (hH : ContDiffAt ℝ ∞ H y)
    (hTransport : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      fderiv ℝ H (y + t • n) n =
        H (y + t • n) * C (y + t • m) m - C (y + t • n) n * H (y + t • n)) :
    let s := m - n
    let f := fun x => flatTr (H x)
    let g := fun x => flatTr (H x * C x s)
    fderiv ℝ f y n = g y ∧
      fderiv ℝ (fderiv ℝ f) y n n - 2 * fderiv ℝ g y n +
        flatTr (H y * (C y s * C y s - fderiv ℝ C y s s)) =
        flatTr (H y * connectionField C y s n) := by
  dsimp only
  let s := m - n
  let f : Plane → ℝ := fun x => flatTr (H x)
  let g : Plane → ℝ := fun x => flatTr (H x * C x s)
  let Z := C y
  let E := fderiv ℝ C y
  let P := H y * Z m - Z n * H y
  let Q := P * Z m + H y * E m m - E n n * H y - Z n * P
  change fderiv ℝ f y n = g y ∧
    fderiv ℝ (fderiv ℝ f) y n n - 2 * fderiv ℝ g y n +
      flatTr (H y * (Z s * Z s - E s s)) = flatTr (H y * connectionField C y s n)
  have hHd := hH.differentiableAt (by simp)
  have hCd := hC.differentiableAt (by simp)
  have hP : fderiv ℝ H y n = P := by
    simpa only [P, Z, zero_smul, add_zero] using hTransport.self_of_nhds
  constructor
  · calc
      _ = flatTr (fderiv ℝ H y n) := trace_fderiv H y n hHd
      _ = flatTr P := congrArg flatTr hP
      _ = _ := triangle_first C y n m (H y)
  have hHN : HasDerivAt (fun t : ℝ => H (y + t • n)) P 0 :=
    (line_derivative_zero H y n hHd).congr_deriv hP
  let pCurve : ℝ → FlatOp := fun t =>
    H (y + t • n) * C (y + t • m) m - C (y + t • n) n * H (y + t • n)
  have hQ : HasDerivAt pCurve Q 0 := by
    simpa only [pCurve, Q, Z, E, Pi.mul_apply, Pi.sub_apply, zero_smul, add_zero, sub_add_eq_sub_sub]
      using! (hHN.mul (connection_line C y m m hCd)).sub ((connection_line C y n n hCd).mul hHN)
  have hTrQ : HasDerivAt (fun t => flatTr (pCurve t)) (flatTr Q) 0 :=
    flatTr.hasFDerivAt.comp_hasDerivAt 0 hQ
  have hN : Tendsto (fun t : ℝ => y + t • n) (𝓝 (0 : ℝ)) (𝓝 y) := by
    have h : ContinuousAt (fun t : ℝ => y + t • n) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa only [zero_smul, add_zero] using h.tendsto
  have hHone : ContDiffAt ℝ 1 H y := hH.of_le (by simp)
  have hdH : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ H z :=
    (hHone.eventually (by simp)).mono (fun _ hz => hz.differentiableAt (by simp))
  have hSame : (fun t : ℝ => fderiv ℝ f (y + t • n) n) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => flatTr (pCurve t)) := by
    filter_upwards [hN.eventually hdH, hTransport] with t ht hd
    exact (trace_fderiv H (y + t • n) n ht).trans (congrArg flatTr hd)
  have hf : ContDiffAt ℝ ∞ f y := flatTr.contDiff.contDiffAt.comp y hH
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hfAlong :
      HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • n) n) (fderiv ℝ (fderiv ℝ f) y n n) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ n).hasFDerivAt.comp_hasDerivAt 0
      (line_derivative_zero (fderiv ℝ f) y n hDf)
  have hfSecond : fderiv ℝ (fderiv ℝ f) y n n = flatTr Q :=
    hfAlong.deriv.symm.trans (hSame.deriv_eq.trans hTrQ.deriv)
  have hg : DifferentiableAt ℝ g y :=
    flatTr.differentiableAt.comp y (hHd.mul (hCd.clm_apply (differentiableAt_const s)))
  have hgAlong : HasDerivAt (fun t : ℝ => g (y + t • n))
      (flatTr (P * Z s + H y * E n s)) 0 := by
    have h : HasDerivAt (fun t : ℝ => H (y + t • n) * C (y + t • n) s)
        (P * Z s + H y * E n s) 0 := by
      simpa only [Z, E, Pi.mul_apply, zero_smul, add_zero] using! hHN.mul (connection_line C y n s hCd)
    exact flatTr.hasFDerivAt.comp_hasDerivAt 0 h
  have hgFirst : fderiv ℝ g y n = flatTr (P * Z s + H y * E n s) :=
    (line_derivative_zero g y n hg).deriv.symm.trans hgAlong.deriv
  rw [hfSecond, hgFirst]
  exact triangle_second C y n m (H y)

#print axioms Knot036.Chart.triangle_curve

end Knot036.Chart
