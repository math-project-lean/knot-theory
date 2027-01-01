import DiracFirst036
import TwinConnection

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1550000

open Set
open Topology
open scoped ContDiff

namespace Knot036.Chart

theorem sumConn_curvature (B : TangentConn) (K : Connection RGB) (d₀ : ScalarForm)
    (U : Set Plane) (hU : IsOpen U) (hb : ContDiffOn ℝ ∞ B U)
    (hk : ContDiffOn ℝ ∞ K U) (hl : ContDiffOn ℝ ∞ d₀ U) (hf : flatScalar d₀ U)
    (x : Plane) (hx : x ∈ U) (v w : Plane) :
    connectionField (sumConn B K d₀) x v w =
      spinLift (connectionField B x v w) + spread (connectionField K x v w) := by
  have hNear := hU.mem_nhds hx
  have hB : DifferentiableAt ℝ B x := (hb.contDiffAt hNear).differentiableAt (by simp)
  have hK : DifferentiableAt ℝ K x := (hk.contDiffAt hNear).differentiableAt (by simp)
  have hS : DifferentiableAt ℝ d₀ x := (hl.contDiffAt hNear).differentiableAt (by simp)
  have bDiff := (hasFDerivAt_const spinLift x).clm_comp hB.hasFDerivAt
  have kDiff := (hasFDerivAt_const spread x).clm_comp hK.hasFDerivAt
  have sDiff := (hasFDerivAt_const scalarEmbed x).clm_comp hS.hasFDerivAt
  have hd := (bDiff.add kDiff).add sDiff
  have hDer (r s : Plane) :
      fderiv ℝ (sumConn B K d₀) x r s =
        spinLift (fderiv ℝ B x r s) + spread (fderiv ℝ K x r s) +
          fderiv ℝ d₀ x r s • (1 : FlatOp) :=
    by
      have e := congrArg (fun L : Plane →L[ℝ] Plane →L[ℝ] FlatOp => L r s) hd.fderiv
      simp only [ContinuousLinearMap.comp_zero, add_zero] at e
      exact e
  have hLinear :
      fderiv ℝ (sumConn B K d₀) x v w - fderiv ℝ (sumConn B K d₀) x w v =
        spinLift (fderiv ℝ B x v w - fderiv ℝ B x w v) +
          spread (fderiv ℝ K x v w - fderiv ℝ K x w v) := by
    rw [hDer v w, hDer w v, hf x hx v w]
    simp only [map_sub]
    abel

  let p (r : Plane) : FlatOp := spinLift (B x r)
  let q (r : Plane) : FlatOp := spread (K x r)
  let c (r : Plane) : FlatOp := d₀ x r • (1 : FlatOp)
  have hpq (r s : Plane) : p r * q s = q s * p r :=
    (spinLift_isSpin (B x r)).commute (K x s)
  have hScalar (a : ℝ) (L : FlatOp) : (a • (1 : FlatOp)) * L = L * (a • (1 : FlatOp)) := by
    simp only [op_smul_mul, op_mul_smul, one_mul, mul_one]
  have hcp (r s : Plane) : c r * p s = p s * c r := hScalar (d₀ x r) (p s)
  have hcq (r s : Plane) : c r * q s = q s * c r := hScalar (d₀ x r) (q s)
  have hcc : c v * c w = c w * c v := hScalar (d₀ x v) (c w)
  have hProduct :
      sumConn B K d₀ x v * sumConn B K d₀ x w - sumConn B K d₀ x w * sumConn B K d₀ x v =
        spinLift (B x v * B x w - B x w * B x v) + spread (K x v * K x w - K x w * K x v) := by
    change (p v + q v + c v) * (p w + q w + c w) -
      (p w + q w + c w) * (p v + q v + c v) =
        spinLift (B x v * B x w - B x w * B x v) + spread (K x v * K x w - K x w * K x v)
    simp only [map_sub, spinLift_mul, spread_mul]
    change (p v + q v + c v) * (p w + q w + c w) -
      (p w + q w + c w) * (p v + q v + c v) =
        (p v * p w - p w * p v) + (q v * q w - q w * q v)
    simp only [add_mul, mul_add, hpq v w, hpq w v, hcp v w, hcp w v, hcq v w, hcq w v, hcc]
    abel
  simp only [connectionField, hLinear, hProduct, map_add]
  abel

#print axioms sumConn_curvature

end Knot036.Chart

end
