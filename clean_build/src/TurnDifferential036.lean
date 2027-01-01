import TurnPower036

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private theorem turn_basis_zero : planeTurn (axialBasis 0) = axialBasis 1 := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change planeTurn (axialBasis 0) 0 = axialBasis 1 0
    rw [(planeTurn_coord (axialBasis 0)).1]
    norm_num [axialBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
  · change planeTurn (axialBasis 0) 1 = axialBasis 1 1
    rw [(planeTurn_coord (axialBasis 0)).2]
    norm_num [axialBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]

theorem orthogonal_read (Q : Axis2 →L[ℝ] Axis2) (hn : ∀ z, ‖Q z‖ = ‖z‖) (z : Axis2) :
    pairComplex (Q z) = pairComplex (Q (axialBasis 0)) *
      ((z 0 : ℂ) + Complex.I * (Q.det : ℂ) * (z 1 : ℂ)) := by
  let u := Q (axialBasis 0)
  let w := Q (axialBasis 1)
  have hN (v : Axis2) : normTwo (Q v) = normTwo v := by
    rw [normTwo_sq, normTwo_sq, hn v]
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    simpa [u, normTwo, axialBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
      using hN (axialBasis 0)
  have hw : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    simpa [w, normTwo, axialBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
      using hN (axialBasis 1)
  have hSumBasis : normTwo (axialBasis 0 + axialBasis 1) = 2 := by
    norm_num [normTwo, axialBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply,
      PiLp.add_apply]
  have hSum : (u 0 + w 0) ^ 2 + (u 1 + w 1) ^ 2 = 2 := by
    simpa only [normTwo, map_add, PiLp.add_apply, u, w] using
      (hN (axialBasis 0 + axialBasis 1)).trans hSumBasis
  have hDot : u 0 * w 0 + u 1 * w 1 = 0 := by
    linear_combination (hSum - hu - hw) / 2
  have hArea : u 0 * w 1 - u 1 * w 0 = Q.det := acw_det Q
  have hw₀ : w 0 = -(u 1 * Q.det) := by
    linear_combination u 0 * hDot - u 1 * hArea - w 0 * hu
  have hw₁ : w 1 = u 0 * Q.det := by
    linear_combination u 1 * hDot + u 0 * hArea - w 1 * hu
  have hComplex : pairComplex w = pairComplex u * (Complex.I * (Q.det : ℂ)) := by
    apply Complex.ext
    · simpa [pairComplex_real, pairComplex_imag, Complex.mul_re, Complex.mul_im] using hw₀
    · simpa [pairComplex_real, pairComplex_imag, Complex.mul_re, Complex.mul_im] using hw₁
  have hz : z = z 0 • axialBasis 0 + z 1 • axialBasis 1 := by
    apply PiLp.ext
    intro i
    fin_cases i <;>
      norm_num [axialBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    pairComplex (Q z) = pairComplex (Q (z 0 • axialBasis 0 + z 1 • axialBasis 1)) :=
      congrArg (fun v : Axis2 => pairComplex (Q v)) hz
    _ = (z 0 : ℂ) * pairComplex u + (z 1 : ℂ) * pairComplex w := by
      simp only [map_add, map_smul, Complex.real_smul, u, w]
    _ = _ := by rw [hComplex]; dsimp only [u]; ring

private theorem eq_one_or_neg_one (q : ℝ) (h : q * q = 1) : q = 1 ∨ q = -1 := by
  have h₀ : (q - 1) * (q + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h₀ with h₁ | h₁
  · exact Or.inl (sub_eq_zero.mp h₁)
  · exact Or.inr (by linarith only [h₁])

private theorem determinant_locally_constant (Q : Axis2 → Axis2 →L[ℝ] Axis2) (x : Axis2)
    (hd : ContinuousAt Q x) (hs : ∀ᶠ y in 𝓝 x, (Q y).det * (Q y).det = 1) :
    ∀ᶠ y in 𝓝 x, (Q y).det = (Q x).det := by
  have hc : ContinuousAt (fun y => (Q y).det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hd
  have hBall : ∀ᶠ y in 𝓝 x, (Q y).det ∈ Metric.ball (Q x).det 1 :=
    hc.tendsto.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  have hx := hs.self_of_nhds
  filter_upwards [hs, hBall] with y hy hClose
  change dist (Q y).det (Q x).det < 1 at hClose
  rcases eq_one_or_neg_one _ hy with hy' | hy' <;> rcases eq_one_or_neg_one _ hx with hx' | hx'
  · exact hy'.trans hx'.symm
  · exfalso
    rw [hy', hx', Real.dist_eq] at hClose
    norm_num at hClose
  · exfalso
    rw [hy', hx', Real.dist_eq] at hClose
    norm_num at hClose
  · exact hy'.trans hx'.symm

private theorem power_ray_deriv {p : ℝ → ℂ} {k : ℂ} (hp : HasDerivAt p (k * p 0) 0) (m : ℕ) :
    HasDerivAt (fun r => p r ^ m) ((m : ℂ) * k * p 0 ^ m) 0 := by
  have hCoeff : (m : ℂ) * p 0 ^ (m - 1) * (k * p 0) = (m : ℂ) * k * p 0 ^ m := by
    cases m with
    | zero => simp
    | succ m => rw [Nat.succ_sub_one, pow_succ]; ring
  rw [← hCoeff]
  exact hp.pow m

theorem turnPower_connection (m : ℕ) (Q : Axis2 → Axis2 →L[ℝ] Axis2) (x v : Axis2)
    (a b : ℝ) (hd : DifferentiableAt ℝ Q x)
    (hs : ∀ᶠ y in 𝓝 x, (Q y).det * (Q y).det = 1)
    (hn : ∀ z, ‖Q x z‖ = ‖z‖)
    (hc : ∀ z, fderiv ℝ Q x v z + b • planeTurn (Q x z) = Q x (a • planeTurn z))
    (z : Axis2) :
    fderiv ℝ (fun y => turnPower m (Q y)) x v z +
        ((m : ℝ) * b) • planeTurn (turnPower m (Q x) z) =
      turnPower m (Q x) (((m : ℝ) * a) • planeTurn z) := by
  let p : Axis2 → ℂ := fun y => pairComplex (Q y (axialBasis 0))
  let q : ℝ := (Q x).det
  let k : ℂ := ((a * q - b : ℝ) : ℂ) * Complex.I
  let w : ℂ := (z 0 : ℂ) + Complex.I * (q : ℂ) * (z 1 : ℂ)
  let line : ℝ → Axis2 := fun r => x + r • v
  have hReadOne : pairComplex (Q x (axialBasis 1)) = p x * (Complex.I * (q : ℂ)) := by
    simpa [p, q, axialBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply] using
      orthogonal_read (Q x) hn (axialBasis 1)
  have hPdir : pairComplex (fderiv ℝ Q x v (axialBasis 0)) = k * p x := by
    have hEq : pairComplex (fderiv ℝ Q x v (axialBasis 0)) +
        (b : ℂ) * (Complex.I * p x) = (a : ℂ) * (p x * (Complex.I * (q : ℂ))) := by
      simpa only [map_add, map_smul, pairComplex_turn, turn_basis_zero, hReadOne,
        Complex.real_smul, p] using
        congrArg (fun u : Axis2 => pairComplex u) (hc (axialBasis 0))
    calc
      _ = (a : ℂ) * (p x * (Complex.I * (q : ℂ))) - (b : ℂ) * (Complex.I * p x) :=
        eq_sub_of_add_eq hEq
      _ = _ := by simp only [k, Complex.ofReal_sub, Complex.ofReal_mul]; ring
  have hLineZero : line 0 = x := by simp only [line, zero_smul, add_zero]
  have hLine : HasDerivAt line v 0 := by
    simpa only [line, one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hLineLim : Tendsto line (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa only [hLineZero] using hLine.continuousAt.tendsto
  let eval (u : Axis2) : (Axis2 →L[ℝ] Axis2) →L[ℝ] ℂ :=
    pairComplex.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ Axis2 u)
  have hPder : HasFDerivAt p ((eval (axialBasis 0)).comp (fderiv ℝ Q x)) (line 0) := by
    rw [hLineZero]
    exact (eval (axialBasis 0)).hasFDerivAt.comp x hd.hasFDerivAt
  have hPLine : HasDerivAt (fun r => p (line r)) (k * p (line 0)) 0 := by
    have h := hPder.comp_hasDerivAt (0 : ℝ) hLine
    change HasDerivAt (fun r => p (line r))
      (pairComplex (fderiv ℝ Q x v (axialBasis 0))) 0 at h
    simpa only [hPdir, hLineZero] using h
  have hPowerLine : HasDerivAt (fun r => p (line r) ^ m * w) ((m : ℂ) * k * (p x) ^ m * w) 0 := by
    simpa only [hLineZero] using (power_ray_deriv hPLine m).mul_const w
  let G : Axis2 → Axis2 →L[ℝ] Axis2 := fun y => turnPower m (Q y)
  let Φ : Axis2 → ℂ := fun y => pairComplex (G y z)
  have hG : DifferentiableAt ℝ G x :=
    ((turnPower_smooth m).contDiffAt.differentiableAt (by simp)).comp x hd
  have hΦ : HasFDerivAt Φ ((eval z).comp (fderiv ℝ G x)) (line 0) := by
    rw [hLineZero]
    exact (eval z).hasFDerivAt.comp x hG.hasFDerivAt
  have hΦLine : HasDerivAt (fun r => Φ (line r)) (pairComplex (fderiv ℝ G x v z)) 0 :=
    hΦ.comp_hasDerivAt (0 : ℝ) hLine
  have hLocal : (fun y => p y ^ m * w) =ᶠ[𝓝 x] Φ := by
    filter_upwards [determinant_locally_constant Q x hd.continuousAt hs] with y hy
    change p y ^ m * w = pairComplex (turnPower m (Q y) z)
    rw [turnPower_read, hy] <;> rfl
  have hLocalLine : (fun r : ℝ => p (line r) ^ m * w) =ᶠ[𝓝 (0 : ℝ)] (fun r => Φ (line r)) :=
    hLineLim.eventually hLocal
  have hDerivative : pairComplex (fderiv ℝ (fun y => turnPower m (Q y)) x v z) =
      (m : ℂ) * k * (p x) ^ m * w :=
    hΦLine.deriv.symm.trans (hLocalLine.symm.deriv_eq.trans hPowerLine.deriv)
  have hQsq : (q : ℂ) * (q : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, show q * q = 1 from hs.self_of_nhds, Complex.ofReal_one]
  have hProd : (q : ℂ) * Complex.I * (Complex.I * (q : ℂ)) = -1 := by
    calc
      _ = ((q : ℂ) * (q : ℂ)) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [hQsq, Complex.I_mul_I, one_mul]
  have hPlain : pairComplex (turnPower m (Q x) z) = (p x) ^ m * w := turnPower_read m (Q x) z
  have hTurn : pairComplex (turnPower m (Q x) (planeTurn z)) =
      ((q : ℂ) * Complex.I) * ((p x) ^ m * w) := by
    rw [turnPower_read, (planeTurn_coord z).1, (planeTurn_coord z).2, Complex.ofReal_neg]
    change (p x) ^ m * (-(z 1 : ℂ) + Complex.I * (q : ℂ) * (z 0 : ℂ)) = _
    calc
      _ = (p x) ^ m * ((q : ℂ) * Complex.I * (z 0 : ℂ) +
          ((q : ℂ) * Complex.I * (Complex.I * (q : ℂ))) * (z 1 : ℂ)) := by rw [hProd]; ring
      _ = _ := by dsimp only [w]; ring
  apply pairComplex.injective
  simp only [map_add, map_smul, Complex.real_smul, pairComplex_turn, hDerivative, hPlain, hTurn,
    k, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

#print axioms orthogonal_read
#print axioms turnPower_connection

end Knot036.Chart

end

