import KnotHolonomy.ContractRevision20261020.NativeTensorRegularizedPower

/-! Uniform pointwise bounds for the literal regularized power tensor.
Both native Leibniz terms are controlled by the SAME original tensor and
its first native derivative. Constants do not depend on epsilon or T. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeTensorRegularizedPowerBound
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeCovariantCalculus NativeMetricCoordinates NativeTensorMultiplierCalculus
open NativeTensorScalarDerivativeBound NativeTensorRegularizedPower

theorem nativePower_energy_algebra (N R D G : ℝ) (m : ℕ)
    (hR : 0 ≤ R) (hRN : R ≤ N) (hG : G ≤ D^2) :
    2 * (R^m)^2 * D^2 + 2 * ((m : ℝ) * R^(m-1))^2 * G * N^2 ≤
      2 * (1+(m : ℝ)^2) * (N^m)^2 * D^2 := by
  have hN : 0 ≤ N := hR.trans hRN
  have hp (k : ℕ) : (R^k)^2 ≤ (N^k)^2 :=
    pow_le_pow_left₀ (pow_nonneg hR k) (pow_le_pow_left₀ hR hRN k) 2
  have hfirst : 2 * (R^m)^2 * D^2 ≤ 2 * (N^m)^2 * D^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp m) (by norm_num)) (sq_nonneg D)
  have hsecondG : 2 * ((m : ℝ) * R^(m-1))^2 * G * N^2 ≤
      2 * ((m : ℝ) * R^(m-1))^2 * D^2 * N^2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hG (by positivity)) (sq_nonneg N)
  cases m with
  | zero => simp
  | succ k =>
    have hsecondR : 2 * (((k+1 : ℕ) : ℝ) * R^k)^2 * D^2 * N^2 ≤
        2 * (((k+1 : ℕ) : ℝ) * N^k)^2 * D^2 * N^2 := by
      have h := mul_le_mul_of_nonneg_left (hp k)
        (show 0 ≤ 2 * (((k+1 : ℕ) : ℝ))^2 * D^2 * N^2 by positivity)
      convert h using 1 <;> ring
    have hbound := add_le_add hfirst (hsecondG.trans (by simpa only [Nat.add_sub_cancel] using hsecondR))
    calc
      _ ≤ 2 * (N^(k+1))^2 * D^2 +
          2 * (((k+1 : ℕ) : ℝ) * N^k)^2 * D^2 * N^2 := by
        simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel] using hbound
      _ = _ := by rw [pow_succ]; ring

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem nativeRegularizedPowerTensor_norm {p : ℕ} (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (m : ℕ) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (q : ASDGeometry.Complement S.completion),
      ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) (nativeRegularizedPowerTensor S epsilon m T) q‖ =
      (nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
        ASDDomains.coefficientBasis epsilon T q)^m *
      ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) T q‖ := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T q
  rw [nativeRegularizedPowerTensor_weighted S epsilon m T q,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (nativeTensorRegularizedNorm_bounds S.bundle S.adjoint
      S.metricData.metric ASDDomains.coefficientBasis epsilon hepsilon T q).1 m)]

theorem nativeRegularizedPowerTensor_norm_le {p : ℕ} (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (m : ℕ) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (q : ASDGeometry.Complement S.completion),
      ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) (nativeRegularizedPowerTensor S epsilon m T) q‖ ≤
      ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) T q‖^(m+1) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T q
  rw [nativeRegularizedPowerTensor_norm S epsilon hepsilon m T q,pow_succ]
  have hrho := nativeTensorRegularizedNorm_bounds S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon hepsilon T q
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrho.1 hrho.2 m) (norm_nonneg _)

theorem nativeRegularizedPowerTensor_derivative_norm_sq_le {p : ℕ}
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (m : ℕ) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (q : ASDGeometry.Complement S.completion),
      ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val (nativeRegularizedPowerTensor S epsilon m T)
          (nativeRegularizedPowerTensor_smooth S epsilon hepsilon m T hT)) q‖^2 ≤
      2 * (1+(m : ℝ)^2) *
        (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖^m)^2 *
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val T hT) q‖^2 := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T hT q
  let rho := nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon T
  have hrho : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ rho :=
    nativeTensorRegularizedNorm_contMDiff S.bundle S.adjoint S.metricData.metric
      ASDDomains.coefficientBasis epsilon hepsilon T hT
  let D := nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
  let G : ℝ := ∑ i : Fin 4, (mvfderiv (𝓡 4) rho q (metricFrame S.metricData.metric q i))^2
  have hgrad : (∑ i : Fin 4,
      (mvfderiv (𝓡 4) (fun x => (rho x)^m) q (metricFrame S.metricData.metric q i))^2) =
      ((m : ℝ) * (rho q)^(m-1))^2 * G := by
    simp_rw [nativeScalarMvfderiv_pow rho q m ((hrho q).mdifferentiableAt (by simp))]
    simp only [mul_pow,Finset.mul_sum,G]
  have hG : G ≤ ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) D q‖^2 :=
    nativeTensorRegularizedNorm_metric_gradient_sq_bound S.bundle S.adjoint S.metricData.metric
      ASDDomains.coefficientBasis S.reference S.nativeAdjoint epsilon hepsilon T hT q
  have h := nativeCovariantScalarTensor_norm_sq_bound ASDAdjoint.AdjointModel
    S.metricData.metric ASDDomains.coefficientBasis S.nativeAdjoint.val T hT
      (fun x => (rho x)^m) (hrho.pow m) q
  rw [hgrad] at h
  have hr := nativeTensorRegularizedNorm_bounds S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon hepsilon.le T q
  exact h.trans (by
    convert nativePower_energy_algebra
      ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) T q‖ (rho q)
      ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) D q‖ G m hr.1 hr.2 hG using 1 <;> ring)

end KnotHolonomy.ContractRevision20261020.NativeTensorRegularizedPowerBound
