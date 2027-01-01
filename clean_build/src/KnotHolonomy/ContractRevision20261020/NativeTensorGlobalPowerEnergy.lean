import KnotHolonomy.ContractRevision20261020.NativeTensorRegularizedPowerBound
import KnotHolonomy.ContractRevision20261020.NativeRegularizedPowerLimit
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorGlobalSobolev

/-! The global Sobolev estimate is applied to actual regularized powers
of one original tensor. The resulting power-energy inequality retains
the SAME tensor and native first derivative after epsilon tends to zero.
The geometric constant precedes every integer power and every tensor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeTensorGlobalPowerEnergy
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeCovariantCalculus NativeMetricCoordinates NativeTensorMultiplierCalculus
open NativeTensorRegularizedPower NativeTensorRegularizedPowerBound NativeRegularizedPowerLimit
open NativeOrbifoldTensorGlobalSobolev NativeTimeSlabCover NativeCountableSobolevGluing

theorem nativePowerEnergy_ofReal {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) (m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ENNReal.ofReal (‖a‖^(2*(m+1)) + C * ‖a‖^(2*m) * ‖b‖^2) =
      ‖a‖ₑ^(2*(m+1)) + ENNReal.ofReal C * ‖a‖ₑ^(2*m) * ‖b‖ₑ^2 := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg (norm_nonneg a) (2*m))),
    ENNReal.ofReal_mul hC,ENNReal.ofReal_pow (norm_nonneg a) (2*(m+1)),
    ENNReal.ofReal_pow (norm_nonneg a) (2*m),ENNReal.ofReal_pow (norm_nonneg b) 2]
  simp only [ofReal_norm]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeGlobalPowerMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalOrbifoldTensor_global_energy_bound (p : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T),
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T) S.measure →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT))
          S.measure →
      (∫⁻ q, ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) T q‖ₑ^4 ∂S.measure) ≤ B *
      (∫⁻ q, ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ^2 +
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val T hT) q‖ₑ^2 ∂S.measure)^2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := originalOrbifoldTensor_uniform_slab_energy_bound S hS p
  refine ⟨C * 4^2,ENNReal.mul_lt_top hC (by norm_num),?_⟩
  intro T hT hOrb hmT hmDT
  have h := nativeGlobalIntegral_bound_of_local_quadratic S.measure
    (actualTimeSlab S.completion) (actualExpandedTimeSlab S.completion)
    (actualTimeSlab_measurable S.completion) (actualExpandedTimeSlab_measurable S.completion)
    (actualTimeSlab_cover S.completion)
    (fun q => ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) T q‖ₑ^4)
    (fun q => ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) T q‖ₑ^2 +
      ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val T hT) q‖ₑ^2)
    (hmT.enorm.pow_const 4) ((hmT.enorm.pow_const 2).add (hmDT.enorm.pow_const 2))
    C 4 (Eventually.of_forall (actualExpandedTimeSlab_overlap_le_four S.completion))
    (hbound T hT hOrb hmT hmDT)
  simpa only [mul_pow,mul_assoc] using h

theorem nativeRegularizedPowerTensor_energy_enorm_le {p : ℕ}
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (m : ℕ) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (q : ASDGeometry.Complement S.completion),
      ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeRegularizedPowerTensor S epsilon m T) q‖ₑ^2 +
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val (nativeRegularizedPowerTensor S epsilon m T)
            (nativeRegularizedPowerTensor_smooth S epsilon hepsilon m T hT)) q‖ₑ^2 ≤
      ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ^(2*(m+1)) + ENNReal.ofReal (2*(1+(m : ℝ)^2)) *
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ^(2*m) *
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val T hT) q‖ₑ^2 := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T hT q
  have hzero := pow_le_pow_left₀ (norm_nonneg _)
    (nativeRegularizedPowerTensor_norm_le S epsilon hepsilon.le m T q) 2
  have hfirst := nativeRegularizedPowerTensor_derivative_norm_sq_le S epsilon hepsilon m T hT q
  have h := ENNReal.ofReal_le_ofReal (add_le_add hzero hfirst)
  have heq : ENNReal.ofReal
      (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeRegularizedPowerTensor S epsilon m T) q‖^2 +
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val (nativeRegularizedPowerTensor S epsilon m T)
            (nativeRegularizedPowerTensor_smooth S epsilon hepsilon m T hT)) q‖^2) =
      ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeRegularizedPowerTensor S epsilon m T) q‖ₑ^2 +
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val (nativeRegularizedPowerTensor S epsilon m T)
            (nativeRegularizedPowerTensor_smooth S epsilon hepsilon m T hT)) q‖ₑ^2 := by
    rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _) 2,ENNReal.ofReal_pow (norm_nonneg _) 2,
      ofReal_norm,ofReal_norm]
  rw [heq] at h
  simp only [← pow_mul,show (m+1)*2 = 2*(m+1) from Nat.mul_comm _ _,
    show m*2 = 2*m from Nat.mul_comm _ _] at h
  rw [nativePowerEnergy_ofReal _ _ m _ (by positivity)] at h
  exact h

include hS in
theorem originalOrbifoldTensor_global_power_energy_bound (p : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (m : ℕ)
      (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T),
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T) S.measure →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT))
          S.measure →
      (∫⁻ q, ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) T q‖ₑ^(4*(m+1)) ∂S.measure) ≤ B *
      (∫⁻ q, ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ^(2*(m+1)) + ENNReal.ofReal (2*(1+(m : ℝ)^2)) *
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ^(2*m) *
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val T hT) q‖ₑ^2 ∂S.measure)^2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hbound⟩ := originalOrbifoldTensor_global_energy_bound S hS p
  refine ⟨B,hB,?_⟩
  intro m T hT hOrb hmT hmDT
  let N := fun q => ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1) T q‖
  let energy := fun q => ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) T q‖ₑ^(2*(m+1)) +
    ENNReal.ofReal (2*(1+(m : ℝ)^2)) * ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) T q‖ₑ^(2*m) *
    ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val T hT) q‖ₑ^2
  have hlimit := nativeRegularizedScalarPower_lintegral_le_of_uniform S.measure N hmT.norm
    (fun _ => norm_nonneg _) m 4 (B * (∫⁻ q, energy q ∂S.measure)^2)
  have hregularized : ∀ epsilon : ℝ, 0 < epsilon →
      (∫⁻ q, ‖(Real.sqrt (epsilon^2+(N q)^2)-epsilon)^m * N q‖ₑ^4 ∂S.measure) ≤
        B * (∫⁻ q, energy q ∂S.measure)^2 := by
    intro epsilon hepsilon
    let P := nativeRegularizedPowerTensor S epsilon m T
    have hP : SmoothTensor ASDAdjoint.AdjointModel P :=
      nativeRegularizedPowerTensor_smooth S epsilon hepsilon m T hT
    have hp := hbound P hP (nativeRegularizedPowerTensor_orbifold S hS epsilon hepsilon m T hOrb)
      (nativeRegularizedPowerTensor_aestronglyMeasurable S epsilon hepsilon m T hT hmT)
      (nativeRegularizedPowerTensor_derivative_aestronglyMeasurable S epsilon hepsilon m T hT hmT hmDT)
    have hi : (∫⁻ q, ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) P q‖ₑ^2 +
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val P hP) q‖ₑ^2 ∂S.measure) ≤ ∫⁻ q, energy q ∂S.measure :=
      lintegral_mono (nativeRegularizedPowerTensor_energy_enorm_le S epsilon hepsilon m T hT)
    have hg := hp.trans (_root_.mul_le_mul_right (ENNReal.pow_le_pow_left hi) B)
    have hfun : (fun q => ‖(Real.sqrt (epsilon^2+(N q)^2)-epsilon)^m * N q‖ₑ^4) =
        fun q => ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
          ASDDomains.coefficientBasis (fun _ => 1) P q‖ₑ^4 := by
      funext q
      change ‖(nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
        ASDDomains.coefficientBasis epsilon T q)^m * N q‖ₑ^4 = _
      rw [← nativeRegularizedPowerTensor_norm S epsilon hepsilon.le m T q,enorm_norm]
    rw [hfun]
    exact hg
  have hresult := hlimit hregularized
  simpa only [N,enorm_norm,energy,show (m+1)*4 = 4*(m+1) from Nat.mul_comm _ _] using hresult

end KnotHolonomy.ContractRevision20261020.NativeTensorGlobalPowerEnergy
