import KnotHolonomy.ContractRevision20261020.NativeTensorRegularizedPowerBound
import KnotHolonomy.ContractRevision20261020.NativeRegularizedPowerLimit
import KnotHolonomy.ContractRevision20261021.OrbifoldTensorGlobalSobolev
import KnotHolonomy.ContractRevision20261021.ASDDomains
import KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
import KnotHolonomy.ContractRevision20261020.NativeTensorGlobalPowerEnergy


/-!
E21 UNVERIFIED DRAFT. The same physical native tensor and its full covariant
jet family are used. All global vector coefficient norms and core carriers
are the E21 Borel versions. Only pointwise scalar bounds are reused across
the old/new representation boundary. No new Raw assumption, old/new MemLp
equivalence, boundedness conclusion as input, or index conclusion is added.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.TensorGlobalPowerEnergy
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates KnotHolonomy.ContractRevision20261020.NativeTensorMultiplierCalculus
open KnotHolonomy.ContractRevision20261020.NativeTensorRegularizedPower KnotHolonomy.ContractRevision20261020.NativeTensorRegularizedPowerBound KnotHolonomy.ContractRevision20261020.NativeRegularizedPowerLimit
open KnotHolonomy.ContractRevision20261021.OrbifoldTensorGlobalSobolev KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover KnotHolonomy.ContractRevision20261020.NativeCountableSobolevGluing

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
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeGlobalPowerMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalOrbifoldTensor_global_energy_bound (p : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (T : KnotHolonomy.FullContracts20261013.CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
      AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) T) S.measure →
      AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT))
          S.measure →
      (∫⁻ q, ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) T q‖ₑ^4 ∂S.measure) ≤ B *
      (∫⁻ q, ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ^2 +
        ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val T hT) q‖ₑ^2 ∂S.measure)^2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := KnotHolonomy.ContractRevision20261021.OrbifoldTensorGlobalSobolev.originalOrbifoldTensor_uniform_slab_energy_bound S hS p
  refine ⟨C * 4^2,ENNReal.mul_lt_top hC (by norm_num),?_⟩
  intro T hT hOrb hmT hmDT
  have h := nativeGlobalIntegral_bound_of_local_quadratic S.measure
    (actualTimeSlab S.completion) (actualExpandedTimeSlab S.completion)
    (actualTimeSlab_measurable S.completion) (actualExpandedTimeSlab_measurable S.completion)
    (actualTimeSlab_cover S.completion)
    (fun q => ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) T q‖ₑ^4)
    (fun q => ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) T q‖ₑ^2 +
      ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val T hT) q‖ₑ^2)
    (hmT.enorm.pow_const 4) ((hmT.enorm.pow_const 2).add (hmDT.enorm.pow_const 2))
    C 4 (Eventually.of_forall (actualExpandedTimeSlab_overlap_le_four S.completion))
    (hbound T hT hOrb hmT hmDT)
  simpa only [mul_pow,mul_assoc] using h

theorem nativeRegularizedPowerTensor_energy_enorm_le {p : ℕ}
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (m : ℕ) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (T : KnotHolonomy.FullContracts20261013.CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (q : ASDGeometry.Complement S.completion),
      ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (nativeRegularizedPowerTensor S epsilon m T) q‖ₑ^2 +
        ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val (nativeRegularizedPowerTensor S epsilon m T)
            (nativeRegularizedPowerTensor_smooth S epsilon hepsilon m T hT)) q‖ₑ^2 ≤
      ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ^(2*(m+1)) + ENNReal.ofReal (2*(1+(m : ℝ)^2)) *
        ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ^(2*m) *
        ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val T hT) q‖ₑ^2 := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T hT q
  simpa only [KnotHolonomy.ContractRevision20261021.PhysicalNormTransfer.weightedTensor_enorm_eq_original] using
    KnotHolonomy.ContractRevision20261020.NativeTensorGlobalPowerEnergy.nativeRegularizedPowerTensor_energy_enorm_le
      S epsilon hepsilon m T hT q

include hS in
theorem originalOrbifoldTensor_global_power_energy_bound (p : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (m : ℕ)
      (T : KnotHolonomy.FullContracts20261013.CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
      AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) T) S.measure →
      AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT))
          S.measure →
      (∫⁻ q, ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) T q‖ₑ^(4*(m+1)) ∂S.measure) ≤ B *
      (∫⁻ q, ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ^(2*(m+1)) + ENNReal.ofReal (2*(1+(m : ℝ)^2)) *
        ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ^(2*m) *
        ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val T hT) q‖ₑ^2 ∂S.measure)^2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hbound⟩ := KnotHolonomy.ContractRevision20261021.TensorGlobalPowerEnergy.originalOrbifoldTensor_global_energy_bound S hS p
  refine ⟨B,hB,?_⟩
  intro m T hT hOrb hmT hmDT
  let N := fun q => ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) T q‖
  let energy := fun q => ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) T q‖ₑ^(2*(m+1)) +
    ENNReal.ofReal (2*(1+(m : ℝ)^2)) * ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) T q‖ₑ^(2*m) *
    ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val T hT) q‖ₑ^2
  have hlimit := nativeRegularizedScalarPower_lintegral_le_of_uniform S.measure N hmT.norm
    (fun _ => norm_nonneg _) m 4 (B * (∫⁻ q, energy q ∂S.measure)^2)
  have hregularized : ∀ epsilon : ℝ, 0 < epsilon →
      (∫⁻ q, ‖(Real.sqrt (epsilon^2+(N q)^2)-epsilon)^m * N q‖ₑ^4 ∂S.measure) ≤
        B * (∫⁻ q, energy q ∂S.measure)^2 := by
    intro epsilon hepsilon
    let P := nativeRegularizedPowerTensor S epsilon m T
    have hP : KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel P :=
      nativeRegularizedPowerTensor_smooth S epsilon hepsilon m T hT
    have hp := hbound P hP (nativeRegularizedPowerTensor_orbifold S hS epsilon hepsilon m T hOrb)
      (KnotHolonomy.ContractRevision20261021.PhysicalNormTransfer.actualAdjoint_unweightedTensor_measurable
        S.bundle S.adjoint S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis p P hP).aestronglyMeasurable
      (KnotHolonomy.ContractRevision20261021.PhysicalNormTransfer.actualAdjoint_unweightedTensor_measurable
        S.bundle S.adjoint S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (p+1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val P hP)
        (nativeCovariantTensor_smooth ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1 P hP)).aestronglyMeasurable
    have hi : (∫⁻ q, ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) P q‖ₑ^2 +
        ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val P hP) q‖ₑ^2 ∂S.measure) ≤ ∫⁻ q, energy q ∂S.measure :=
      lintegral_mono (KnotHolonomy.ContractRevision20261021.TensorGlobalPowerEnergy.nativeRegularizedPowerTensor_energy_enorm_le S epsilon hepsilon m T hT)
    have hg := hp.trans (_root_.mul_le_mul_right (ENNReal.pow_le_pow_left hi) B)
    have hfun : (fun q => ‖(Real.sqrt (epsilon^2+(N q)^2)-epsilon)^m * N q‖ₑ^4) =
        fun q => ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) P q‖ₑ^4 := by
      funext q
      dsimp only [N]
      simp only [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original, KnotHolonomy.ContractRevision20261021.PhysicalNormTransfer.weightedTensor_enorm_eq_original]
      change ‖((nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis epsilon T q)^m * ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) T q‖)‖ₑ^4 = _
      rw [← nativeRegularizedPowerTensor_norm S epsilon hepsilon.le m T q,enorm_norm]
    rw [hfun]
    exact hg
  have hresult := hlimit hregularized
  simpa only [N,enorm_norm,energy,show (m+1)*4 = 4*(m+1) from Nat.mul_comm _ _] using hresult

#print axioms nativePowerEnergy_ofReal
#print axioms originalOrbifoldTensor_global_energy_bound
#print axioms nativeRegularizedPowerTensor_energy_enorm_le
#print axioms originalOrbifoldTensor_global_power_energy_bound

end KnotHolonomy.ContractRevision20261021.TensorGlobalPowerEnergy
