import KnotHolonomy.ContractRevision20261020.NativeTensorScalarDerivativeBound
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverRegularizedNorm
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck

/-! Powers are formed from the SAME original tensor. The smooth scalar
regularization has no constant tail, and its first preferred coefficients
are derived from the original zero/first arrays. Its full-cover lift uses
the SAME original tensor lift and the actual cover metric. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeTensorRegularizedPower
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeCovariantCalculus NativeMetricCoordinates NativeTensorMultiplierCalculus
open NativeTensorScalarDerivativeBound NativeNormalCoverRegularizedNorm
open NativeNormalCoverScalarEnergy NativeOrbifoldTensorDeck

theorem nativeCoverTensor_power_smul_contDiffOn {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (rho : Model 4 → ℝ) (f : Model 4 → F)
    (U : Set (Model 4)) (hrho : ContDiffOn ℝ ∞ rho U) (hf : ContDiffOn ℝ ∞ f U)
    (m : ℕ) : ContDiffOn ℝ ∞ (fun z => (rho z)^m • f z) U :=
  (hrho.pow m).smul hf

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance nativePowerMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativePowerBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def nativeRegularizedPowerTensor {p : ℕ} (epsilon : ℝ) (m : ℕ) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p →
      Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact fun T q => (nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon T q)^m • T q

theorem nativeRegularizedPowerTensor_smooth {p : ℕ} (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (m : ℕ) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p),
      SmoothTensor ASDAdjoint.AdjointModel T →
      SmoothTensor ASDAdjoint.AdjointModel (nativeRegularizedPowerTensor S epsilon m T) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T hT
  exact smoothTensor_smul ASDAdjoint.AdjointModel T hT _
    ((nativeTensorRegularizedNorm_contMDiff S.bundle S.adjoint S.metricData.metric
      ASDDomains.coefficientBasis epsilon hepsilon T hT).pow m)

theorem nativeRegularizedPowerTensor_weighted {p : ℕ} (epsilon : ℝ) (m : ℕ) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (q : ASDGeometry.Complement S.completion),
      weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) (nativeRegularizedPowerTensor S epsilon m T) q =
      (nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
        ASDDomains.coefficientBasis epsilon T q)^m •
      weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) T q := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T q
  exact nativeScalarTensor_weighted ASDAdjoint.AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis T _ q

theorem nativeRegularizedPowerTensor_aestronglyMeasurable {p : ℕ}
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (m : ℕ) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p),
      SmoothTensor ASDAdjoint.AdjointModel T →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T) S.measure →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (nativeRegularizedPowerTensor S epsilon m T)) S.measure := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T hT hmT
  have hfun : weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) (nativeRegularizedPowerTensor S epsilon m T) =
      fun q => (nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
        ASDDomains.coefficientBasis epsilon T q)^m • weightedTensor ASDAdjoint.AdjointModel
          S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T q :=
    funext (nativeRegularizedPowerTensor_weighted S epsilon m T)
  rw [hfun]
  exact ((nativeTensorRegularizedNorm_contMDiff S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon hepsilon T hT).continuous.aestronglyMeasurable.pow m).smul hmT

theorem nativeRegularizedPowerScalarGradient_aestronglyMeasurable {p : ℕ}
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (m : ℕ) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T),
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T) S.measure →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val T hT)) S.measure →
      AEStronglyMeasurable (fun q => fun i : Fin 4 => mvfderiv (𝓡 4)
        (fun x => (nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
          ASDDomains.coefficientBasis epsilon T x)^m) q
        (metricFrame S.metricData.metric q i)) S.measure := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T hT hmT hmDT
  let rho := nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon T
  have hrho : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ rho :=
    nativeTensorRegularizedNorm_contMDiff S.bundle S.adjoint S.metricData.metric
      ASDDomains.coefficientBasis epsilon hepsilon T hT
  have hd : AEStronglyMeasurable (fun q => fun i : Fin 4 =>
      mvfderiv (𝓡 4) rho q (metricFrame S.metricData.metric q i)) S.measure :=
    nativeRegularizedTensorGradient_aestronglyMeasurable S.bundle S.adjoint S.metricData.metric
      ASDDomains.coefficientBasis S.reference S.nativeAdjoint S.measure
        epsilon hepsilon T hT hmT hmDT
  have hscalar : AEStronglyMeasurable (fun q => (m : ℝ) * (rho q)^(m-1)) S.measure :=
    aestronglyMeasurable_const.mul (hrho.continuous.aestronglyMeasurable.pow (m-1))
  have heq : (fun q => fun i : Fin 4 => mvfderiv (𝓡 4) (fun x => (rho x)^m) q
      (metricFrame S.metricData.metric q i)) =
      fun q => ((m : ℝ) * (rho q)^(m-1)) •
        (fun i : Fin 4 => mvfderiv (𝓡 4) rho q (metricFrame S.metricData.metric q i)) := by
    funext q i
    exact nativeScalarMvfderiv_pow rho q m ((hrho q).mdifferentiableAt (by simp)) _
  change AEStronglyMeasurable (fun q => fun i : Fin 4 =>
    mvfderiv (𝓡 4) (fun x => (rho x)^m) q (metricFrame S.metricData.metric q i)) S.measure
  rw [heq]
  exact hscalar.smul hd

theorem nativeRegularizedPowerTensor_derivative_aestronglyMeasurable {p : ℕ}
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (m : ℕ) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T),
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T) S.measure →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val T hT)) S.measure →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          (nativeRegularizedPowerTensor S epsilon m T)
          (nativeRegularizedPowerTensor_smooth S epsilon hepsilon m T hT))) S.measure := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T hT hmT hmDT
  let phi := fun q => (nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon T q)^m
  have hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi :=
    (nativeTensorRegularizedNorm_contMDiff S.bundle S.adjoint S.metricData.metric
      ASDDomains.coefficientBasis epsilon hepsilon T hT).pow m
  exact nativeCovariantScalarTensor_aestronglyMeasurable ASDAdjoint.AdjointModel
    S.metricData.metric ASDDomains.coefficientBasis S.nativeAdjoint.val S.measure T hT phi hphi
    hphi.continuous.aestronglyMeasurable
    (nativeRegularizedPowerScalarGradient_aestronglyMeasurable S epsilon hepsilon m T hT hmT hmDT)
    hmT hmDT

variable (hS : S.GeometryConditions)
include hS in
theorem nativeRegularizedPowerTensor_orbifold {p : ℕ} (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (m : ℕ) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p),
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p
        (nativeRegularizedPowerTensor S epsilon m T) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T hOrb s
  letI : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
      ASDAdjoint.AdjointModel) := ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
      ASDAdjoint.AdjointModel) := ContinuousMultilinearMap.normedSpace
  letI : Module ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
      ASDAdjoint.AdjointModel) := (inferInstance : NormedSpace ℝ
        (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)).toModule
  obtain ⟨f,hf,heq,hdeck⟩ := hOrb s
  have hE := actualCoverTensorEnergy_nonneg S hS s T f hf heq
  let rhoCover := actualCoverRegularizedTensorNorm nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) epsilon f
  have hrho : ContDiffOn ℝ ∞ rhoCover
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
    actualCoverRegularizedTensorNorm_contDiffOn nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) epsilon hepsilon f _ hf hE
  apply actualOrbifoldSmoothTensorInChart_of_smooth_pullback S.bundle (S.atlas.charts s)
    (nativeRegularizedPowerTensor S epsilon m T) (fun z => (rhoCover z)^m • f z)
    (nativeCoverTensor_power_smul_contDiffOn rhoCover f _ hrho hf m)
  intro z v
  change (rhoCover z.val)^m • f z.val v =
    (S.atlas.charts s).fiberIsometry z
      ((nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
        ASDDomains.coefficientBasis epsilon T (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z))^m •
        T (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
          (fun j => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v j)))
  rw [map_smul]
  rw [show rhoCover z.val = nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon T (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) from
      actualCoverRegularizedTensorNorm_eq_physical S hS s T f heq epsilon z,heq z v]

end KnotHolonomy.ContractRevision20261020.NativeTensorRegularizedPower
