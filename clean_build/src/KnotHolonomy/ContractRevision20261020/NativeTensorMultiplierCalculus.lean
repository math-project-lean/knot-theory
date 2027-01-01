import KnotHolonomy.ContractRevision20261020.NativeTensorKato
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeSmoothLeibniz

/-! Actual scalar multiplication of the SAME native tensor and first jet.
Every metric coefficient is kept explicit. In particular measurability of
the multiplied derivative follows from actual coefficients, not from any
regularity assumption on the preferred-frame selector. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeTensorMultiplierCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeMetricCoordinates

def nativeTensorScalarDerivativeCoefficients {n r p : ℕ}
    (s : ℝ) (ds : Fin n → ℝ) (a : JetValue (n := n) (r := r) p 0)
    (da : JetValue (n := n) (r := r) p 1) : JetValue (n := n) (r := r) p 1 :=
  WithLp.toLp 2 fun index => s * da index + ds (index.1 (0 : Fin (p+1))) *
    a ((fun j => index.1 j.succ),index.2)

theorem nativeTensorScalarDerivativeCoefficients_continuous (n r p : ℕ) :
    Continuous (fun x : (ℝ × (Fin n → ℝ)) ×
      (JetValue (n := n) (r := r) p 0 × JetValue (n := n) (r := r) p 1) =>
      nativeTensorScalarDerivativeCoefficients x.1.1 x.1.2 x.2.1 x.2.2) := by
  unfold nativeTensorScalarDerivativeCoefficients
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro index
  fun_prop

def nativeTensorPairingCoefficients {n r p : ℕ}
    (a : JetValue (n := n) (r := r) p 0)
    (da : JetValue (n := n) (r := r) p 1) : Fin n → ℝ := fun dir =>
  ∑ index : Fin p → Fin n, ∑ out : Fin r,
    da (Fin.cons dir index,out) * a (index,out)

theorem nativeTensorPairingCoefficients_continuous (n r p : ℕ) :
    Continuous (fun x : JetValue (n := n) (r := r) p 0 ×
      JetValue (n := n) (r := r) p 1 => nativeTensorPairingCoefficients x.1 x.2) := by
  unfold nativeTensorPairingCoefficients
  apply continuous_pi
  intro dir
  fun_prop

section Generic
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
  (A : CovariantDerivative (𝓡 n) F V)

theorem nativeTensorDerivativePair_metricFrame_coefficients {p : ℕ}
    (T : Tensor (n := n) (V := V) p)
    (DT : Tensor (n := n) (V := V) (p+1)) (q : M) (dir : Fin n) :
    nativeTensorDerivativePair g q (T q) (DT q) (metricFrame g q dir) =
      nativeTensorPairingCoefficients
        (weightedTensor F g basis (fun _ => 1) T q)
        (weightedTensor F g basis (fun _ => 1) DT q) dir := by
  change (∑ index : Fin p → Fin n,
    ⟪DT q (Fin.cons (metricFrame g q dir) (fun j => metricFrame g q (index j))),
      T q (fun j => metricFrame g q (index j))⟫_ℝ) = _
  unfold nativeTensorPairingCoefficients
  apply Finset.sum_congr rfl
  intro index _
  rw [← actualMetricFiberCoefficient_inner F basis q]
  apply Finset.sum_congr rfl
  intro out _
  simp only [weightedTensor,PiLp.toLp_apply,one_mul]
  congr 2
  apply congrArg (DT q)
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> rfl

theorem nativeCovariantTensor_scalar_apply {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (phi : M → ℝ) (hphi : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ phi)
    (q : M) (v : Fin (p+1) → TangentSpace (𝓡 n) q) :
    nativeCovariantTensor F g A (fun x => phi x • T x)
      (smoothTensor_smul F T hT phi hphi) q v =
      phi q • nativeCovariantTensor F g A T hT q v +
        mvfderiv (𝓡 n) phi q (v 0) • T q (fun i => v i.succ) := by
  exact jetAt_one_smul_of_smoothTensor F g A T hT phi q v
    ((hphi q).mdifferentiableAt (by simp))

theorem nativeScalarTensor_weighted {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (phi : M → ℝ) (q : M) :
    weightedTensor F g basis (fun _ => 1) (fun x => phi x • T x) q =
      phi q • weightedTensor F g basis (fun _ => 1) T q := by
  apply PiLp.ext
  rintro ⟨index,out⟩
  simp only [weightedTensor,PiLp.toLp_apply,one_mul,ContinuousMultilinearMap.smul_apply,
    actualMetricFiberCoefficient_smul,PiLp.smul_apply,smul_eq_mul]

theorem nativeCovariantScalarTensor_weighted {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (phi : M → ℝ) (hphi : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ phi) (q : M) :
    weightedTensor F g basis (fun _ => 1)
      (nativeCovariantTensor F g A (fun x => phi x • T x)
        (smoothTensor_smul F T hT phi hphi)) q =
      nativeTensorScalarDerivativeCoefficients (phi q)
        (fun i => mvfderiv (𝓡 n) phi q (metricFrame g q i))
        (weightedTensor F g basis (fun _ => 1) T q)
        (weightedTensor F g basis (fun _ => 1) (nativeCovariantTensor F g A T hT) q) := by
  apply PiLp.ext
  rintro ⟨index,out⟩
  simp only [weightedTensor,nativeTensorScalarDerivativeCoefficients,PiLp.toLp_apply,one_mul,
    nativeCovariantTensor_scalar_apply F g A T hT phi hphi,
    actualMetricFiberCoefficient_add,actualMetricFiberCoefficient_smul]
  rfl

variable [MeasurableSpace M] (mu : Measure M)

theorem nativeCovariantScalarTensor_aestronglyMeasurable {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (phi : M → ℝ) (hphi : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ phi)
    (hmphi : AEStronglyMeasurable phi mu)
    (hmdphi : AEStronglyMeasurable
      (fun q => fun i : Fin n => mvfderiv (𝓡 n) phi q (metricFrame g q i)) mu)
    (hmT : AEStronglyMeasurable (weightedTensor F g basis (fun _ => 1) T) mu)
    (hmDT : AEStronglyMeasurable (weightedTensor F g basis (fun _ => 1)
      (nativeCovariantTensor F g A T hT)) mu) :
    AEStronglyMeasurable (weightedTensor F g basis (fun _ => 1)
      (nativeCovariantTensor F g A (fun x => phi x • T x)
        (smoothTensor_smul F T hT phi hphi))) mu := by
  have heq : weightedTensor F g basis (fun _ => 1)
      (nativeCovariantTensor F g A (fun x => phi x • T x)
        (smoothTensor_smul F T hT phi hphi)) = fun q =>
      nativeTensorScalarDerivativeCoefficients (phi q)
        (fun i => mvfderiv (𝓡 n) phi q (metricFrame g q i))
        (weightedTensor F g basis (fun _ => 1) T q)
        (weightedTensor F g basis (fun _ => 1) (nativeCovariantTensor F g A T hT) q) :=
    funext (nativeCovariantScalarTensor_weighted F g basis A T hT phi hphi)
  rw [heq]
  exact (nativeTensorScalarDerivativeCoefficients_continuous n r p).comp_aestronglyMeasurable
    ((hmphi.prodMk hmdphi).prodMk (hmT.prodMk hmDT))

end Generic

def nativeRegularizedTensorGradientCoefficients {n r p : ℕ} (epsilon : ℝ)
    (a : JetValue (n := n) (r := r) p 0)
    (da : JetValue (n := n) (r := r) p 1) : Fin n → ℝ := fun dir =>
  nativeTensorPairingCoefficients a da dir / Real.sqrt (epsilon^2+‖a‖^2)

theorem nativeRegularizedTensorGradientCoefficients_continuous (n r p : ℕ)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    Continuous (fun x : JetValue (n := n) (r := r) p 0 ×
      JetValue (n := n) (r := r) p 1 =>
      nativeRegularizedTensorGradientCoefficients epsilon x.1 x.2) := by
  unfold nativeRegularizedTensorGradientCoefficients
  apply continuous_pi
  intro dir
  apply Continuous.div
  · exact (continuous_pi_iff.mp (nativeTensorPairingCoefficients_continuous n r p)) dir
  · fun_prop
  · intro x
    exact (Real.sqrt_pos.mpr (by positivity : 0 < epsilon^2+‖x.1‖^2)).ne'

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) {r : ℕ} (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
local instance nativeMultiplierMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
variable (mu : ASDGeometry.VolumeMeasure G)

theorem nativeRegularizedTensorGradient_aestronglyMeasurable {p : ℕ}
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : SmoothTensor ASDAdjoint.AdjointModel T),
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T) mu →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT)) mu →
      AEStronglyMeasurable (fun q => fun i : Fin 4 =>
        mvfderiv (𝓡 4) (nativeTensorRegularizedNorm E J g basis epsilon T) q
          (metricFrame g q i)) mu := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT hmT hmDT
  have heq : (fun q => fun i : Fin 4 =>
      mvfderiv (𝓡 4) (nativeTensorRegularizedNorm E J g basis epsilon T) q
        (metricFrame g q i)) = fun q =>
      nativeRegularizedTensorGradientCoefficients epsilon
        (weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T q)
        (weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT) q) := by
    funext q i
    rw [nativeTensorRegularizedNorm_derivative E J g basis Aref Dref epsilon hepsilon T hT q,
      nativeTensorDerivativePair_metricFrame_coefficients ASDAdjoint.AdjointModel g basis]
    rfl
  rw [heq]
  exact Continuous.comp_aestronglyMeasurable₂
    (nativeRegularizedTensorGradientCoefficients_continuous 4 r p epsilon hepsilon) hmT hmDT

end KnotHolonomy.ContractRevision20261020.NativeTensorMultiplierCalculus
