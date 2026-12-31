import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRepresentativeIdentifiesItsActualFirstNativeJet
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice

import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightDriftAndCartanColumnWithMetricTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000





namespace KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
universe u

private def expectedPhysicalTrace : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let b := ASDDomains.coefficientBasis;
  let jread {k : ℕ} (W : Tensor k) := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) W;
  let coeff := fun (W : Tensor 0) => CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) W 0;
  let invScale := fun (W : Tensor 0) (q : P) => (S.weight q)⁻¹ • W q;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let diag := fun (i : Fin 4) (l : (Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension) => (fun _ : Fin 2 => i,l.2);
  (∀ q : P, S.weight q ≠ 0) →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  ∀ (aRef : Tensor 1), CovariantSobolev.SmoothTensor ad aRef →
    let Ac := ASDAdjoint.addToConnection E Aref aRef;
    ∀ (DA : ASDAdjoint.NativeAdjointConnection E J Ac),
    ∀ (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T),
      let U : Tensor 1 := fun q => (S.weight q)⁻¹ • T q;
      ∀ (hU : CovariantSobolev.SmoothTensor ad U) (TD TB : Tensor 2),
      let firstRef := AdjointFirstCovariantTensor.firstTensor E J g Dref.val U hU;
      let firstA := AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT;
      let corr : Tensor 2 := fun q => (S.weight q)⁻¹ • (TD+TB) q;
      let drift := fun (q : P) (v : Tan q) => (S.weight q)⁻¹ * mvfderiv (𝓡 4) S.weight q v;
      (∀ᵐ q ∂μ, ∀ v : Tan q, TD q ![v,v] = drift q v • T q ![v]) →
      (∀ᵐ q ∂μ, ∀ v : Tan q, TB q ![v,v] =
        originalAdjointCommutator (E.Fiber q) (aRef q ![v]) (T q ![v])) →
      ∀ (starRead trRead gaugeRead : P → Z),
        (∀ᵐ q ∂μ, ∀ l, starRead q l = -(∑ i : Fin 4, jread firstRef q (diag i l))) →
        (∀ᵐ q ∂μ, ∀ l, trRead q l = -(∑ i : Fin 4, jread corr q (diag i l))) →
        gaugeRead =ᵐ[μ] (fun q => starRead q + trRead q) →
        gaugeRead =ᵐ[μ] coeff (invScale (originalScalarMetricTrace E g firstA))

open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped MeasureTheory

open private originalNativeAdjoint_difference_on_smoothGerm from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations

private theorem smooth_smul_fun
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (weightFn : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ) ∞ weightFn →
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (fun q => weightFn q • T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro weightFn hφ p T hT
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
  intro U hU Y hY q hq
  have hTloc := ((AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J T).mp hT)
    U hU Y hY q hq
  have hAt := hTloc.contMDiffAt (hU.mem_nhds hq)
  exact ((hφ q).smul_section hAt).contMDiffWithinAt

section SmoothNativeGeometry
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

private theorem first_weight :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  ∀ (weightFn : P → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ weightFn)
    {p : ℕ} (T : ASDAdjoint.CovariantTensor E p) (hT : CovariantSobolev.SmoothTensor ad T),
    ∀ (q : P) (v : Fin (p+1) → TangentSpace (𝓡 4) q),
      AdjointFirstCovariantTensor.firstTensor E J g S.nativeAdjoint.val (fun x => weightFn x • T x)
        (smooth_smul_fun E J weightFn hφ T hT) q v =
      (mvfderiv (𝓡 4) weightFn q (v 0)) • T q (fun i => v i.succ) +
      weightFn q • AdjointFirstCovariantTensor.firstTensor E J g S.nativeAdjoint.val T hT q v := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let g := S.metricData.metric
  let D := S.nativeAdjoint.val
  let ad := ASDAdjoint.AdjointModel
  intro weightFn hφ p T hT q v
  let V := fun i : Fin (p+1) => FiberBundle.extend (Model 4) (v i)
  let Y := fun i : Fin p => V i.succ
  have hY (i : Fin p) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x,Y i x⟩ : TangentBundle (𝓡 4) P)) q :=
    FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i.succ)
  let σ : ASDAdjoint.Section E := fun x => T x (fun i => Y i x)
  have hσ := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J T hT q Y hY
  have hφq := (hφ q).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hLeib := D.isCovariantDerivativeOnUniv.leibniz hσ hφq
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D (fun x => weightFn x • T x)
    (smooth_smul_fun E J weightFn hφ T hT) q v =
      CovariantSobolev.jetAt ad g D (fun x => weightFn x • T x) 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D
      (fun x => weightFn x • T x) (smooth_smul_fun E J weightFn hφ T hT) q) v]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D T hT q v =
      CovariantSobolev.jetAt ad g D T 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D T hT q) v]
  simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
    CovariantSobolev.covariantStep,smul_apply]
  change D (fun x => weightFn x • σ x) q (V 0 q) - _ =
    (mvfderiv (𝓡 4) weightFn q (v 0)) • T q (fun i => v i.succ) +
      weightFn q • (D σ q (V 0 q) - _)
  have hLeibV := congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] ASDAdjoint.Fiber E q =>
    L (V 0 q)) hLeib
  change D (fun x => weightFn x • σ x) q (V 0 q) =
    (weightFn q • D σ q + (mvfderiv (𝓡 4) weightFn q).smulRight (σ q)) (V 0 q) at hLeibV
  rw [hLeibV]
  have hV (i : Fin (p+1)) : V i q = v i := FiberBundle.extend_apply_self _ _
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,← Finset.smul_sum,smul_sub,hV]
  change weightFn q • D σ q (v 0) + (mvfderiv (𝓡 4) weightFn q (v 0)) •
    T q (fun i => V i.succ q) - _ = _
  simp only [hV]
  abel

private theorem first_connection :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := fun q => FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := fun q => FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := fun q => FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  ∀ (a : ASDAdjoint.CovariantTensor E 1)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E S.reference.val.val a))
    {p : ℕ} (T : ASDAdjoint.CovariantTensor E p) (hT : CovariantSobolev.SmoothTensor ad T),
    ∀ (q : P) (v : Fin (p+1) → TangentSpace (𝓡 4) q),
      AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q v =
      AdjointFirstCovariantTensor.firstTensor E J g S.nativeAdjoint.val T hT q v +
      originalAdjointCommutator (E.Fiber q) (a q (fun _ => v 0)) (T q (fun i => v i.succ)) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := fun q => FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := fun q => FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := fun q => FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let g := S.metricData.metric
  let ad := ASDAdjoint.AdjointModel
  intro a DA p T hT q v
  let X := FiberBundle.extend (Model 4) (v 0)
  let Y := fun i : Fin p => FiberBundle.extend (Model 4) (v i.succ)
  let σ : ASDAdjoint.Section E := fun x => T x (fun i => Y i x)
  have hex (i : Fin p) :=
    FiberBundle.exists_contMDiffOn_extend (I := 𝓡 4) (k := ∞) (Model 4) (v i.succ)
  choose N hN hYs using hex
  obtain ⟨U,hUN,hU,hqU⟩ := mem_nhds_iff.mp (Filter.iInter_mem.mpr hN)
  have hY (i : Fin p) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x,Y i x⟩ : TangentBundle (𝓡 4) P)) U :=
    (hYs i).mono fun x hx => (mem_iInter.mp (hUN hx)) i
  have hσ := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT U hU Y hY
  have hd := originalNativeAdjoint_difference_on_smoothGerm S a DA σ U hU hσ q hqU (v 0)
  let C := originalAdjointCommutator (E.Fiber q) (a q (fun _ => v 0)) (T q (fun i => v i.succ))
  let I := ASDAdjoint.AdjointFiber.endInclusion (E.Fiber q)
  have hσq : σ q = T q (fun i => v i.succ) := by
    apply congrArg (T q)
    funext i
    exact FiberBundle.extend_apply_self _ _
  have hd' : DA.val σ q (v 0) - S.nativeAdjoint.val σ q (v 0) = C := by
    apply Subtype.ext
    change I (DA.val σ q (v 0) - S.nativeAdjoint.val σ q (v 0)) = I C
    rw [map_sub]
    change ASDAdjoint.AdjointFiber.toEnd _ (DA.val σ q (v 0)) -
      ASDAdjoint.AdjointFiber.toEnd _ (S.nativeAdjoint.val σ q (v 0)) = _
    rw [hd,hσq]
    rfl
  rw [show AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q v =
      CovariantSobolev.jetAt ad g DA.val T 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g DA.val T hT q) v]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g S.nativeAdjoint.val T hT q v =
      CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g S.nativeAdjoint.val T hT q) v]
  simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,CovariantSobolev.covariantStep]
  change DA.val σ q (X q) - _ = S.nativeAdjoint.val σ q (X q) - _ + C
  rw [show X q = v 0 from FiberBundle.extend_apply_self _ _]
  rw [← hd']
  abel

end SmoothNativeGeometry

/-- The actual weighted gauge readout is the normalized negative physical metric trace. -/
theorem the_same_original_high_gauge_diagonal_reads_give_its_literal_physical_trace :
    expectedPhysicalTrace.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan Tensor b jread coeff invScale Z diag hw0 hw
    aRef haRef Ac DA T hT U hU TD TB firstU firstAT corr drift
    hDrift hBracket starRead trRead gaugeRead hStar hTrace hAdd
  let W := ASDAdjoint.Fiber E
  let firstRef (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) : Tensor (p+1) :=
    fun q => AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q
  have j0_read {p : ℕ} (T : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0 q = jread T q := by
    apply PiLp.ext
    intro a
    simp only [jread,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    change CovariantSobolev.metricFiberCoefficient ad b q
      (T q (fun j => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (a.1 j)) q)) a.2 =
      CovariantSobolev.metricFiberCoefficient ad b q
      (T q (fun j => CovariantSobolev.metricFrame g q (a.1 j))) a.2
    simp only [FiberBundle.extend_apply_self] <;> rfl
  have weightCancel (q : P) (v : Tan q) (z : W q) :
      drift q v • (S.weight q • z) = mvfderiv (𝓡 4) S.weight q v • z := by
    rw [smul_smul]
    have hh : drift q v * S.weight q = mvfderiv (𝓡 4) S.weight q v := by
      dsimp [drift]
      field_simp [hw0 q]
    rw [hh]
  filter_upwards [hDrift,hBracket,hStar,hTrace,hAdd] with q hD hB hs ht ha
  apply PiLp.ext
  intro l
  let CF := CFCMetricReadout.originalFiberIsometry (V := W) ad q b
  let fr := CovariantSobolev.metricFrame g q
  have hSum : gaugeRead q l = starRead q l + trRead q l := by
    rw [ha] <;> rfl
  have hTscale : (fun q => S.weight q • U q) = T := by
    funext q
    exact smul_inv_smul₀ (hw0 q) _
  have hDiag (i : Fin 4) :
      firstU q ![fr i,fr i] + (S.weight q)⁻¹ • (TD+TB) q ![fr i,fr i] =
        (S.weight q)⁻¹ • firstAT q ![fr i,fr i] := by
    let v := fr i
    let xy : Fin 2 → Tan q := ![v,v]
    have hA : (fun l : Fin 1 => xy l.succ) = ![v] := funext fun l => by
      rw [Subsingleton.elim l 0]
      rfl
    have hC : (fun _ : Fin 1 => xy 0) = ![v] := funext fun l => by
      rw [Subsingleton.elim l 0]
      rfl
    have hBval : TB q xy = originalAdjointCommutator (E.Fiber q)
        (aRef q ![v]) (T q ![v]) := hB v
    have hDval : TD q xy = drift q v • T q ![v] := hD v
    have hConn := first_connection S aRef DA T hT q xy
    change firstAT q xy = firstRef 1 T hT q xy +
      originalAdjointCommutator (E.Fiber q) (aRef q (fun _ => xy 0))
        (T q (fun l : Fin 1 => xy l.succ)) at hConn
    have hW := first_weight S S.weight hw U hU q xy
    change firstRef 1 (fun q => S.weight q • U q) _ q xy = _ at hW
    have hjEq :
        firstRef 1 (fun q => S.weight q • U q)
            (smooth_smul_fun E J S.weight hw U hU) q xy = firstRef 1 T hT q xy := by
      change AdjointFirstCovariantTensor.firstTensor E J g Dref.val
        (fun q => S.weight q • U q) (smooth_smul_fun E J S.weight hw U hU) q xy =
        AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q xy
      simp only [AdjointFirstCovariantTensor.firstTensor_full_value,hTscale]
    rw [hjEq,hA] at hW
    have hVal : T q ![v] = S.weight q • U q ![v] :=
      (congrArg (fun F : Tensor 1 => F q ![v]) hTscale).symm
    change firstU q xy + (S.weight q)⁻¹ •
      (TD q xy + TB q xy) = (S.weight q)⁻¹ • firstAT q xy
    rw [hConn,hA,hC,hW,hDval,hBval]
    have hCancel : drift q v • T q ![v] =
        mvfderiv (𝓡 4) S.weight q v • U q ![v] := by
      rw [hVal]
      exact weightCancel q v (U q ![v])
    rw [hCancel]
    change _ = (S.weight q)⁻¹ • ((mvfderiv (𝓡 4) S.weight q v • U q ![v] +
      S.weight q • firstU q xy) + _)
    simp only [smul_add,inv_smul_smul₀ (hw0 q)]
    abel
  have coefDiag (T : Tensor 2) (i : Fin 4) :
      jread T q (diag i l) = CF (T q ![fr i,fr i]) l.2 := by
    have he : (fun _ : Fin 2 => fr i) = ![fr i,fr i] := by
      funext t
      fin_cases t <;> rfl
    simp only [jread,diag,CovariantWeakSobolev.weightedTensor,PiLp.toLp_apply,one_mul]
    change CovariantSobolev.metricFiberCoefficient ad b q (T q (fun _ => fr i)) l.2 = _
    rw [he] <;> rfl
  have finalCoeff :
      coeff (invScale (originalScalarMetricTrace E g (firstAT))) q l =
        -(∑ i : Fin 4, CF ((S.weight q)⁻¹ • firstAT q ![fr i,fr i]) l.2) := by
    change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1)
      (invScale (originalScalarMetricTrace E g (firstAT))) 0 q l = _
    rw [j0_read]
    simp only [jread,CovariantWeakSobolev.weightedTensor,PiLp.toLp_apply,one_mul]
    change CF ((S.weight q)⁻¹ • -(∑ i : Fin 4, firstAT q ![fr i,fr i])) l.2 = _
    let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin ASDDomains.coefficientDimension => ℝ) l.2).comp
      CF.toContinuousLinearMap
    change L ((S.weight q)⁻¹ • -(∑ i : Fin 4, firstAT q ![fr i,fr i])) =
      -(∑ i : Fin 4, L ((S.weight q)⁻¹ • firstAT q ![fr i,fr i]))
    rw [smul_neg,Finset.smul_sum,map_neg,map_sum]
  rw [hSum,hs l,ht l,finalCoeff,← neg_add,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [coefDiag,coefDiag]
  change CF (firstU q ![fr i,fr i]) l.2 +
    CF ((S.weight q)⁻¹ • (TD+TB) q ![fr i,fr i]) l.2 = _
  rw [← PiLp.add_apply,← map_add,hDiag]

end KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
