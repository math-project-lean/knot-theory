import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompactPerturbation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualBodyHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualTail

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SourceCompactData
universe u v

def SameRegularSourceCompactDataExpected : Prop :=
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
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let μ := S.measure;
  let D := S.nativeAdjoint;
  let φ := S.weight;
  let ad := ASDAdjoint.AdjointModel;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Z := fun p : ℕ => CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) p 0;
  let val := fun (p : ℕ) (b : Tensor p) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
      ASDDomains.coefficientBasis (b q) : Z p);
  let SX₀ := ASDLinearization.SourceSpace μ 1;
  let TY₀ := ASDLinearization.TargetSpace μ 1;
  let Y := WithLp 2 (Lp (Z 0) 2 μ × Lp (Z 2) 2 μ);
  let ZY := WithLp 2 (Z 0 × Z 2);
  let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D 1;
  let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 1;
  let CG := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ;
  0 < ν → S.GeometryConditions →
  ∀ (isR : Bool → Prop),
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
  ∀ (endRegion : Bool → Set P),
    (∀ e, IsOpen (endRegion e)) →
    (∀ e q, q ∈ endRegion e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (a : Tensor 1) (aH : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 S.order),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 S.order φ aH a →
    ∀ (freeze : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ freeze →
      (∀ q : P, 0 ≤ freeze q ∧ freeze q ≤ 1) →
      let a₀ : Tensor 1 := fun q => freeze q • a q;
      let diff : Tensor 1 := fun q => a q - a₀ q;
      let F := EuclideanSpace ℝ (Fin 12);
      let H := Lp F 2 μ;
      ∀ (SX : Submodule ℝ SX₀) (TY : Submodule ℝ TY₀)
        (hSX : (SX : Set SX₀) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1)
        (hTY : (TY : Set TY₀) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1)
        (X : Type v) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
        (IX : X ≃L[ℝ] SX) (IY : H ≃L[ℝ] TY)
        (sourceIndex : CovariantSobolev.JetIndex (n := 4)
          (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
        (value : X →L[ℝ] H),
        (∀ x : X, (fun q : P => value x q) =ᵐ[μ] fun q =>
          (WithLp.toLp 2 (fun j : Fin 12 =>
            ((IX x : SX₀) 0 q) (sourceIndex.symm j)) : F)) →
      ∀ (targetFrame : P → F →ₗᵢ[ℝ] ZY),
        (∀ f : H, (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : TY₀)).1 0 q, (WithLp.ofLp (IY f : TY₀)).2 0 q))
          =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (signedR : P → ℝ), Measurable signedR →
      ∀ (r : Bool → P → ℝ),
        (∀ e q, q ∈ endRegion e → signedR q = ASDGeometry.endTimeSign e * r e q) →
        (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      ∀ (tailNorm : ℝ → ℝ) (Zlin : H →L[ℝ] H),
        Tendsto tailNorm atTop (𝓝 0) →
        (∀ R : ℝ, 0 < R → ∀ u : H,
          (∀ᵐ q ∂μ, |signedR q| ≤ R → u q = 0) → ‖Zlin u‖ ≤ tailNorm R * ‖u‖) →
      ∀ (D0 : Measure ℝ) (Kbody Kinput : Set P)
        (move : ℕ → ℝ → P → P) (b : ℕ → ℝ → P → F →L[ℝ] F),
        MeasurableSet Kbody → MeasurableSet Kinput →
        IsCompact (closure ((fun q : P => q.val) '' Kinput)) → IsFiniteMeasure D0 →
      ∀ (wmin wmax : ℝ) (moveBound matrixBound : ℕ → ℝ),
        0 < wmin → 0 < wmax →
        (∀ q ∈ Kbody, wmin ≤ φ q) → (∀ q ∈ Kinput, φ q ≤ wmax) →
        (∀ j, 0 ≤ moveBound j ∧ 0 ≤ matrixBound j) →
        Summable (fun j => moveBound j * matrixBound j) →
        (∀ j, Measurable (fun y : ℝ × P => move j y.1 y.2)) →
        (∀ j, AEStronglyMeasurable (fun y : ℝ × P => b j y.1 y.2) (D0.prod μ)) →
        (∀ j t, Measure.map (move j t) (μ.restrict Kbody) ≤
          ENNReal.ofReal ((moveBound j)^2) • μ.restrict Kinput) →
        (∀ j t q, q ∈ Kbody → move j t q ∈ Kinput ∧ ‖b j t q‖ ≤ matrixBound j) →
      let body (j : ℕ) (u : H) (q : P) : F := by
        classical
        exact if q ∈ Kbody then ∫ t : ℝ, if move j t q ∈ Kinput then
          (φ (move j t q) / φ q) • b j t q (u (move j t q)) else 0 ∂D0 else 0;
      ∃ (P₀ Pa Dfreeze : X →L[ℝ] H) (Omega : ℕ → X →L[ℝ] H),
        ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a₀ SX TY
          (IY.toContinuousLinearMap.comp (P₀.comp IX.symm.toContinuousLinearMap)) ∧
        ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX TY
          (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) ∧
        Dense {x : X | ∃ y : H, ((IX x : SX₀), (IY y : TY₀)) ∈ CG a₀} ∧
        (∀ b : Core, ∃ ya y₀ : TY₀, (jet b, ya) ∈ CG a ∧ (jet b, y₀) ∈ CG a₀) ∧
        Pa - P₀ = Dfreeze ∧
        IsCompactOperator (Dfreeze : X → H) ∧
        (∀ j x, (fun q => Omega j x q) =ᵐ[μ] body j (value x)) ∧
        (∀ j, IsCompactOperator (Omega j : X → H)) ∧
        Summable (fun j => ‖Omega j‖) ∧
      let C := Dfreeze + Zlin.comp value + ∑' j, Omega j;
      let Q := Pa + Zlin.comp value + ∑' j, Omega j;
        Q - P₀ = C ∧ IsCompactOperator (C : X → H)

/-- The unchanged V003 regular SOURCE constructs both original low operators
and their exact dense core before supplying the actual frozen difference, tail
and moving-base Hessian family. All witnesses use the same IX, IY and value map.
This theorem does not certify the still separate local inverse/Fredholm duties. -/
theorem regular_source_constructs_the_same_low_operators_and_compact_C_Q :
    SameRegularSourceCompactDataExpected.{u,v} := by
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
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro E J g μ D φ ad Tensor Z val SX₀ TY₀ Y ZY Core jet CG hν hGeom
    isR hRegular endRegion hOpen hRegion
    a aH ha freeze hfreeze hFreeze a₀ diff F H SX TY hSX hTY X _ _ _ IX IY
    sourceIndex value hValue targetFrame hRead
    signedR hSignedMeas r hSigned hRadial tailNorm Zlin hTail hZ
    D0 Kbody Kinput move b hBody hInput hCompactInput hD0
    wmin wmax moveBound matrixBound hmin hmax hWeightMin hWeightMax
    hBounds hSum hMove hB hDom hInside body
  obtain ⟨hWt, hpos, hφ, hiφ, hAll⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  have hOrd : 1 ≤ S.order := by
    have h := hGeom.order_admissible
    omega
  obtain ⟨P₀, Pa, hP₀, hPa, hDense, hCore⟩ :=
    OriginalASDRegularSourcePRO002LowRealizations.regular_source_constructs_original_frozen_and_unfrozen_low_operators
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY
      X IX IY targetFrame hRead a aH ha freeze hfreeze hFreeze
  obtain ⟨Dfreeze, Omega, hDiff, hDcompact, hOmegaRead, hOmegaCompact, hOmegaSum, hCQ⟩ :=
    OriginalASDRegularSourcePRO002CompactPerturbation.the_same_frozen_native_pair_supplies_the_actual_compact_C_and_Q
      S hν hGeom hOrd isR hWt hφ hpos a aH ha freeze hfreeze hFreeze
      SX TY X IX IY sourceIndex value hValue Pa P₀ hPa hP₀ hCore
      signedR hSignedMeas endRegion r hSigned hRegion hRadial tailNorm Zlin hTail hZ
      D0 Kbody Kinput move b hBody hInput hCompactInput hD0
      wmin wmax moveBound matrixBound hmin hmax hWeightMin hWeightMax
      hBounds hSum hMove hB hDom hInside
  exact ⟨P₀, Pa, Dfreeze, Omega, hP₀, hPa, hDense, hCore,
    hDiff, hDcompact, hOmegaRead, hOmegaCompact, hOmegaSum, hCQ⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SourceCompactData
