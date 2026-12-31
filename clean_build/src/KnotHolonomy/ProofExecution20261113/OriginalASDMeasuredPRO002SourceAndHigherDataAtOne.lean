import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SourceAndHigherData
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002EarlierFreeze
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002FreezeChange
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SourceCompactData
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportedAdjointReadouts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCommutation
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002HigherFreeze
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002HigherPerturbation
import KnotHolonomy.ContractRevision20261020.PositiveWeights
import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly
import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization
import KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Constructions
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeJets
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeSourceH1Read
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeHigherLocalRellich

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SourceAndHigherDataAtOne

universe u v

def SameMeasuredSourceAndHigherDataAtOneExpected : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S → ∀ (A : S.Solution),
  ∀ (hGeom : S.GeometryConditions), S.BoundaryIsFlat →
  ∀ (isR : Bool → Prop), isR false → KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
  letI : ∀ e : Bool, Decidable (isR e) := fun _ => Classical.propDecidable _;
  ∀ (hν : 0 < (ν : ℝ)) (zEnd : Bool → Circle) (ηEnd : Bool → ℝ),
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let EndH := fun e : Bool => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ);
  let EndT := fun e : Bool =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK e) hν (zEnd e) (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2;
  let σEnd := ASDGeometry.endTimeSign;
  let shiftEnd := fun e : Bool => if isR e then -(σEnd e) * S.delta e else 0;
  (∀ e : Bool,
    (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
    (∀ u : (EndT e).domain,
      (∀ z : (EndT e).domain, EndT e z = 0 → inner ℝ (u : EndH e) (z : EndH e) = 0) →
      ηEnd e * ‖(u : EndH e)‖ ≤ ‖EndT e u‖) ∧
    (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0) ∧
    (isR e → S.delta e < ηEnd e / 2)) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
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
  let μ := S.measure;
  let g := S.metricData.metric;
  let E := S.bundle;
  let D := S.nativeAdjoint;
  let J := S.adjoint;
  let φ := S.weight;
  let m := S.order;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  let lowX (x : XT m) : XT 1 :=
    WithLp.toLp 2 (fun j : Fin (1 + 1) =>
      x (Fin.castLE (by
        have h := hGeom.order_admissible
        change 1 + 1 ≤ S.order + 1
        omega : 1 + 1 ≤ m + 1) j));
  let lowY (y : YT m) : YT 1 :=
    WithLp.toLp 2
      (WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
        (WithLp.ofLp y).1 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)),
       WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
        (WithLp.ofLp y).2 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)));
  ∀ (a : ASDAdjoint.CovariantTensor E 1),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 (m-1) (fun _ => 1) A.val a →
  ∀ (aHigher : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 m φ aHigher a →
  ∀ (X Xm Ym : Type v)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Xm] [InnerProductSpace ℝ Xm] [CompleteSpace Xm]
    [NormedAddCommGroup Ym] [InnerProductSpace ℝ Ym] [CompleteSpace Ym],
  let F := EuclideanSpace ℝ (Fin 12);
  let N := EuclideanSpace ℝ (Fin 12);
  let H := Lp F 2 μ;
  let Y := Lp N 2 μ;
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  ∀ (D0 : Measure ℝ) (Kbody Kinput : Set P) (move : ℕ → ℝ → P → P)
    (b : ℕ → ℝ → P → F →L[ℝ] N) (Zlin : H →L[ℝ] Y)
    (Hzm HΩm : XT m →L[ℝ] YT m),
    MeasurableSet Kbody → MeasurableSet Kinput →
    IsCompact (closure ((fun p : P => p.val) '' Kbody)) →
    IsCompact (closure ((fun p : P => p.val) '' Kinput)) → IsFiniteMeasure D0 →
    ∀ (wmin wmax : ℝ) (moveBound matrixBound : ℕ → ℝ),
    0 < wmin → 0 < wmax →
    (∀ p ∈ Kbody, wmin ≤ φ p) → (∀ p ∈ Kinput, φ p ≤ wmax) →
    (∀ j, 0 ≤ moveBound j ∧ 0 ≤ matrixBound j) →
    Summable (fun j : ℕ => moveBound j * matrixBound j) →
    (∀ j, Measurable (fun y : ℝ × P => move j y.1 y.2)) →
    (∀ j, AEStronglyMeasurable (fun y : ℝ × P => b j y.1 y.2) (D0.prod μ)) →
    (∀ j t, Measure.map (move j t) (μ.restrict Kbody) ≤
      ENNReal.ofReal ((moveBound j)^2) • μ.restrict Kinput) →
    (∀ j t p, p ∈ Kbody → move j t p ∈ Kinput ∧ ‖b j t p‖ ≤ matrixBound j) →
    ∀ (signedR : P → ℝ) (tailNorm : ℝ → ℝ), Measurable signedR →
    Tendsto tailNorm atTop (𝓝 0) →
    (∀ R : ℝ, 0 < R → ∀ u : H,
      (∀ᵐ p ∂μ, |signedR p| ≤ R → u p = 0) →
      ‖Zlin u‖ ≤ tailNorm R * ‖u‖) →
    (∀ p, 0 < φ p) →
  ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (endRegion e)) →
    (∀ e, ∀ p ∈ endRegion e, signedR p = ASDGeometry.endTimeSign e * r e p) → Disjoint (endRegion false) (endRegion true) →
    (∀ e p, p ∈ endRegion e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
    (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
  ∀ (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
    (SXm : Submodule ℝ (XT m)) (TYm : Submodule ℝ (YT m))
    (IX : X ≃L[ℝ] SX₁) (IY : Y ≃L[ℝ] TY₁)
    (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm)
    (value : X →L[ℝ] H)
    (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    (SXm : Set (XT m)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D m →
    (TYm : Set (YT m)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    Function.Injective value →
    (∀ x : X, (fun p : P => value x p) =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT 1) 0 p) (sourceIndex.symm j)) : F)) →
    (∀ f : Y, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
    let body (j : ℕ) (u : H) (p : P) : N := by
      classical
      exact if p ∈ Kbody then
        ∫ t : ℝ, if move j t p ∈ Kinput then
          (φ (move j t p) / φ p) • b j t p (u (move j t p)) else 0 ∂D0 else 0;
    let restrictX₁ (k : ℕ) (hk : 1 ≤ k) (z : XT k) : XT 1 :=
      WithLp.toLp 2 (fun j : Fin (1 + 1) =>
        z (Fin.castLE (Nat.succ_le_succ hk) j));
    let restrictY₁ (k : ℕ) (y : YT k) : YT 1 :=
      WithLp.toLp 2
        (WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
          (WithLp.ofLp y).1 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (k - 1))) j)),
         WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
          (WithLp.ofLp y).2 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (k - 1))) j)));
    (∀ (k : ℕ) (hk : 1 ≤ k), k < m →
      ∃ SXk : Submodule ℝ (XT k),
        (SXk : Set (XT k)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D k ∧
        ∃ (Zk Ωk : SXk →L[ℝ] YT (k + 1)),
          (∀ z : SXk,
            Zk z ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference D (k + 1) ∧
            Ωk z ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference D (k + 1)) ∧
          (∀ (z : SXk) (u : X), restrictX₁ k hk (z : XT k) = (IX u : XT 1) →
            restrictY₁ (k + 1) (Zk z) = (IY (Zlin (value u)) : YT 1) ∧
            ∃ f : Y, restrictY₁ (k + 1) (Ωk z) = (IY f : YT 1) ∧
              (fun p : P => f p) =ᵐ[μ] fun p => ∑' j : ℕ, body j (value u) p)) →
    (∀ x : Xm, (Hzm + HΩm) (IXm x : XT m) ∈ TYm) →
    (∀ (x : Xm) (u : X), lowX (IXm x : XT m) = (IX u : XT 1) →
      lowY (Hzm (IXm x : XT m)) = (IY (Zlin (value u)) : YT 1) ∧
      ∃ f : Y, lowY (HΩm (IXm x : XT m)) = (IY f : YT 1) ∧
        (fun p : P => f p) =ᵐ[μ] fun p => ∑' j : ℕ, body j (value u) p) →
    ∃ (T : ℝ) (freeze : P → ℝ),
      T = 1 ∧ 0 ≤ T ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze ∧
      (∀ p, 0 ≤ freeze p ∧ freeze p ≤ 1) ∧
      (∀ p, p ∉ endRegion false ∪ endRegion true → freeze p = 1) ∧
      (∀ e, ∀ p ∈ endRegion e, r e p ≤ T → freeze p = 1) ∧
      (∀ e, ∀ p ∈ endRegion e, T+1 ≤ r e p → freeze p = 0) ∧
    let a₀ : ASDAdjoint.CovariantTensor E 1 := fun p => freeze p • a p;
    ∃ (P₀ Pa : X →L[ℝ] Y) (Pam : Xm →L[ℝ] Ym),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a₀ SX₁ TY₁
        (IY.toContinuousLinearMap.comp (P₀.comp IX.symm.toContinuousLinearMap)) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX₁ TY₁
        (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ a SXm TYm
        (IYm.toContinuousLinearMap.comp (Pam.comp IXm.symm.toContinuousLinearMap)) ∧
      ∃ (core : Set X) (corem : Set Xm),
        Dense core ∧ Dense corem ∧
        (∀ x : X, x ∈ core ↔ ∃ f : Y,
          ((IX x : XT 1), (IY f : YT 1)) ∈
            ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ a₀) ∧
        (∀ x : Xm, x ∈ corem ↔ ∃ f : Ym,
          ((IXm x : XT m), (IYm f : YT m)) ∈
            ASDLinearization.CoreGraph E J S.atlas g μ S.reference D m φ a) ∧
      ∃ (Dfreeze : X →L[ℝ] Y) (Omega : ℕ → X →L[ℝ] Y),
        Pa - P₀ = Dfreeze ∧
        (∀ (j : ℕ) (x : X), (fun p : P => Omega j x p) =ᵐ[μ] body j (value x)) ∧
        Summable (fun j : ℕ => ‖Omega j‖) ∧
      let C : X →L[ℝ] Y := Dfreeze + Zlin.comp value + ∑' j : ℕ, Omega j;
      let Q : X →L[ℝ] Y := Pa + Zlin.comp value + ∑' j : ℕ, Omega j;
      Q - P₀ = C ∧ IsCompactOperator (C : X → Y) ∧
      ∃ (Tmh : Xm →L[ℝ] Ym),
        (∀ x : Xm, (IYm (Tmh x) : YT m) =
          (Hzm + HΩm) (IXm x : XT m)) ∧
      let Qm := Pam + Tmh;
      ∃ (iX : Xm →L[ℝ] X) (iY : Ym →L[ℝ] Y),
        (∀ x : Xm, (IX (iX x) : XT 1) = lowX (IXm x : XT m)) ∧
        (∀ y : Ym, (IY (iY y) : YT 1) = lowY (IYm y : YT m)) ∧
        Function.Injective iX ∧ Function.Injective iY ∧
        iY.comp Qm = Q.comp iX ∧
        DenseRange iY

/-- The original T2 component construction is retained verbatim up through
Pa, Pam, Omega, Tmh, Q, Qm, iX and iY. Only the internal freeze and frozen P0
are then replaced using the same ClosedGraph uniqueness and compact difference.
The returned exact CoreGraph uses that actual new freeze on the same Raw S. -/
theorem measured_source_keeps_the_same_operators_with_the_separated_end_freeze :
    SameMeasuredSourceAndHigherDataAtOneExpected.{u,v} := by
  classical
  intro K disk ν omega S hFrame A hGeom hFlat isR hR hWeights
    hν zEnd ηEnd EndK EndH EndT σEnd shiftEnd hEnd P
    μ g E D J φ m XT YT lowX lowY a ha aHigher haHigher X Xm Ym
    iNGX iIPX iCX iNGXm iIPXm iCXm iNGYm iIPYm iCYm F N H Y J0 J2
    D0 Kbody Kinput move b Zlin Hzm HΩm hKbody hKinput hcBody hcInput ifin
    wmin wmax moveBound matrixBound hwmin hwmax hwminBound hwmaxBound hBoundPos hSummable
    hMoveMeas hBMeas hMap hMoveBody signedR tailNorm hsignedR hTailLim hTailEstimate hphi
    endRegion r hOpen hSignedR hDisjoint hEndRegion hRValue
    SX₁ TY₁ SXm TYm IX IY IXm IYm value sourceIndex targetFrame hSX₁ hTY₁ hSXm hTYm
    hValueInjective hValue hTarget body restrictX₁ restrictY₁ hHigherSteps hHigherMem hHigherComp
  letI : MeasurableSpace P := borel P
  have hm : 1 ≤ m := by
    have h := hGeom.order_admissible
    change 1 ≤ S.order
    omega
  have hνNat : 0 < ν := by exact_mod_cast hν
  obtain ⟨bodyWeight, freeze, hFreezeVal, hBodySupport, hSmooth, hBounds,
      hOff, hNear, hFar⟩ :=
    OriginalASDLinearizationToNativeFredholmPRO002HigherFreeze.same_original_geometry_has_the_actual_contract_freeze
      S hGeom endRegion r hEndRegion hRValue
  obtain ⟨P₀, Pa, Dfreeze, Omega, hP₀, hPa, hDense, hCore,
      hDiff, hDCompact, hOmega, hOmegaCompact, hSum, hQDiff, hCCompact⟩ :=
    OriginalASDRegularSourcePRO002SourceCompactData.regular_source_constructs_the_same_low_operators_and_compact_C_Q
      S hνNat hGeom isR hWeights endRegion hOpen hEndRegion
      a aHigher haHigher freeze hSmooth hBounds SX₁ TY₁ hSX₁ hTY₁ X IX IY
      sourceIndex value hValue targetFrame hTarget signedR hsignedR r hSignedR hRValue
      tailNorm Zlin hTailLim hTailEstimate D0 Kbody Kinput move b
      hKbody hKinput hcInput ifin wmin wmax moveBound matrixBound
      hwmin hwmax hwminBound hwmaxBound hBoundPos hSummable hMoveMeas hBMeas hMap hMoveBody
  obtain ⟨Pam, hPam, hDensem⟩ :=
    OriginalASDRegularSourcePRO002HigherRealizations.regular_source_constructs_the_same_original_higher_realization
      S hGeom isR hWeights endRegion hOpen hEndRegion TY₁ hTY₁ IY targetFrame hTarget
      m hm a aHigher haHigher SX₁
      (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) hPa
      SXm TYm hSXm hTYm Xm Ym IXm IYm
  obtain ⟨iX, iY, hiXValue, hiYValue, hiX, hiY, hPComm⟩ :=
    OriginalASDRegularSourcePRO002HigherCommutation.same_original_realizations_have_the_literal_commuting_inclusions
      S hGeom X Xm Ym SX₁ TY₁ SXm TYm IX IY IXm IYm hSX₁ hTY₁ hSXm hTYm
      a Pa Pam hPa hPam
  let Tmh : Xm →L[ℝ] Ym :=
    OriginalASDLinearizationToNativeFredholm.pro002_same_higher_target_perturbation
      SXm TYm IXm IYm Hzm HΩm hHigherMem
  have hTmh (x : Xm) : (IYm (Tmh x) : YT m) = (Hzm + HΩm) (IXm x : XT m) :=
    OriginalASDLinearizationToNativeFredholm.pro002_same_higher_target_perturbation_value
      SXm TYm IXm IYm Hzm HΩm hHigherMem x
  let lowYL : YT m →L[ℝ] YT 1 :=
    OriginalASDLinearizationToNativeFredholm.actualOriginalTargetJetRestriction S 1 m hm
  have hLowYL (y : YT m) : lowYL y = lowY y := by
    change OriginalASDLinearizationToNativeFredholm.actualOriginalTargetJetRestriction S 1 m hm y = _
    rw [OriginalASDLinearizationToNativeFredholm.actual_original_target_jet_restriction_value]
    simp only [OriginalASDLinearizationToNativeFredholm.actual_original_jet_restriction_value]
    rfl
  have hTComm : iY.comp Tmh = (Zlin.comp value + ∑' j, Omega j).comp iX := by
    apply OriginalASDLinearizationToNativeFredholm.pro002_same_high_hessian_commutes_with_the_literal_low_jets
      μ SX₁ TY₁ SXm TYm IX IY IXm IYm value Zlin Hzm HΩm hHigherMem
      lowX lowYL iX iY hiXValue
      (fun y => (hiYValue y).trans (hLowYL _).symm)
      Omega (fun j x => body j (value x)) hOmega hSum
    intro x u hxu
    simpa only [hLowYL] using hHigherComp x u hxu
  have hComm : iY.comp (Pam + Tmh) =
      (Pa + Zlin.comp value + ∑' j, Omega j).comp iX := by
    simpa only [add_assoc] using
      OriginalASDLinearizationToNativeFredholm.pro002_same_higher_and_lower_sums_commute
        Pa Pam (Zlin.comp value + ∑' j, Omega j) Tmh iX iY hPComm hTComm
  have hDensity : DenseRange iY := by
    apply OriginalASDMeasuredPRO002JetMeasurabilityAndDensity.actual_source_frames_make_the_given_literal_inclusion_dense
      S hFrame hGeom m hm TY₁ TYm hTY₁ hTYm Y Ym IY IYm iY
    intro y
    exact (hiYValue y).trans (hLowYL _).symm
  obtain ⟨freezeNew,hSmoothNew,hBoundsNew,hOffNew,hNearNew,hFarNew⟩ :=
    OriginalASDMeasuredPRO002EarlierFreeze.same_actual_end_maps_supply_the_contract_freeze_at_one
      S endRegion r hEndRegion hRValue
  obtain ⟨Pnew,hPnew,hDenseNew,hNewFreezeCompact⟩ :=
    OriginalASDMeasuredPRO002FreezeChange.same_unfrozen_operator_retains_its_value_under_a_new_actual_freeze
      S hνNat hGeom isR hWeights endRegion hOpen hEndRegion
      SX₁ TY₁ hSX₁ hTY₁ X IX IY targetFrame hTarget a aHigher haHigher Pa hPa
      freezeNew hSmoothNew hBoundsNew
  let Qactual : X →L[ℝ] Y := Pa + Zlin.comp value + ∑' j : ℕ, Omega j
  let Dnew : X →L[ℝ] Y := Pa - Pnew
  have hOldCompact : IsCompactOperator ((Qactual-P₀) : X →L[ℝ] Y) := by
    dsimp only [Qactual]
    rw [hQDiff]
    exact hCCompact
  have hOldFreezeCompact : IsCompactOperator ((Pa-P₀) : X →L[ℝ] Y) := by
    rw [hDiff]
    exact hDCompact
  have hNewDiff : Qactual-Pnew = Dnew + Zlin.comp value + ∑' j : ℕ, Omega j := by
    dsimp only [Qactual,Dnew]
    abel
  have hNewCompact : IsCompactOperator
      ((Dnew + Zlin.comp value + ∑' j : ℕ, Omega j) : X →L[ℝ] Y) := by
    rw [← hNewDiff]
    exact OriginalASDMeasuredPRO002FreezeChange.same_Q_keeps_its_compact_defect_after_an_actual_freeze_change
      Qactual Pa P₀ Pnew hOldCompact hOldFreezeCompact hNewFreezeCompact
  refine ⟨1, freezeNew, rfl, by norm_num, hSmoothNew, hBoundsNew, hOffNew, hNearNew, ?_,
    Pnew, Pa, Pam, hPnew, hPa, hPam,
    {x : X | ∃ f : Y, ((IX x : XT 1), (IY f : YT 1)) ∈
      ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ
        (fun p => freezeNew p • a p)},
    {x : Xm | ∃ f : Ym, ((IXm x : XT m), (IYm f : YT m)) ∈
      ASDLinearization.CoreGraph E J S.atlas g μ S.reference D m φ a},
    hDenseNew, hDensem, (fun _ => Iff.rfl), (fun _ => Iff.rfl),
    Dnew, Omega, rfl, hOmega, hSum, hNewDiff, hNewCompact,
    Tmh, hTmh, iX, iY, hiXValue, hiYValue, hiX, hiY, hComm, hDensity⟩
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hFarNew

#print axioms measured_source_keeps_the_same_operators_with_the_separated_end_freeze

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SourceAndHigherDataAtOne
