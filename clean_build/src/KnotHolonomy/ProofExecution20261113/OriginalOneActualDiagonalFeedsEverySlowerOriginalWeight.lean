import KnotHolonomy.ProofExecution20261113.OriginalBothEndRatesGiveTheSameSlowZeroRowInLp
import KnotHolonomy.ProofExecution20261113.OriginalBothReducibleEndsSupplyTheSameBoundedLowScalarOperator
import KnotHolonomy.ProofExecution20261113.OriginalTheChosenCorrectionSuppliesEveryOrderOfTheSameActualSolution
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalMeasuredReferenceRowsAndBothEndsBeforeAnySolution
import KnotHolonomy.ProofExecution20261113.OriginalOneParallelReferenceProvidesAllSixPhysicalScalarRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Classical Matrix.Norms.Elementwise
open OriginalTheActualTwoSourcesNeedNoAdditionalSupportForTheWeightedCorrection
open OriginalMeasuredReferenceRowsAndBothEndsBeforeAnySolution
open OriginalOneParallelReferenceProvidesAllSixPhysicalScalarRows
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open Pro002V004.OriginalActualCutoffLocalSlot
open OriginalASDClosedCarriersSupplyTheirSameFredholmSourceCoordinates
open OriginalASDHasItsActualSignedPhysicalEndCoordinates
open OriginalTheChosenCorrectionSuppliesEveryOrderOfTheSameActualSolution
open OriginalBothReducibleEndsSupplyTheSameBoundedLowScalarOperator
open OriginalBothEndRatesGiveTheSameSlowZeroRowInLp
open private both_actual_end_inverses_before_any_solution from
  KnotHolonomy.ProofExecution20261113.OriginalMeasuredReferenceRowsAndBothEndsBeforeAnySolution
open private the_reference_axis_and_every_diagonal_correction_use_the_given_split from
  KnotHolonomy.ProofExecution20261113.OriginalOneParallelReferenceProvidesAllSixPhysicalScalarRows

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualDiagonalFeedsEverySlowerOriginalWeight

universe u

theorem one_actual_diagonal_correction_feeds_every_slower_original_weight :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  Measured S →
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let complement : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  (¬ ∃ (Γ : ℕ → Forms)
    (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (h : P → V₂)
    (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
    (u : ℕ → P → V₂)
    (D : ℕ → P → ℝ),
    (∀ m, CovariantSobolev.SmoothTensor ℝ (tensor (Γ m))) ∧
    (∀ m s, ContDiffOn ℝ ∞ (liftΓ m s)
      (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) ∧
    (∀ m s, let C := (S.atlas.charts s).chart
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftΓ m s y.val v = Γ m (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
    (∀ m (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val → ∀ q : P,
        q.val = ASDGeometry.openEndMap (d := disk) side p → Γ m q = 0) ∧
    (∀ m s (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val →
      let C := (S.atlas.charts s).chart
      ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
        ASDGeometry.uniformizingMap G ν C z = ASDGeometry.openEndMap (d := disk) side p →
          liftΓ m s z = 0) ∧
    (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
    (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
    (∀ m, MemLp (u m) 2 μ) ∧
    MemLp h 2 μ ∧
    Tendsto (fun m => ∫ q, ‖u m q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ q, inner ℝ (u m q) (complement (u m q)) ∂μ)
      atTop (𝓝 1) ∧
    (∀ m, ∀ᵐ q ∂μ,
      let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ m p)
      let c := chartAt (Model 4) q
      let t := extChartAt (𝓡 4) q
      let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
      let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
        fun y => (α (t.symm y)).compContinuousLinearMap (L y)
      let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y q j) : Model 4)
      ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
      (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
      let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
      let z := c q
      let V := EuclideanSpace ℝ (Fin 3)
      let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
        WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
      (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
        (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧
      ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
      let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
      a₀ =ᶠ[𝓝 z] a ∧
      l z = d ∧
      fderiv ℝ l z (f 0) = -(σ * ρ) ∧
      (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
          extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      σ ^ 2 = 1 ∧
      u m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
      2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
      (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (A : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      u m q = six A A ∧
      2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) ∧
    (∀ m, Integrable (D m) μ) ∧
    Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0)) →
  0 < ν → Nonempty P → ActualFlatNormalConvention S → S.BoundaryIsFlat →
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
  let E := S.bundle;
  let J := S.adjoint;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
    ∀ (L : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
      (split : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      split.val q (((split.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        Aref (fun p => pr p.val (s p)) q v = pr q.val (Aref s q v)) →
    ∀ j₀ : ∀ q : P, ASDAdjoint.Fiber E q,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j₀ q) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
  ∀ γ : Forms,
  ASDClosedGraph.CurvatureRepresents E Aref (fun q => (γ q).smulRight (j₀ q)) →
  (∀ q, ‖j₀ q‖ = 1) →
  ∃ (lFast : ℝ) (β : ASDAdjoint.CovariantTensor E 1) (α : ∀ q : P, Tan q →L[ℝ] ℝ)
    (U : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref β)),
    0 < lFast ∧ CovariantSobolev.SmoothTensor ad β ∧
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 β ∧
    (∀ q (v : Tan q), β q ![v] = α q v • j₀ q) ∧
    U.val.val = ASDAdjoint.addToConnection E Aref β ∧
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) ∧
    ∃ j : ASDAdjoint.CovariantTensor E 0,
      (∀ q, j q 0 = j₀ q) ∧ CovariantSobolev.SmoothTensor ad j ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j ∧
      (∀ q, ‖j q 0‖ = 1) ∧
      (∀ q (v : Tan q), Dref.val (fun p => j p 0) q v = 0) ∧
      (∀ (q : P) (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
          ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
          ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) ∧
  ∀ (l : ℝ) (φ : P → ℝ), l ≤ lFast →
  let R := EndpointIndexContracts.withWeight S (fun _ => l) φ;
  R.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions R (fun _ => True) →
  let isR : Bool → Prop := fun _ => True;
  ∀ (hν : 0 < (ν : ℝ)) (zEnd : Bool → Circle) (ηEnd : Bool → ℝ),
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let EndH := fun e : Bool => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ);
  let EndT := fun e : Bool =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK e) hν (zEnd e) (R.boundary e).val (R.boundary e).property.1 (R.boundary e).property.2;
  (∀ e : Bool,
    (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
    (∀ u : (EndT e).domain,
      (∀ z : (EndT e).domain, EndT e z = 0 → inner ℝ (u : EndH e) (z : EndH e) = 0) →
      ηEnd e * ‖(u : EndH e)‖ ≤ ‖EndT e u‖) ∧
    (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0) ∧
    (isR e → R.delta e < ηEnd e / 2)) →
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Tensor := ASDAdjoint.CovariantTensor E
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  let X : (p k : ℕ) → Submodule ℝ (Jet p k) := originalNativeSobolevSubmodule R
  let hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier R;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val, by
      change x.val ∈ Native p k
      rw [← hX p k]
      exact x.property⟩
  let m := S.order
  let zeroY := fun (y : X 0 0) => y.val.ofLp 0;
  let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
          (fun _ => 1) (enc p k v) field;
  let Phys0 := fun x : S.Configuration =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1) (fun _ => 1) x;
  let Δ := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref β) DA;
  ∃ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
    (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
    ((SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1) ∧
    ((TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1) ∧
  ∃ Pref : SX →L[ℝ] TY,
    ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint 1 R.weight 0 SX TY Pref ∧
  ∃ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
    (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
    (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
        =ᵐ[S.measure] fun q => targetFrame q (f q)) ∧
  ∃ (a₀ : R.Solution) (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
    Phys0 a₀.val β ∧
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β ∧
    (∀ k : ℕ, m ≤ k → ∃ x : X 1 k, PhysOne 1 k x β) ∧
  ∃ L : X 0 2 →L[ℝ] X 0 0,
    ∀ (a : Core) (x : X 0 2), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q := by
  classical
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ Forms tensor hMeas perm complement hno
    hν hne hnormal hflat
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E J Aref D b ad Adj Tan Line split pr hpr hpar j₀ hact γ hF hunit
  obtain ⟨j,hj₀,hj,hOrbJ,hparj,hLift⟩ :=
    the_reference_axis_and_every_diagonal_correction_use_the_given_split
      S hS Line split hpr hpar j₀ hact
  have hu : ∀ q, ‖j q 0‖ = 1 := fun q => by rw [hj₀,hunit]
  have hF' : ASDClosedGraph.CurvatureRepresents E Aref
      (fun q => (γ q).smulRight (j q 0)) := by
    have h : (fun q => (γ q).smulRight (j q 0)) =
        (fun q => (γ q).smulRight (j₀ q)) := by funext q; rw [hj₀]
    rw [h]
    exact hF
  obtain ⟨hchart,f,hread⟩ :=
    the_actual_reference_has_every_scalar_chart_and_all_six_physical_l2_rows S hS hMeas
      hν hnormal hflat j γ hj hu hF'
  obtain ⟨_,_,_,_,_,_,_,_,_,lFast,ψ,hFast,_,hRegFast,_,_,_,_,hsolve⟩ :=
    the_actual_two_sources_need_no_additional_support_for_the_weighted_correction
      S hS hMeas.1 hno hν hne hnormal hflat 1 zero_lt_one
  obtain ⟨⟨_,_,hSD,hOrbSD,K,hK,hSupp,_⟩,α,β,_,hβ,haxis,hdiag,_,_,hcurl,hOrb,_,_,_,_,hw,_⟩ :=
    hsolve f γ hchart hread j hj (Eventually.of_forall hparj) 1 zero_lt_one
      (Eventually.of_forall hu) (Or.inl hF')
  have hax : ∀ q (v : Tan q), β q ![v] = α q v • j₀ q := by
    intro q v
    exact (haxis q ![v]).trans (congrArg (fun w => α q v • w) (hj₀ q))
  obtain ⟨U,hU,hprU,⟨DA⟩⟩ := hLift β α hβ hax
  refine ⟨lFast,β,α,U,DA,hFast,hβ,hOrb,hax,hU,hprU,
    j,hj₀,hj,hOrbJ,hu,hparj,?_,?_⟩
  · intro q v s
    rw [hparj,hax,← hj₀]
    let T := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    let r := T (j q 0)
    change T 0 s = r (T (α q v • j q 0) s) - T (α q v • j q 0) (r s)
    rw [map_zero T, map_smul T]
    change 0 = r (α q v • r s) - α q v • r (r s)
    exact (sub_eq_zero.mpr (map_smul r (α q v) (r s))).symm
  intro l φ hslow R hR hReg isR hνR zEnd ηEnd EndK EndH EndT hSpectral
    Zs T coef CoreA coreJet Tensor Jet Native Xall hXall enc m zeroY PhysOne Phys0 Δ
  obtain ⟨SX,TY,hSX,hTY,Pref,hPref,IY,targetFrame,hRead⟩ :=
    every_measured_source_already_has_its_reference_rows R hR hMeas hReg
  let _ := G.ambientSecondCountable
  refine ⟨SX,TY,hSX,hTY,Pref,hPref,IY,targetFrame,hRead,?_⟩
  have hm : 4 ≤ m := hR.order_admissible
  let r₀ := CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) β 0
  let read₀ := fun p : P => CFCMetricReadout.originalTensorReadout
    (V := Adj) (p := 1) ad g p b (β p)
  have hR₀ : r₀ = read₀ := by
    funext p
    exact actual_original_native_zero_jet_readout R 1 β p
  have hFastRead : MemLp (fun p => (ψ p)⁻¹ • r₀ p) 2 μ := by rw [hR₀]; exact hw
  obtain ⟨_,_,_,_,hz,_,_⟩ :=
    both_end_rates_give_the_same_slow_zero_row_in_lp R hν hR hMeas.1 β hβ hOrb
      (Xall 1 4) (hXall 1 4) isR hReg (fun _ => lFast) ψ hRegFast.1
      (fun _ _ => hslow) hFastRead
  change MemLp (fun p => (φ p)⁻¹ • r₀ p) 2 μ at hz
  rw [hR₀] at hz
  obtain ⟨_,endRegion,rTime,_,_,hHeight,hOpen,hDisjoint,hRegion,hTime,_⟩ :=
    the_original_asd_has_its_actual_signed_physical_end_coordinates R
  obtain ⟨SX',TY',_,_,_,unique,_,_,sourceIndex,value,hInj,hValue,_⟩ :=
    the_same_asd_closed_carriers_supply_their_fredholm_source_coordinates R hR
  obtain ⟨hxeq,hyeq⟩ := unique 1 SX TY hSX hTY
  subst SX
  subst TY
  refine both_actual_end_inverses_before_any_solution R hR hMeas hReg
    hνR zEnd ηEnd hSpectral endRegion rTime hOpen hRegion hTime hDisjoint hHeight
    (SX' 1) (TY' 1) hSX hTY Pref hPref IY targetFrame hRead
    sourceIndex (value 1) (hValue 1) (hInj 1) _ ?_
  intro h B hB χ₀ hχ₀ XL YL _ _ _ _ Pi Ai sIn sOut tIn tOut readL readN Jg Jh Dg Dh
    hLocal hInv n V chi hCompact hSuppChi hSum hSmooth hScalar hSupport hProfile
  obtain ⟨_,_,_,_,_,_,_,a₀,aH,ha₀,hAWeighted,_,_,hall⟩ :=
    the_chosen_correction_supplies_every_order_of_the_same_actual_solution
      R hν hR hMeas.1 β hβ hOrb j γ hF' α haxis hdiag hcurl hSD hOrbSD ⟨K,hK,fun p hp => (hSupp p hp).2.2⟩
      hz hReg endRegion hOpen hRegion (SX' 1) (TY' 1) hTY hSX Pref hPref
      IY targetFrame hRead sourceIndex (value 1) (hValue 1) (hInj 1) B hB χ₀ hχ₀ XL YL
      Pi Ai sIn sOut tIn tOut readL readN Jg Jh Dg Dh hLocal hInv
      hMeas.1 n V chi hCompact hSuppChi hSum hSmooth hScalar rTime hTime hSupport hProfile (Classical.choice hne) hm
  refine ⟨a₀,aH,ha₀,hAWeighted,?_,?_⟩
  · intro k hk
    obtain ⟨v,hv⟩ := hall k hk
    have hvX : v.val ∈ Xall 1 k := by
      change v.val ∈ (Xall 1 k : Set (Jet 1 k))
      rw [hXall 1 k]
      exact v.property
    exact ⟨⟨v.val,hvX⟩,hv⟩
  exact the_same_two_reducible_ends_supply_the_actual_bounded_low_scalar_operator
    R hR (fun p => (hMeas.1 p).2.2.2) hReg (Xall 0 2) (Xall 0 0)
    (hXall 0 2) (hXall 0 0) β DA aH hAWeighted

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  Measured S →
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let complement : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  (¬ ∃ (Γ : ℕ → Forms)
    (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (h : P → V₂)
    (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
    (u : ℕ → P → V₂)
    (D : ℕ → P → ℝ),
    (∀ m, CovariantSobolev.SmoothTensor ℝ (tensor (Γ m))) ∧
    (∀ m s, ContDiffOn ℝ ∞ (liftΓ m s)
      (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) ∧
    (∀ m s, let C := (S.atlas.charts s).chart
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftΓ m s y.val v = Γ m (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
    (∀ m (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val → ∀ q : P,
        q.val = ASDGeometry.openEndMap (d := disk) side p → Γ m q = 0) ∧
    (∀ m s (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val →
      let C := (S.atlas.charts s).chart
      ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
        ASDGeometry.uniformizingMap G ν C z = ASDGeometry.openEndMap (d := disk) side p →
          liftΓ m s z = 0) ∧
    (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
    (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
    (∀ m, MemLp (u m) 2 μ) ∧
    MemLp h 2 μ ∧
    Tendsto (fun m => ∫ q, ‖u m q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ q, inner ℝ (u m q) (complement (u m q)) ∂μ)
      atTop (𝓝 1) ∧
    (∀ m, ∀ᵐ q ∂μ,
      let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ m p)
      let c := chartAt (Model 4) q
      let t := extChartAt (𝓡 4) q
      let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
      let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
        fun y => (α (t.symm y)).compContinuousLinearMap (L y)
      let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y q j) : Model 4)
      ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
      (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
      let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
      let z := c q
      let V := EuclideanSpace ℝ (Fin 3)
      let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
        WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
      (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
        (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧
      ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
      let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
      a₀ =ᶠ[𝓝 z] a ∧
      l z = d ∧
      fderiv ℝ l z (f 0) = -(σ * ρ) ∧
      (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
          extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      σ ^ 2 = 1 ∧
      u m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
      2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
      (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (A : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      u m q = six A A ∧
      2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) ∧
    (∀ m, Integrable (D m) μ) ∧
    Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0)) →
  0 < ν → Nonempty P → ActualFlatNormalConvention S → S.BoundaryIsFlat →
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
  let E := S.bundle;
  let J := S.adjoint;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
    ∀ (L : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
      (split : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      split.val q (((split.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        Aref (fun p => pr p.val (s p)) q v = pr q.val (Aref s q v)) →
    ∀ j₀ : ∀ q : P, ASDAdjoint.Fiber E q,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j₀ q) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
  ∀ γ : Forms,
  ASDClosedGraph.CurvatureRepresents E Aref (fun q => (γ q).smulRight (j₀ q)) →
  (∀ q, ‖j₀ q‖ = 1) →
  ∃ (lFast : ℝ) (β : ASDAdjoint.CovariantTensor E 1) (α : ∀ q : P, Tan q →L[ℝ] ℝ)
    (U : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref β)),
    0 < lFast ∧ CovariantSobolev.SmoothTensor ad β ∧
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 β ∧
    (∀ q (v : Tan q), β q ![v] = α q v • j₀ q) ∧
    U.val.val = ASDAdjoint.addToConnection E Aref β ∧
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) ∧
    ∃ j : ASDAdjoint.CovariantTensor E 0,
      (∀ q, j q 0 = j₀ q) ∧ CovariantSobolev.SmoothTensor ad j ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j ∧
      (∀ q, ‖j q 0‖ = 1) ∧
      (∀ q (v : Tan q), Dref.val (fun p => j p 0) q v = 0) ∧
      (∀ (q : P) (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
          ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
          ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) ∧
  ∀ (l : ℝ) (φ : P → ℝ), l ≤ lFast →
  let R := EndpointIndexContracts.withWeight S (fun _ => l) φ;
  R.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions R (fun _ => True) →
  let isR : Bool → Prop := fun _ => True;
  ∀ (hν : 0 < (ν : ℝ)) (zEnd : Bool → Circle) (ηEnd : Bool → ℝ),
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let EndH := fun e : Bool => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ);
  let EndT := fun e : Bool =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK e) hν (zEnd e) (R.boundary e).val (R.boundary e).property.1 (R.boundary e).property.2;
  (∀ e : Bool,
    (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
    (∀ u : (EndT e).domain,
      (∀ z : (EndT e).domain, EndT e z = 0 → inner ℝ (u : EndH e) (z : EndH e) = 0) →
      ηEnd e * ‖(u : EndH e)‖ ≤ ‖EndT e u‖) ∧
    (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0) ∧
    (isR e → R.delta e < ηEnd e / 2)) →
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Tensor := ASDAdjoint.CovariantTensor E
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  let X : (p k : ℕ) → Submodule ℝ (Jet p k) := originalNativeSobolevSubmodule R
  let hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier R;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val, by
      change x.val ∈ Native p k
      rw [← hX p k]
      exact x.property⟩
  let m := S.order
  let zeroY := fun (y : X 0 0) => y.val.ofLp 0;
  let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
          (fun _ => 1) (enc p k v) field;
  let Phys0 := fun x : S.Configuration =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1) (fun _ => 1) x;
  let Δ := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref β) DA;
  ∃ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
    (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
    ((SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1) ∧
    ((TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1) ∧
  ∃ Pref : SX →L[ℝ] TY,
    ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint 1 R.weight 0 SX TY Pref ∧
  ∃ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
    (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
    (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
        =ᵐ[S.measure] fun q => targetFrame q (f q)) ∧
  ∃ (a₀ : R.Solution) (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
    Phys0 a₀.val β ∧
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β ∧
    (∀ k : ℕ, m ≤ k → ∃ x : X 1 k, PhysOne 1 k x β) ∧
  ∃ L : X 0 2 →L[ℝ] X 0 0,
    ∀ (a : Core) (x : X 0 2), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q := one_actual_diagonal_correction_feeds_every_slower_original_weight.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualDiagonalFeedsEverySlowerOriginalWeight
