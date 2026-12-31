import KnotHolonomy.ProofExecution20261113.OriginalTheOriginalHighGaugeAlreadyActsAtTheUniqueUnweightedPlacement
import KnotHolonomy.ProofExecution20261113.OriginalEveryPlacedActualSolutionHasASmoothCoreInEveryGaugeNeighborhood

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
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameHighGaugeTakesEveryPlacedSolutionToASmoothCore

universe u

private theorem act_preimage_mem
    {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (H : W →L[ℝ] ((A × ℝ) →L[ℝ] (A × ℝ)))
    (x : A) (V : Set A) (hV : V ∈ 𝓝 x) :
    (fun ξ => (NormedSpace.exp (H ξ) (x, (1 : ℝ))).1) ⁻¹' V ∈ 𝓝 (0 : W) := by
  let f (ξ : W) := (NormedSpace.exp (H ξ) (x, (1 : ℝ))).1
  let _ : NormedAlgebra ℚ ((A × ℝ) →L[ℝ] (A × ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have hE : Continuous (fun ξ => NormedSpace.exp (H ξ)) :=
    NormedSpace.exp_continuous.comp H.continuous
  have hf : Continuous f :=
    (hE.clm_apply (continuous_const (y := (x, (1 : ℝ))))).fst
  have hf0 : f 0 = x := by
    simp [f, NormedSpace.exp_zero]
  exact (hf.continuousAt (x := 0)).preimage_mem_nhds (show V ∈ 𝓝 (f 0) by rwa [hf0])

theorem the_same_high_gauge_takes_every_placed_solution_to_a_smooth_core :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
  ∀ (S : ASDSetup.Raw.{u} disk ν omega), S.boundary = S₀.boundary →
  (∀ e, 8 * S.delta e * C < 1) → (∀ e, 2 * S.delta e ^ 2 * M ^ 2 ≤ 1) →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  Measured S →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let Tensor := ASDAdjoint.CovariantTensor E
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  let X : (p k : ℕ) → Submodule ℝ (Jet p k) := originalNativeSobolevSubmodule S
  let hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val, by
      change x.val ∈ Native p k
      rw [← hX p k]
      exact x.property⟩
  let m := S.order
  let Ah := X 1 m
  let Phys := fun x : Ah =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x);
  let zeroY := fun (y : X 0 0) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  ∀ j : T,
    CovariantSobolev.SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) →
  ∀ L : X 0 2 →L[ℝ] X 0 0,
    (∀ (a : Core) (x : X 0 2), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  ActualSourceFrameReads S →
  P → ∀ hm : 4 ≤ m,
  ∀ (endRegion : Bool → Set P) (rTime : Bool → P → ℝ),
    (∀ e, IsOpen (endRegion e)) →
    (∀ e q, q ∈ endRegion e ↔
      ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
    (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
    1 < z.2.val → rTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
  ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
    (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
    (_hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1)
    (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1)
    (Pref : SX →L[ℝ] TY),
    ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
  ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
    (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
    (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
        =ᵐ[S.measure] fun q => targetFrame q (f q)) →
  ∀ Yall : (k : ℕ) → Submodule ℝ (ASDLinearization.TargetSpace μ (k + 1)),
    (∀ k, (Yall k : Set _) = ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref (k + 1)) →
  (∀ k : ℕ, m ≤ k → ∃ v : X 1 k,
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k
      (fun _ => 1) (enc 1 k v) β) →
  ∀ Yref : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
    (Yref : Set (ASDLinearization.TargetSpace S.measure m)) =
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m →
  let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
          (fun _ => 1) (enc p k v) field;
  let Phys0 := fun x : S.Configuration =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1) (fun _ => 1) x;
  ∀ a₀ : S.Solution, Phys0 a₀.val β →
  ∃ incl : Ah → S.Configuration, Continuous incl ∧ Function.Injective incl ∧
    incl 0 = a₀.val ∧
    (∀ (x : Ah) (b : Tensor 1), PhysOne 1 m x b →
      Phys0 (incl x) (fun q => β q + φ q • b q)) ∧
    ∀ (s : S.Solution) (x : Ah), s.val = incl x →
      ∀ V ∈ 𝓝 x, ∃ z ∈ V, S.Equivalent s.val (incl z) ∧
        ∃ F : Tensor 1,
          let Y : Tensor 1 := fun q => S.weight q • F q
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel F ∧
          PhysOne 1 m z F ∧
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Y ∧
          Phys z Y ∧
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1)
            (fun _ => 1) (incl z) (fun q => β q + Y q) ∧
          ∃ core : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 m,
            core.val.val = F ∧ ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m core = z.val := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he hω hu hflat₀ hcollar
  refine Exists.elim (OriginalTheOriginalHighGaugeAlreadyActsAtTheUniqueUnweightedPlacement.the_original_high_gauge_already_acts_at_the_unique_unweighted_placement
    S₀ ell z₀ hν he hω hu hflat₀ hcollar) ?_
  intro C hCP
  refine Exists.elim hCP ?_
  intro M hBoth
  refine ⟨C,M,hBoth.1,hBoth.2.1,?_⟩
  intro S hs hgap hsmall G P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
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
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref b ad hS Adj Tan hMeas μ Z
    T coef φ Core coreJet hWeight
    Tensor Jet Native X hX enc m Ah Phys zeroY β A DA aH hAWeighted
    j hj hOrb hj0 hCom Δ c₀ hc₀ L hL hFrames q₀ hm endRegion rTime hOpen hRegion hR
    SX TY hSX hTY Pref hPref IY targetFrame hRead Yall hYall ha Yref hYref PhysOne Phys0 a₀ ha₀
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val}
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain)
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0
  let cR : Tensor 0 := fun p => χ true p • j p
  let U := X 0 (m+1)
  have hBundle := hBoth.2.2 S hs hgap hsmall hS hMeas hWeight X hX
    β DA aH hAWeighted j hj hOrb hj0 hCom c₀ hc₀ L hL
  obtain ⟨hφ, incl, hCont, hInj, _, hPlace, Λ, hΛ, Ehigh, dA, gauge, hGauge, hcomp,
    bracket, hbracket, H, hH, hequiv⟩ := hBundle
  have hn : 0 < ν := by exact_mod_cast hν
  obtain ⟨loc, _, _, hZero, hUnique, hOrbit⟩ :=
    OriginalEveryPlacedActualSolutionHasASmoothCoreInEveryGaugeNeighborhood.every_placed_actual_solution_has_a_smooth_core_in_every_gauge_neighborhood
      S hn hS hFrames hφ cR bracket hbracket q₀ hm (fun _ => True) hWeight
      endRegion rTime hOpen hRegion hR SX TY hSX hTY Pref hPref
      IY targetFrame hRead Λ hΛ Ehigh dA gauge hcomp H hH Yall hYall
      β ha DA hGauge Yref hYref a₀ ha₀
  have hloc := hUnique incl hPlace
  subst loc
  refine ⟨incl, hCont, hInj, hZero, hPlace, ?_⟩
  intro s x hsx V hV
  have hClosed : IsClosed (X 1 m : Set (Jet 1 m)) := by
    rw [hX 1 m]
    exact isClosed_closure
  let _ : CompleteSpace Ah := hClosed.completeSpace_coe
  let _ : IsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) :=
    @NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
      (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
        (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))))
  let f (ξ : U × ℝ) := (NormedSpace.exp (H ξ) (x, (1 : ℝ))).1
  have hO : f ⁻¹' V ∈ 𝓝 (0 : U × ℝ) := act_preimage_mem H x V hV
  obtain ⟨ξ, hξ, hEq, hCore⟩ := hOrbit hequiv s x hsx (f ⁻¹' V) hO
  exact ⟨f ξ, hξ, hEq, hCore⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
  ∀ (S : ASDSetup.Raw.{u} disk ν omega), S.boundary = S₀.boundary →
  (∀ e, 8 * S.delta e * C < 1) → (∀ e, 2 * S.delta e ^ 2 * M ^ 2 ≤ 1) →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  Measured S →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let Tensor := ASDAdjoint.CovariantTensor E
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  let X : (p k : ℕ) → Submodule ℝ (Jet p k) := originalNativeSobolevSubmodule S
  let hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val, by
      change x.val ∈ Native p k
      rw [← hX p k]
      exact x.property⟩
  let m := S.order
  let Ah := X 1 m
  let Phys := fun x : Ah =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x);
  let zeroY := fun (y : X 0 0) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  ∀ j : T,
    CovariantSobolev.SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) →
  ∀ L : X 0 2 →L[ℝ] X 0 0,
    (∀ (a : Core) (x : X 0 2), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  ActualSourceFrameReads S →
  P → ∀ hm : 4 ≤ m,
  ∀ (endRegion : Bool → Set P) (rTime : Bool → P → ℝ),
    (∀ e, IsOpen (endRegion e)) →
    (∀ e q, q ∈ endRegion e ↔
      ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
    (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
    1 < z.2.val → rTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
  ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
    (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
    (_hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1)
    (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1)
    (Pref : SX →L[ℝ] TY),
    ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
  ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
    (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
    (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
        =ᵐ[S.measure] fun q => targetFrame q (f q)) →
  ∀ Yall : (k : ℕ) → Submodule ℝ (ASDLinearization.TargetSpace μ (k + 1)),
    (∀ k, (Yall k : Set _) = ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref (k + 1)) →
  (∀ k : ℕ, m ≤ k → ∃ v : X 1 k,
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k
      (fun _ => 1) (enc 1 k v) β) →
  ∀ Yref : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
    (Yref : Set (ASDLinearization.TargetSpace S.measure m)) =
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m →
  let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
          (fun _ => 1) (enc p k v) field;
  let Phys0 := fun x : S.Configuration =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1) (fun _ => 1) x;
  ∀ a₀ : S.Solution, Phys0 a₀.val β →
  ∃ incl : Ah → S.Configuration, Continuous incl ∧ Function.Injective incl ∧
    incl 0 = a₀.val ∧
    (∀ (x : Ah) (b : Tensor 1), PhysOne 1 m x b →
      Phys0 (incl x) (fun q => β q + φ q • b q)) ∧
    ∀ (s : S.Solution) (x : Ah), s.val = incl x →
      ∀ V ∈ 𝓝 x, ∃ z ∈ V, S.Equivalent s.val (incl z) ∧
        ∃ F : Tensor 1,
          let Y : Tensor 1 := fun q => S.weight q • F q
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel F ∧
          PhysOne 1 m z F ∧
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Y ∧
          Phys z Y ∧
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1)
            (fun _ => 1) (incl z) (fun q => β q + Y q) ∧
          ∃ core : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 m,
            core.val.val = F ∧ ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m core = z.val := the_same_high_gauge_takes_every_placed_solution_to_a_smooth_core.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameHighGaugeTakesEveryPlacedSolutionToASmoothCore
