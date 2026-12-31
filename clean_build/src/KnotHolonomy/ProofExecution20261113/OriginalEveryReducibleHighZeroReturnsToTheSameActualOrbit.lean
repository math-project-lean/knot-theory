import KnotHolonomy.ProofExecution20261113.OriginalASDClosedCarriersSupplyTheirSameFredholmSourceCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalHighDifferenceHasAGenuineSolutionSequenceInItsOriginalOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualReducibleSolutionsHaveTheSameEnergyOnEveryRegion
import KnotHolonomy.ProofExecution20261113.OriginalTheSignedProjectionSuppliesTheActualPhysicalGauge
import KnotHolonomy.ProofExecution20261113.OriginalLiteralSmoothArrowSuppliesTheOriginalGaugeAndReducibility
import KnotHolonomy.ProofExecution20261113.OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously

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
open OriginalASDSelectedSourceUsesItsActualFrames

open KnotHolonomy.Dots.Development
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
open OriginalEveryPhysicalHighDifferenceHasAGenuineSolutionSequenceInItsOriginalOrbit
open OriginalASDClosedCarriersSupplyTheirSameFredholmSourceCoordinates
open OriginalASDHasItsActualSignedPhysicalEndCoordinates
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private orbifold_add from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private weightedSectorJet from
  KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
open private pointTensorOfReadout readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open KnotHolonomy.ProofExecution20261113.OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously
open private the_same_arrow_transports_native_reducibility from
  KnotHolonomy.ProofExecution20261113.OriginalLiteralSmoothArrowSuppliesTheOriginalGaugeAndReducibility

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryReducibleHighZeroReturnsToTheSameActualOrbit

universe u

theorem every_reducible_high_zero_returns_to_the_same_actual_orbit :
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
  let zeroY := fun (y : X 0 0) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  CovariantSobolev.SmoothTensor ad β →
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
  (∀ (q : P) (v : Tan q), Dref.val (fun p => j p 0) q v = 0) →
  ∀ L : X 0 2 →L[ℝ] X 0 0,
    (∀ (a : Core) (x : X 0 2), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  P →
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
  (∀ k : ℕ, m ≤ k → ∃ v : X 1 k,
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k
      (fun _ => 1) (enc 1 k v) β) →
  let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
          (fun _ => 1) (enc p k v) field;
  let Phys0 := fun x : S.Configuration =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1) (fun _ => 1) x;
  ∀ a₀ : S.Solution, Phys0 a₀.val β →
  letI := E.bundle.normedFiber;
  letI := E.bundle.hermitianFiber;
  letI := E.bundle.realNormedFiber;
  letI := E.bundle.scalarTower;
  letI := E.bundle.totalTopology;
  letI := E.bundle.fiberBundle;
  letI := E.bundle.complexVectorBundle;
  letI := E.bundle.realVectorBundle;
  letI := E.bundle.smoothVectorBundle;
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    ∀ (U : ASDConfiguration.SmoothSU2Connection E),
    E.outer.baseSet = Set.univ →
    (∀ q (v w : SU2Model),
      inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = inner ℂ v w) →
    (∀ q (v w : SU2Model), E.bundle.determinant q
      ![E.outer.symmL ℂ q v,E.outer.symmL ℂ q w] = v 0*w 1 - v 1*w 0) →
    let p₀ := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    (∃ (L : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
        (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
      ∀ q w, e.val q (((e.val q).symm w).1, 0) = p₀ q w) →
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      p₀ q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (U.val.val s q v)) →
    U.val.val = A →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 β →
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ S.reference Dref m (fun _ => 1) →
    ActualFlatNormalConvention S →
    (∀ e : Bool, ∃ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ActualUncutEndRead S e c) →
    ∀ incl : Ah → S.Configuration,
      (∀ (x : Ah) (b : Tensor 1), PhysOne 1 m x b →
        Phys0 (incl x) (fun q => β q + φ q • b q)) →
      ∀ (x : Ah) (s : S.Solution), s.val = incl x →
      S.Reducible s.val → S.Equivalent a₀.val s.val := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he hω hu hflat₀ hcollar
  obtain ⟨C,M,hC,hM,hRep⟩ :=
    every_physical_high_difference_has_a_genuine_solution_sequence_in_its_original_orbit
      S₀ ell z₀ hν he hω hu hflat₀ hcollar
  refine ⟨C,M,hC,hM,?_⟩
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
    Tensor Jet Native X hX enc m Ah zeroY β hβ A DA aH hAWeighted
    j hj hOrb hj0 hCom Δ hparj L hL q₀ SX TY hSX hTY Pref hPref IY targetFrame hRead
    hall PhysOne Phys0 a₀ ha₀

  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  intro hflat U houter hinner hdet p₀ hsplit hnormal hparallel hU hOβ hPDE hconv hends
  have hDom := (the_same_original_gauge_graph_separates_every_restricted_quotient
    S hS hMeas).1
  have heq := (the_original_weak_gauge_composes_and_inverts_any_pair_of_arrows_simultaneously
    S hS (fun q => (hMeas.1 q).2.2.2) hDom).1
  have hEnd : S.EndWeightConditions (fun _ => True) :=
    ⟨hWeight.1,
      KnotHolonomy.ContractRevision20261020.ASDDomains.positiveOrbifoldScalar_to_original
        S.bundle S.atlas hWeight.2⟩
  have hνNat : 0 < ν := by exact_mod_cast hν
  let Phys := fun x : Ah =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x)
  let ready := fun a : Tensor 1 =>
    let W : Tensor 1 := fun q => (S.weight q)⁻¹ • a q
    let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
      ad g Dref.val b (fun _ => 1) W j q
    CovariantSobolev.SmoothTensor ad W ∧
      ∃ k : ℕ, 4 ≤ k ∧ ∃ z : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 k,
        ⇑(z.val 0) =ᵐ[μ] row 0
  have hm : 4 ≤ m := hS.order_admissible
  have hp : ∀ q : P, φ q ≠ 0 := fun q => (hWeight.1.2.1 q).1.ne'
  have hi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (φ q)⁻¹) := hWeight.1.1.inv₀ hp
  let xβ : Ah := ⟨aH.val, (Set.ext_iff.mp (hX 1 m) aH.val).2 aH.property⟩
  have hr (x : Ah) (a : Tensor 1) (ha : CovariantSobolev.SmoothTensor ad a)
      (hw : Phys x a) : ready a := by
    refine ⟨actual_original_native_smooth_tensor_scalar_mul S 1 (fun q => (φ q)⁻¹)
      a hi ha,m,hm,enc 1 m x,?_⟩
    filter_upwards [hw] with q hq
    rw [unweighted_tensor_readout b g a q] at hq
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q b (a q) =
      φ q • x.val 0 q at hq
    change x.val 0 q = CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1)
      (fun p => (φ p)⁻¹ • a p) 0 q
    erw [actual_original_native_zero_jet_readout S 1 (fun p => (φ p)⁻¹ • a p) q]
    rw [map_smul,hq,inv_smul_smul₀ (hp q)]
  have hBase := hr xβ β hβ hAWeighted
  intro incl hPlace x s hsx hred
  obtain ⟨_,endRegion,rTime,_,_,_,hOpen,_,hRegion,hTime,_⟩ :=
    the_original_asd_has_its_actual_signed_physical_end_coordinates S
  obtain ⟨_,TY',_,hTY',_⟩ :=
    the_same_asd_closed_carriers_supply_their_fredholm_source_coordinates S hS
  obtain ⟨c₀,hc₀⟩ := weightedSectorJet S hS (fun a => (hMeas.1 a).2.2.2)
    (fun a => (hMeas.1 a).1) hEnd j hj hOrb hj0 (fun q _ => hparj q)
  obtain ⟨_,_,_,_,_,hOrbit⟩ := hRep S hs hgap hsmall hS hMeas hWeight
    β DA aH hAWeighted j hj hOrb hj0 hCom c₀ hc₀ L hL hMeas.1 q₀ hm
    endRegion rTime hOpen hRegion hTime SX TY hSX hTY Pref hPref
    IY targetFrame hRead (fun k => TY' (k + 1)) (fun k => hTY' (k + 1)) hall
    (TY' m) (hTY' m) a₀ ha₀
  let x₀ := ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 m (enc 1 m x)
  let xTensor : Tensor 1 := fun q => pointTensorOfReadout E J g q 1 (x₀ q)
  have hxTensor : PhysOne 1 m x xTensor := by
    apply Eventually.of_forall
    intro q
    exact (unweighted_tensor_readout b g xTensor q).trans
      ((readout_pointTensor E J g q 1 (x₀ q)).trans (one_smul ℝ _).symm)
  obtain ⟨_,_,z,a,F,core,_,_,hrow⟩ :=
    hOrbit s x xTensor hxTensor (by rw [hsx]; exact hPlace x xTensor hxTensor)
  let Y : Tensor 1 := fun q => φ q • F 0 q
  let aa : Tensor 1 := fun q => β q + Y q
  obtain ⟨_,hsy,_,_,hSm,hW,hPhys,hcore,_⟩ := hrow 0
  have hsm : CovariantSobolev.SmoothTensor ad aa := by
    apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J aa).mpr
    intro V hV W hW'
    exact ((AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J β).mp
      hβ V hV W hW').add_section
      ((AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J Y).mp
        hSm V hV W hW')
  have hOF : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 (F 0) := by
    rw [← hcore]
    exact (core 0).property
  have hOY : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 Y :=
    actual_original_orbifold_smooth_tensor_scalar_mul S 1 φ hEnd.2 (F 0) hOF
  have hOrbA := orbifold_add E S.atlas 1 β Y hOβ hOY
  have hready : ready aa := by
    apply hr (xβ + z 0) aa hsm
    have hSum : ⇑((xβ + z 0).val 0) =ᵐ[μ] fun q => xβ.val 0 q + (z 0).val 0 q :=
      Lp.coeFn_add (xβ.val 0) ((z 0).val 0)
    filter_upwards [hAWeighted,hW,hSum] with q hq hq' hsum
    rw [unweighted_tensor_readout b g β q] at hq
    rw [unweighted_tensor_readout b g Y q] at hq'
    rw [unweighted_tensor_readout b g aa q]
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q b (β q + Y q) =
      φ q • (xβ + z 0).val 0 q
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q b (β q) =
      φ q • xβ.val 0 q at hq
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q b (Y q) =
      φ q • (z 0).val 0 q at hq'
    rw [map_add,hq,hq',hsum,smul_add]
  have hredY : S.Reducible (a 0).val :=
    (the_same_arrow_transports_native_reducibility S hS
      (fun q => (hMeas.1 q).2.2.2) hDom s.val (a 0).val hsy).mp hred
  obtain ⟨Bred, FX, F₀, hBred, hFX, hF₀, _, _, _, _, haxes⟩ :=
    OriginalTheTwoActualReducibleSolutionsHaveTheSameEnergyOnEveryRegion.the_two_actual_reducible_solutions_have_the_same_energy_on_every_region
      S hS hMeas hflat hEnd a₀ U houter hsplit hnormal hparallel β ha₀ hU hPDE
      aa (a 0) ⟨hPhys,hsm⟩ hredY hω hu hready hBase hνNat hconv hends
  obtain ⟨N, J₀, _, hJ, _, _, hNA, hJU, hunit, hsq, _, ε, hε, c₁, hc, hs₁, hp₁, hread⟩ :=
    haxes
  obtain ⟨_, _, ⟨_, _, _, _, _, hae⟩, _⟩ := hread
  obtain ⟨v, hv⟩ :=
    OriginalTheSignedProjectionSuppliesTheActualPhysicalGauge.the_two_actual_connections_have_a_smooth_gauge
      S hνNat hS houter hinner hdet aa β hOrbA hOβ Bred U FX F₀ hBred hU hFX hF₀
      N J₀ hJ hNA hJU hunit hsq ε hε c₁ hc hs₁ hp₁
      (hae.mono fun _ hq => hq.1)
  have hbaseY : S.Equivalent a₀.val (a 0).val :=
    (OriginalLiteralSmoothArrowSuppliesTheOriginalGaugeAndReducibility.the_literal_smooth_arrow_already_enters_the_original_gauge_and_orbit
      S hνNat hS hMeas a₀.val (a 0).val β aa ha₀ hβ hOβ hPhys hsm hOrbA
      U Bred v hU hBred hv).2
  exact heq.trans hbaseY (heq.symm hsy)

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
  let zeroY := fun (y : X 0 0) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  CovariantSobolev.SmoothTensor ad β →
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
  (∀ (q : P) (v : Tan q), Dref.val (fun p => j p 0) q v = 0) →
  ∀ L : X 0 2 →L[ℝ] X 0 0,
    (∀ (a : Core) (x : X 0 2), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  P →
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
  (∀ k : ℕ, m ≤ k → ∃ v : X 1 k,
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k
      (fun _ => 1) (enc 1 k v) β) →
  let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
          (fun _ => 1) (enc p k v) field;
  let Phys0 := fun x : S.Configuration =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1) (fun _ => 1) x;
  ∀ a₀ : S.Solution, Phys0 a₀.val β →
  letI := E.bundle.normedFiber;
  letI := E.bundle.hermitianFiber;
  letI := E.bundle.realNormedFiber;
  letI := E.bundle.scalarTower;
  letI := E.bundle.totalTopology;
  letI := E.bundle.fiberBundle;
  letI := E.bundle.complexVectorBundle;
  letI := E.bundle.realVectorBundle;
  letI := E.bundle.smoothVectorBundle;
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    ∀ (U : ASDConfiguration.SmoothSU2Connection E),
    E.outer.baseSet = Set.univ →
    (∀ q (v w : SU2Model),
      inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = inner ℂ v w) →
    (∀ q (v w : SU2Model), E.bundle.determinant q
      ![E.outer.symmL ℂ q v,E.outer.symmL ℂ q w] = v 0*w 1 - v 1*w 0) →
    let p₀ := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    (∃ (L : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
        (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
      ∀ q w, e.val q (((e.val q).symm w).1, 0) = p₀ q w) →
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      p₀ q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (U.val.val s q v)) →
    U.val.val = A →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 β →
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ S.reference Dref m (fun _ => 1) →
    ActualFlatNormalConvention S →
    (∀ e : Bool, ∃ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ActualUncutEndRead S e c) →
    ∀ incl : Ah → S.Configuration,
      (∀ (x : Ah) (b : Tensor 1), PhysOne 1 m x b →
        Phys0 (incl x) (fun q => β q + φ q • b q)) →
      ∀ (x : Ah) (s : S.Solution), s.val = incl x →
      S.Reducible s.val → S.Equivalent a₀.val s.val := every_reducible_high_zero_returns_to_the_same_actual_orbit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryReducibleHighZeroReturnsToTheSameActualOrbit
