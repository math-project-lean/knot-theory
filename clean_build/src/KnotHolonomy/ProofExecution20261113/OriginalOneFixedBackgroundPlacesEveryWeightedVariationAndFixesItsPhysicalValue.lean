import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalPlacementOfEveryNormalizedVariationUsesTheSameOriginalConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalTheOneHigherTargetReadsTheActualWeightedQuadraticTerm
import KnotHolonomy.ProofExecution20261113.OriginalAllHigherNativeJetsHaveTheSameActualPhysicalRepresentative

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

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalAllHigherNativeJetsHaveTheSameActualPhysicalRepresentative
open OriginalTheOneHigherTargetReadsTheActualWeightedQuadraticTerm
open OriginalThePhysicalPlacementOfEveryNormalizedVariationUsesTheSameOriginalConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedBackgroundPlacesEveryWeightedVariationAndFixesItsPhysicalValue

universe u

theorem one_fixed_background_places_every_weighted_variation_and_fixes_its_physical_value :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
    (_q₀ : ASDGeometry.Complement S.completion),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let A := S.reference
    let D := S.nativeAdjoint
    let μ := S.measure
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
           (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
  ActualSourceFrameReads S →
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
  let Aref := A.val.val
  let Dref := D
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
      let φ := S.weight
      ∀ (_hm : 4 ≤ m), (∀ q : P, 0 < φ q) →
      let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
              (fun _ => 1) (enc p k v) field
      let Phys0 := fun x : S.Configuration =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure (m+1)),
      (Y : Set (ASDLinearization.TargetSpace S.measure (m+1))) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint (m+1) →
    ∀ a : Tensor 1, (∀ k, m ≤ k → ∃ β : X 1 k, PhysOne 1 k β a) →
    ∀ a₀ : S.Solution, Phys0 a₀.val a →
    ∃ loc : Ah → S.Configuration,
      (∀ x b, PhysOne 1 m x b → Phys0 (loc x) (fun q => a q + φ q • b q)) ∧
      Function.Injective loc ∧ loc 0 = a₀.val ∧
      ∀ loc' : Ah → S.Configuration,
        (∀ x b, PhysOne 1 m x b → Phys0 (loc' x) (fun q => a q + φ q • b q)) →
        loc' = loc := by
  intro _K _disk _ν _omega S hGeom q₀ G P E _J g _A _D μ
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
    hFrames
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
  intro _Aref _Dref Tensor _Jet _Native _X _hX enc m Ah φ hm hφ PhysOne Phys0
    Y hY a ha a₀ ha₀
  obtain ⟨_, M, hM, _⟩ :=
    the_one_higher_target_reads_the_actual_weighted_quadratic_term
      S hGeom q₀ isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget m hm Y hY
  obtain ⟨β, hβ⟩ := ha m le_rfl
  obtain ⟨loc, _, hPlace, hInj, _, hUnique⟩ :=
    the_physical_placement_of_every_normalized_variation_uses_the_same_original_configuration
      S hGeom hm hφ a β hβ M hM
  refine ⟨loc, hPlace, hInj, ?_, ?_⟩
  · have hZero : PhysOne 1 m (0 : Ah) (0 : Tensor 1) := by
      change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        g ASDDomains.coefficientBasis (fun _ => 1) (0 : Tensor 1) q) =ᵐ[μ]
          (fun q => (1 : ℝ) • (0 : Lp (NativeCoordinate 1) 2 μ) q)
      filter_upwards [Lp.coeFn_zero (NativeCoordinate 1) 2 μ] with q hq
      change (0 : Lp (NativeCoordinate 1) 2 μ) q = 0 at hq
      rw [hq, one_smul]
      have hz := map_zero (CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) (p := 1) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis)
      simp only [CFCMetricReadout.originalTensorReadout_full_value,
        CovariantWeakSobolev.weightedTensor, one_mul] at hz ⊢
      exact hz
    symm
    apply hUnique 0 0 hZero a₀.val
    have he : (fun q => a q + φ q • (0 : Tensor 1) q) = a := by
      funext q
      let V := ContinuousMultilinearMap ℝ
        (fun _ : Fin 1 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q)
      let u : V := a q
      let c : ℝ := φ q
      have hAux {W : Type u} [AddCommGroup W] [Module ℝ W] (t : ℝ) :
          t • (0 : W) = 0 := by simp
      have hz : c • (0 : V) = (0 : V) := hAux (W := V) c
      have hu : u + (0 : V) = u := add_zero u
      exact (congrArg (fun v : V => u + v) hz).trans hu
    rw [he]
    exact ha₀
  · intro loc' hloc'
    funext x
    obtain ⟨b, _, _, _, hPhys⟩ :=
      all_higher_native_jets_have_the_same_actual_physical_representative
        S hGeom (fun q => (hFrames q).1) (fun q => (hFrames q).2.2.2) q₀ m hm x
    have hb : PhysOne 1 m x b := hPhys m (enc 1 m x) rfl
    exact hUnique x b hb (loc' x) (hloc' x b hb)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
    (_q₀ : ASDGeometry.Complement S.completion),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let A := S.reference
    let D := S.nativeAdjoint
    let μ := S.measure
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
           (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
  ActualSourceFrameReads S →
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
  let Aref := A.val.val
  let Dref := D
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
      let φ := S.weight
      ∀ (_hm : 4 ≤ m), (∀ q : P, 0 < φ q) →
      let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
              (fun _ => 1) (enc p k v) field
      let Phys0 := fun x : S.Configuration =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure (m+1)),
      (Y : Set (ASDLinearization.TargetSpace S.measure (m+1))) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint (m+1) →
    ∀ a : Tensor 1, (∀ k, m ≤ k → ∃ β : X 1 k, PhysOne 1 k β a) →
    ∀ a₀ : S.Solution, Phys0 a₀.val a →
    ∃ loc : Ah → S.Configuration,
      (∀ x b, PhysOne 1 m x b → Phys0 (loc x) (fun q => a q + φ q • b q)) ∧
      Function.Injective loc ∧ loc 0 = a₀.val ∧
      ∀ loc' : Ah → S.Configuration,
        (∀ x b, PhysOne 1 m x b → Phys0 (loc' x) (fun q => a q + φ q • b q)) →
        loc' = loc := one_fixed_background_places_every_weighted_variation_and_fixes_its_physical_value.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedBackgroundPlacesEveryWeightedVariationAndFixesItsPhysicalValue
