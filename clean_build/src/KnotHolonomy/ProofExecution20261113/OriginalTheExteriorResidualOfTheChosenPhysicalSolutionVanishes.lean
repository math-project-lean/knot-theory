import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheFirstPhysicalIncrementAndTwoCommutatorsRemainInTheExteriorEquation
import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedPhysicalOrbitAnnihilatesTheWholeProjectedIncrement
import KnotHolonomy.ProofExecution20261113.OriginalTheOneHigherTargetReadsTheActualWeightedQuadraticTerm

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
open OriginalOnlyTheFirstPhysicalIncrementAndTwoCommutatorsRemainInTheExteriorEquation
open OriginalTheSelectedPhysicalOrbitAnnihilatesTheWholeProjectedIncrement

open private antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheExteriorResidualOfTheChosenPhysicalSolutionVanishes

universe u

theorem the_exterior_residual_of_the_chosen_physical_solution_vanishes :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  S.GeometryConditions →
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
      let φ := S.weight;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := d) e z ∉ Set.range (Completion.surfaceMap d)),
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
    ∀ (_hm : 4 ≤ m), (∀ q : P, 0 < φ q) →
      let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
              (fun _ => 1) (enc p k v) field
      let Phys0 := fun x : S.Configuration =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x;
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m))
      (Pm : X 1 m →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m φ 0 (X 1 m) Y Pm →
      Dense {z : X 1 m | ∃ y : Y, (z.val, y.val) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m φ 0} →
    ∀ (β z y : Ah) (a b : Tensor 1) (a₀ s : S.Solution) (u : S.Configuration),
      PhysOne 1 m β a → PhysOne 1 m z b → Phys0 a₀.val a →
      Phys0 u (fun q => a q + φ q • b q) → S.Equivalent s.val u →
    ∀ C : Ah → Ah → ASDLinearization.TargetSpace S.measure (m+1),
        ∀ c d : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (E.Fiber q)
              (a q ![v]) (b q ![w])) →
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            d q ![v,w] - d q ![w,v] = (2 * φ q) •
              originalAdjointCommutator (E.Fiber q) (b q ![v]) (b q ![w])) →
    let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (T q);
    let sd := fun (T : Tensor 2) (q : P) =>
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
        (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
    (∀ᵐ q ∂S.measure,
      (WithLp.ofLp (C β z)).2 0 q = val 2 (sd c) q ∧
      (WithLp.ofLp (C y z)).2 0 q = val 2 (sd d) q) →
      (show Lp (NativeCoordinate 2) 2 S.measure from
        (WithLp.ofLp (Pm z).val).2 (0 : Fin ((m-1)+1))) +
      (show Lp (NativeCoordinate 2) 2 S.measure from
        (WithLp.ofLp (C β z)).2 (0 : Fin (((m+1)-1)+1))) +
      (1 / 2 : ℝ) • (show Lp (NativeCoordinate 2) 2 S.measure from
        (WithLp.ofLp (C y z)).2 (0 : Fin (((m+1)-1)+1))) = 0 := by
  intro _K _d _ν _omega S G P _E J _g _A _D _μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro hGeom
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
  intro _Aref _Dref _Tensor _Jet _Native X _hX _enc m _Ah _φ
    isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead hm hpos
    _PhysOne _Phys0 Y Pm hPm hdense β z y a b a₀ s u hβ hb ha₀ hu hEq C c d hc hd _val _sd hRows
  obtain ⟨Maux, _, hMaux⟩ :=
    same_regular_weight_acts_on_every_original_completed_source
      S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead m
      (X 1 m) (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m)
  -- The auxiliary weight reads the first jet only. The second bracket keeps y.
  refine (only_the_first_physical_increment_and_two_commutators_remain_in_the_exterior_equation
    S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead
    hm hRegular.1.1 hpos Y Pm hPm hdense Maux hMaux β z y C c d hRows).mpr ?_
  exact the_selected_physical_orbit_annihilates_the_whole_projected_increment
    S hGeom hm hpos a β hβ Maux hMaux a₀ s u z b ha₀ hb hu hEq c d hc hd

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  S.GeometryConditions →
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
      let φ := S.weight;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := d) e z ∉ Set.range (Completion.surfaceMap d)),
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
    ∀ (_hm : 4 ≤ m), (∀ q : P, 0 < φ q) →
      let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
              (fun _ => 1) (enc p k v) field
      let Phys0 := fun x : S.Configuration =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x;
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m))
      (Pm : X 1 m →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m φ 0 (X 1 m) Y Pm →
      Dense {z : X 1 m | ∃ y : Y, (z.val, y.val) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m φ 0} →
    ∀ (β z y : Ah) (a b : Tensor 1) (a₀ s : S.Solution) (u : S.Configuration),
      PhysOne 1 m β a → PhysOne 1 m z b → Phys0 a₀.val a →
      Phys0 u (fun q => a q + φ q • b q) → S.Equivalent s.val u →
    ∀ C : Ah → Ah → ASDLinearization.TargetSpace S.measure (m+1),
        ∀ c d : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (E.Fiber q)
              (a q ![v]) (b q ![w])) →
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            d q ![v,w] - d q ![w,v] = (2 * φ q) •
              originalAdjointCommutator (E.Fiber q) (b q ![v]) (b q ![w])) →
    let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (T q);
    let sd := fun (T : Tensor 2) (q : P) =>
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
        (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
    (∀ᵐ q ∂S.measure,
      (WithLp.ofLp (C β z)).2 0 q = val 2 (sd c) q ∧
      (WithLp.ofLp (C y z)).2 0 q = val 2 (sd d) q) →
      (show Lp (NativeCoordinate 2) 2 S.measure from
        (WithLp.ofLp (Pm z).val).2 (0 : Fin ((m-1)+1))) +
      (show Lp (NativeCoordinate 2) 2 S.measure from
        (WithLp.ofLp (C β z)).2 (0 : Fin (((m+1)-1)+1))) +
      (1 / 2 : ℝ) • (show Lp (NativeCoordinate 2) 2 S.measure from
        (WithLp.ofLp (C y z)).2 (0 : Fin (((m+1)-1)+1))) = 0 := the_exterior_residual_of_the_chosen_physical_solution_vanishes.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheExteriorResidualOfTheChosenPhysicalSolutionVanishes
