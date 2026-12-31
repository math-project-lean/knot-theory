import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Realizations

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationTransport
universe u v

/-- The B1053 construction keeps the contract's prescribed carrier maps and
extracts the very same graph core. Actual core rows and the span estimate are
explicit inputs here; this helper does not assert that they have been supplied. -/
theorem same_actual_rows_and_bound_supply_realization_on_the_given_carriers :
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
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let D := S.nativeAdjoint;
  let φ := S.weight;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  ∀ (k : ℕ) (_hk : 1 ≤ k) (a : ASDAdjoint.CovariantTensor E 1)
    (SX : Submodule ℝ (XT k)) (TY : Submodule ℝ (YT k)),
    (SX : Set (XT k)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D k →
    (TY : Set (YT k)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D k →
    let Gin := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D k φ a;
    let V := ASDLinearization.InputCore E J S.atlas g μ S.reference D k;
    let j := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 k;
    (∀ b : V, ∃ y : YT k, (j b,y) ∈ Gin) →
    ∀ (C : ℝ), 0 ≤ C →
    (∀ w ∈ Submodule.span ℝ Gin, ‖w.2‖ ≤ C * ‖w.1‖) →
      ∀ (X Y : Type v)
        [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY),
      ∃ P : X →L[ℝ] Y,
        ASDLinearization.Realizes E J S.atlas g μ S.reference D k φ a SX TY
          (IY.toContinuousLinearMap.comp (P.comp IX.symm.toContinuousLinearMap)) ∧
        Dense {x : X | ∃ y : Y, ((IX x : XT k), (IY y : YT k)) ∈ Gin} := by
  intro K disk ν omega S G P E J g μ D φ XT YT k hk a SX TY hSX hTY Gin V j hRows C hC hBound
  intro X Y _ _ _ _ IX IY
  obtain ⟨_, L, hL, _⟩ :=
    OriginalASDCoreEstimatesConstructTheActualClosedLinearization.the_same_actual_native_core_rows_and_finite_estimate_construct_the_unique_closed_operator
      S k hk a SX TY hSX hTY hRows C hC hBound
  let A : X →L[ℝ] Y := IY.symm.toContinuousLinearMap.comp
    (L.comp IX.toContinuousLinearMap)
  have hTransport : IY.toContinuousLinearMap.comp
      (A.comp IX.symm.toContinuousLinearMap) = L := by
    apply ContinuousLinearMap.ext
    intro z
    change IY (IY.symm (L (IX (IX.symm z)))) = L z
    rw [IX.apply_symm_apply, IY.apply_symm_apply]
  refine ⟨A, ?_, ?_⟩
  · rw [hTransport]
    exact hL.2
  · exact OriginalASDRegularSourcePRO002Realizations.same_closed_graph_has_dense_exact_transported_core
      SX TY IX IY L Gin hL.2.2.2.2.2

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationTransport
