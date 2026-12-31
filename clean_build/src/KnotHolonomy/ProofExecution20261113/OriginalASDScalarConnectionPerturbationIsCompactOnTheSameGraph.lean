import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarLaplacianIsItsActualBoundedLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDLowerOrderTermsAreCompactOnTheSameLocalizedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactRegionsReadTheSameLowerScalarJetsCompactly

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 320000
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarConnectionPerturbationIsCompactOnTheSameGraph

universe u v

open KnotHolonomy.ProofExecution20261113.OriginalASDScalarLaplacianPerturbationInActualCFCJets
open KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
open KnotHolonomy.ProofExecution20261113.OriginalASDLowerOrderTermsAreCompactOnTheSameLocalizedJets
open KnotHolonomy.ProofExecution20261113.OriginalASDCompactRegionsReadTheSameLowerScalarJetsCompactly

local instance fourLpNormedFact : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev Jet (r p k : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p k

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1142:{stage}:NOT_PASS {← IO.monoMsNow}"
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem ae_bound_of_memLp_top
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E]
    {μ : Measure P} {f : P → E} (hf : MemLp f ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ q ∂μ, ‖f q‖ ≤ C := by
  have h := hf.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at h
  let C := (eLpNormEssSup f μ).toReal
  refine ⟨C, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with q hq
  exact ENNReal.toReal_mono h.ne hq

/-- A finite L⁴ operator field can be composed on the right by a bounded field. -/
private theorem memLp_comp_bounded_right
    {P E F H : Type*} [MeasurableSpace P] {μ : Measure P}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : P → F →L[ℝ] H) (g : P → E →L[ℝ] F)
    (hf : MemLp f 4 μ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (hC : ∀ᵐ q ∂μ, ‖g q‖ ≤ C) :
    MemLp (fun q => (f q).comp (g q)) 4 μ := by
  have hm : AEStronglyMeasurable (fun q => (f q).comp (g q)) μ :=
    (ContinuousLinearMap.compL ℝ E F H).aestronglyMeasurable_comp₂ hf.aestronglyMeasurable hg
  apply hf.of_le_mul (c := C) hm
  filter_upwards [hC] with q hq
  calc
    ‖(f q).comp (g q)‖ ≤ ‖f q‖ * ‖g q‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖f q‖ * C := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    _ = C * ‖f q‖ := mul_comm _ _

/-- Apply the fixed-coefficient result to the actual measured operator field. -/
private theorem compact_readout_product
    {P X F H : Type*} [MeasurableSpace P] (μ : Measure P)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (s : ℕ → Set P) (hs : ∀ n, MeasurableSet (s n)) (hmono : Monotone s)
    (hcover : ∀ q : P, ∃ n, q ∈ s n)
    (J₂ : X →L[ℝ] Lp F 2 μ) (J₄ : X →L[ℝ] Lp F 4 μ)
    (hSame : ∀ x, (fun q => J₂ x q) =ᵐ[μ] fun q => J₄ x q)
    (hloc : ∀ n, ∃ Jn : X →L[ℝ] Lp F 2 μ, IsCompactOperator Jn ∧
      ∀ x, (fun q => Jn x q) =ᵐ[μ] (s n).indicator (fun q => J₂ x q))
    (a : P → F →L[ℝ] H) (ha : MemLp a 4 μ) :
    ∃ L : X →L[ℝ] Lp H 2 μ, IsCompactOperator L ∧
      ∀ x, (fun q => L x q) =ᵐ[μ] fun q => a q (J₂ x q) := by
  let Q := ContinuousLinearMap.id ℝ (F →L[ℝ] H)
  let aLp := ha.toLp a
  let L := ((originalL4L4BilinearToL2 μ Q) aLp).comp J₄
  obtain ⟨hL, hValue, _⟩ :=
    the_original_fixed_L4_coefficient_compacts_the_same_localized_L2_and_L4_jet
      P μ X (F →L[ℝ] H) F H s hs hmono hcover J₂ J₄ hSame hloc Q aLp
  refine ⟨L,hL,fun x => ?_⟩
  filter_upwards [hValue x, ha.coeFn_toLp] with q hq hA
  exact hq.trans (congrArg (fun l : F →L[ℝ] H => l (J₂ x q)) hA)

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
theorem the_same_original_weighted_connection_perturbation_is_compact :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → S.BoundaryIsFlat →
  S.EndWeightConditions (fun e : Bool => e = false) →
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
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    (∀ s : Completion.Surface disk, ∃ f : Model 4 → ℝ,
      ContDiffOn ℝ ∞ f
        (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < f z))
    →
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k;
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor S.bundle k;
  let Phys := fun (k j : ℕ) (φ : P → ℝ) (x : W k j) (c : Tensor k) =>
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint k j φ x c;
  ∀ (region : Bool → Set P),
    (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    ∀ (A : S.Solution) (aRef : Tensor 1) (aH : W 1 S.order),
      Phys 1 (S.order-1) (fun _ => 1) A.val aRef →
      Phys 1 S.order S.weight aH aRef →
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let Ac := ASDAdjoint.addToConnection S.bundle Aref aRef;
    ∀ (Aactual : ASDConfiguration.SmoothSU2Connection S.bundle), Aactual.val.val = Ac →
    ∀ (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint Ac) (model : ASDAdjoint.ModelIdentification),
    ∀ (X Y : Type v)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (encX : X ≃ₜ W 0 2) (encY : Y ≃ₜ W 0 0)
      (readX : X → Tensor 0) (readY : Y → Tensor 0),
      (∀ x, Phys 0 2 S.weight (encX x) (readX x)) →
      (∀ y, Phys 0 0 S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
      let Δref := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Aref Dref;
      let ΔA := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Ac DA;
      let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure Aref Dref 0 2;
      let liftCore := fun (a : Core) => encX.symm
        (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure Aref Dref 0 2 a);
      let physicalCore := fun (a : Core) (q : P) => S.weight q • a.val.val q;
      ∀ (L₀ N₀ : X →L[ℝ] Y),
        (∀ a : Core, ∀ᵐ q ∂S.measure,
          readY (N₀ (liftCore a)) q 0 = Δref (physicalCore a) q 0 ∧
          readY (L₀ (liftCore a)) q 0 = ΔA (physicalCore a) q 0) →
        IsCompactOperator ((L₀ - N₀ : X →L[ℝ] Y) : X → Y) := by
  classical
  intro K disk ν omega S hS _hFlat hW P
  let G := S.completion
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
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
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  intro Adj AdjV _Tan _AdjMap _TanMap _preferredAdj _fixedAdj _preferredTan _fixedTan hFrames hLift
    W Tensor Phys region hOpen hRegion A aRef aH hAReal hAWeighted Aref Dref Ac
    _Aactual _hAc DA model X Y _ _ _ _ _ _ encX encY readX readY hPhysX hPhysY hLinearX hLinearY
    Δref ΔA Core liftCore physicalCore L₀ N₀ hActual
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let φ := S.weight
  let r := ASDDomains.coefficientDimension
  let b := ASDDomains.coefficientBasis
  let Jt (p k : ℕ) (T : Tensor p) : P → Jet r p k :=
    CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) T k
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hPos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hNe (q : P) : φ q ≠ 0 := (hPos q).ne'
  let dlog (q : P) (i : Fin 4) := (φ q)⁻¹ * mvfderiv (𝓡 4) φ q (CovariantSobolev.metricFrame g q i)
  obtain ⟨B, hB, _, hdlog, _, _, hdlogBound, _⟩ :=
    same_original_raw_supplies_actual_normalized_weight_coefficients S hS hW
      (fun q => (hFrames q).2.2.2) hLift region hOpen hRegion
  let a0 := Jt 1 0 aRef
  let a1 := Jt 1 1 aRef
  have hSmoothA := original_actual_adjoint_connection_difference_oneform_is_native_smooth
    E J model Aref Dref aRef DA
  have hA0Bound : MemLp a0 ∞ μ := by
    let readA (q : P) : Jet r 1 0 :=
      CFCMetricReadout.originalTensorReadout (V := AdjV) Adj g q b (aRef q)
    have h : MemLp readA ∞ μ :=
      same_original_raw_actual_aRef_has_original_CFC_Linfty S hS hW aRef aH hAWeighted
    have he : a0 = readA := by
      funext q
      apply PiLp.ext
      intro idx
      simp only [a0, Jt, readA, CFCMetricReadout.originalTensorReadout_full_value,
        CovariantSobolev.weightedJet, CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self, PiLp.toLp_apply, one_mul]
      rfl
    exact he.symm ▸ h
  have hAOrder : 2 ≤ S.order - 1 := by have := hS.order_admissible; omega
  have hUnweighted : (fun q : P => (1 : ℝ)⁻¹ • aRef q) = aRef := by
    funext q
    simp
  have hAJet (j : Fin ((S.order - 1) + 1)) :
      (fun q => A.val.val j q) =ᵐ[μ] Jt 1 j.val aRef := by
    have h := (same_smooth_normalized_physical_value_has_all_its_actual_closure_jets S hS
      1 (S.order - 1) (fun _ => 1) contMDiff_const (fun _ => zero_lt_one)
      A.val aRef hSmoothA hAReal j).1
    change (fun q => A.val.val j q) =ᵐ[μ] Jt 1 j.val (fun q => (1 : ℝ)⁻¹ • aRef q) at h
    rw [hUnweighted] at h
    exact h
  have hA0Four : MemLp a0 4 μ :=
    (memLp_congr_ae (hAJet ⟨0, by omega⟩)).mp
      (same_original_raw_actual_Sobolev_higher_jet_memLp_four S hS 1 0 (S.order - 1)
        (by omega) A.val)
  have hA1Four : MemLp a1 4 μ :=
    (memLp_congr_ae (hAJet ⟨1, by omega⟩)).mp
      (same_original_raw_actual_Sobolev_higher_jet_memLp_four S hS 1 1 (S.order - 1)
        hAOrder A.val)
  run_tac liftM (recordBoundary "SAME_PHYSICAL_COEFFICIENTS_READY")

  obtain ⟨Kmix, Kdiv, _, _, hPerturbation⟩ :=
    same_actual_weighted_scalar_perturbation_is_the_literal_three_term_CFC_value S
  obtain ⟨J₂, hJ₂, hCompactRegion⟩ :=
    original_local_compact_sets_give_compact_reads_of_the_same_two_lower_scalar_jets
      S hS φ hNe X encX readX hPhysX hLinearX
  obtain ⟨J₀₄, hJ₀₄⟩ := same_original_raw_carrier_has_actual_higher_jet_L4_clm
    S hS hW 0 0 2 (by omega) X encX readX hPhysX hLinearX
  obtain ⟨J₁₄, hJ₁₄⟩ := same_original_raw_carrier_has_actual_higher_jet_L4_clm
    S hS hW 0 1 2 (by omega) X encX readX hPhysX hLinearX
  have hSame₀ (x : X) :
      (fun q => J₂ 0 x q) =ᵐ[μ] fun q => J₀₄ x q := by
    rw [hJ₂ 0 x]
    exact (hJ₀₄ x).symm
  have hSame₁ (x : X) :
      (fun q => J₂ 1 x q) =ᵐ[μ] fun q => J₁₄ x q := by
    rw [hJ₂ 1 x]
    exact (hJ₁₄ x).symm
  let s := CompactExhaustion.choice P
  have hs (n : ℕ) : MeasurableSet (s n) := (s.isCompact n).measurableSet
  have hloc (j : Fin 2) (n : ℕ) :
      ∃ L : X →L[ℝ] Lp (Jet r 0 j.val) 2 μ, IsCompactOperator L ∧
        ∀ x, (fun q => L x q) =ᵐ[μ] (s n).indicator (fun q => J₂ j x q) := by
    obtain ⟨L, hL, hValue⟩ := hCompactRegion (s n) (s.isCompact n) (s n) (hs n) subset_rfl
    exact ⟨L j, hL j, hValue j⟩
  let J0 := Jet r 0 0
  let J1 := Jet r 0 1
  let Ilog := scalarFirstJetProductLowerFamily r
  let C₁ := originalCFCOneFormCommutatorBilinear r b
  let aDiv : P → J0 →L[ℝ] J0 := fun q => Kdiv (a1 q)
  let aMix : P → J1 →L[ℝ] J0 := fun q => Kmix (a0 q)
  let aLog : P → J0 →L[ℝ] J0 := fun q => (aMix q).comp (Ilog (dlog q))
  let aQuad : P → J0 →L[ℝ] J0 := fun q => (aMix q).comp (C₁ (a0 q))
  have hDiv : MemLp aDiv 4 μ := hA1Four.continuousLinearMap_comp Kdiv
  have hMix : MemLp aMix 4 μ := hA0Four.continuousLinearMap_comp Kmix
  have hLog : MemLp aLog 4 μ := by
    apply memLp_comp_bounded_right aMix (fun q => Ilog (dlog q)) hMix
      (Ilog.continuous.comp_aestronglyMeasurable hdlog.aestronglyMeasurable) (‖Ilog‖ * B)
    exact .of_forall fun q => (Ilog.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hdlogBound q) (norm_nonneg Ilog))
  obtain ⟨C, _, hA0BoundAE⟩ := ae_bound_of_memLp_top hA0Bound
  have hQuad : MemLp aQuad 4 μ := by
    apply memLp_comp_bounded_right aMix (fun q => C₁ (a0 q)) hMix
      (C₁.continuous.comp_aestronglyMeasurable hA0Bound.aestronglyMeasurable) (‖C₁‖ * C)
    filter_upwards [hA0BoundAE] with q hq
    exact (C₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg C₁))
  obtain ⟨Div, hDivC, hDivValue⟩ :=
    compact_readout_product μ s hs (OrderHomClass.monotone s) s.exists_mem (J₂ 0) J₀₄ hSame₀ (hloc 0) aDiv hDiv
  obtain ⟨Mix, hMixC, hMixValue⟩ :=
    compact_readout_product μ s hs (OrderHomClass.monotone s) s.exists_mem (J₂ 1) J₁₄ hSame₁ (hloc 1) aMix hMix
  obtain ⟨Log, hLogC, hLogValue⟩ :=
    compact_readout_product μ s hs (OrderHomClass.monotone s) s.exists_mem (J₂ 0) J₀₄ hSame₀ (hloc 0) aLog hLog
  obtain ⟨Quad, hQuadC, hQuadValue⟩ :=
    compact_readout_product μ s hs (OrderHomClass.monotone s) s.exists_mem (J₂ 0) J₀₄ hSame₀ (hloc 0) aQuad hQuad
  let Pert : X →L[ℝ] Lp J0 2 μ := Div + (2 : ℝ) • Mix + (2 : ℝ) • Log + Quad
  have hPert : IsCompactOperator Pert :=
    ((hDivC.add (hMixC.smul (2 : ℝ))).add (hLogC.smul (2 : ℝ))).add hQuadC
  run_tac liftM (recordBoundary "SAME_COMPACT_AMBIENT_DIFFERENCE")
  let qnorm (T : Tensor 0) : P → J0 :=
    CovariantWeakSobolev.weightedTensor Adj g b (fun q => (φ q)⁻¹) T
  let idx : Fin 2 → Fin 3 := fun j => ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩
  have hCoreJet (c : Core) (j : Fin 2) :
      (fun q => J₂ j (liftCore c) q) =ᵐ[μ] Jt 0 j.val c.val.val := by
    have he : encX (liftCore c) = ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 c :=
      encX.apply_symm_apply _
    have hj := hJ₂ j (liftCore c)
    change J₂ j (liftCore c) = (encX (liftCore c)).val (idx j) at hj
    rw [he] at hj
    rw [hj]
    exact (c.val.property.2 (idx j)).coeFn_toLp
  have hCorePert (c : Core) :
      (fun q => Pert (liftCore c) q) =ᵐ[μ] qnorm (ΔA (physicalCore c) - Δref (physicalCore c)) := by
    let x := liftCore c
    let U := c.val.val
    let gradNative := CovariantSobolev.weightedJet Adj g Dref.val b (fun q => (φ q)⁻¹)
      (fun q => φ q • U q) 1
    have hbox := hPerturbation model aRef DA U c.val.property.1 φ hφ hNe
    have hGradient (q : P) :
        Jt 0 1 U q + Ilog (dlog q) (Jt 0 0 U q) = gradNative q := by
      have hg := (hbox q).1
      change gradNative q = _ at hg
      rw [hg]
      apply PiLp.ext
      intro i
      have hz : (Fin.elim0 : Fin 0 → Fin 4) = 0 := Subsingleton.elim _ _
      change Jt 0 1 U q i + dlog q (i.1 (0 : Fin 1)) * Jt 0 0 U q (Fin.elim0,i.2) = _
      rw [hz]
    filter_upwards [hCoreJet c 0, hCoreJet c 1, hDivValue x, hMixValue x, hLogValue x, hQuadValue x,
      Lp.coeFn_smul (2 : ℝ) (Mix x), Lp.coeFn_smul (2 : ℝ) (Log x),
      Lp.coeFn_add (Div x) ((2 : ℝ) • Mix x),
      Lp.coeFn_add (Div x + (2 : ℝ) • Mix x) ((2 : ℝ) • Log x),
      Lp.coeFn_add (Div x + (2 : ℝ) • Mix x + (2 : ℝ) • Log x) (Quad x)]
      with q hj₀ hj₁ hd hm hl hq hsm hsl hs₁ hs₂ hs₃
    change (Div x + (2 : ℝ) • Mix x + (2 : ℝ) • Log x + Quad x) q = _
    simp only [Pi.add_apply, Pi.smul_apply] at hsm hsl hs₁ hs₂ hs₃
    rw [hs₃, hs₂, hs₁, hsm, hsl, hd, hm, hl, hq]
    change J₂ 0 x q = Jt 0 0 U q at hj₀
    change J₂ 1 x q = Jt 0 1 U q at hj₁
    rw [hj₀, hj₁]
    change Kdiv (a1 q) (Jt 0 0 U q) + (2 : ℝ) • Kmix (a0 q) (Jt 0 1 U q) +
        (2 : ℝ) • Kmix (a0 q) (Ilog (dlog q) (Jt 0 0 U q)) +
        Kmix (a0 q) (C₁ (a0 q) (Jt 0 0 U q)) = _
    have hvalue := (hbox q).2
    change qnorm (ΔA (physicalCore c) - Δref (physicalCore c)) q =
      Kdiv (a1 q) (Jt 0 0 U q) + (2 : ℝ) • Kmix (a0 q) (gradNative q) +
        Kmix (a0 q) (C₁ (a0 q) (Jt 0 0 U q)) at hvalue
    rw [hvalue, ← hGradient q, map_add, smul_add, ← add_assoc]
  run_tac liftM (recordBoundary "SAME_LITERAL_SMOOTH_CORE_PERTURBATION")
  obtain ⟨Z, left, _, _, _, hZ, hLeft, _, _⟩ :=
    original_zero_order_carrier_has_coefficient_dual E J S.atlas g μ Aref Dref hS.volume
      0 φ hNe Y encY readY hPhysY hLinearY
  have hZeroValue (w : P → ℝ) (T : Tensor 0) (q : P) :
      CovariantWeakSobolev.weightedTensor Adj g b w T q =
        WithLp.toLp 2 (fun idx : CovariantSobolev.JetIndex (n := 4) (r := r) 0 0 =>
          w q * (CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b (T q 0)) idx.2) := by
    apply PiLp.ext
    intro idx
    have h := show (fun j : Fin 0 => CovariantSobolev.metricFrame g q (idx.1 j)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) q) from Subsingleton.elim _ _
    change w q * CovariantSobolev.metricFiberCoefficient Adj b q
      (T q (fun j : Fin 0 => CovariantSobolev.metricFrame g q (idx.1 j))) idx.2 = _
    rw [h]
    rfl
  have hYJet (y : Y) : (fun q : P => Z y q) =ᵐ[μ] qnorm (readY y) := by
    have hy := hPhysY y
    change CovariantWeakSobolev.weightedTensor Adj g b (fun _ => 1) (readY y)
      =ᵐ[μ] (fun q => φ q • (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 0 (encY y)) q) at hy
    rw [← hZ y] at hy
    filter_upwards [hy] with q hq
    apply PiLp.ext
    intro i
    change CovariantWeakSobolev.weightedTensor Adj g b (fun _ => 1) (readY y) q = φ q • Z y q at hq
    rw [hZeroValue] at hq
    have he := congrArg (fun v : J0 => v i) hq
    let R := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b
    change 1 * (R (readY y q 0)) i.2 = φ q * Z y q i at he
    change Z y q i = CovariantWeakSobolev.weightedTensor Adj g b (fun q => (φ q)⁻¹) (readY y) q i
    rw [hZeroValue]
    change Z y q i = (φ q)⁻¹ * (R (readY y q 0)) i.2
    rw [one_mul] at he
    rw [he, ← mul_assoc, inv_mul_cancel₀ (hNe q), one_mul]
  let L := (L₀ - N₀ : X →L[ℝ] Y)
  have hActualCore (c : Core) :
      (fun q => Z (L (liftCore c)) q) =ᵐ[μ] qnorm (ΔA (physicalCore c) - Δref (physicalCore c)) := by
    let x := liftCore c
    filter_upwards [hYJet (L₀ x), hYJet (N₀ x), hActual c,
      Lp.coeFn_sub (Z (L₀ x)) (Z (N₀ x))] with q hl hn hphys hsub
    change Z (L₀ x - N₀ x) q = _
    change (Z (L₀ x) - Z (N₀ x)) q = Z (L₀ x) q - Z (N₀ x) q at hsub
    rw [map_sub, hsub, hl, hn]
    change CovariantWeakSobolev.weightedTensor Adj g b (fun q => (φ q)⁻¹) (readY (L₀ x)) q -
        CovariantWeakSobolev.weightedTensor Adj g b (fun q => (φ q)⁻¹) (readY (N₀ x)) q =
      CovariantWeakSobolev.weightedTensor Adj g b (fun q => (φ q)⁻¹)
        (ΔA (physicalCore c) - Δref (physicalCore c)) q
    rw [hZeroValue, hZeroValue, hZeroValue]
    apply PiLp.ext
    intro i
    let R := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b
    change (φ q)⁻¹ * (R (readY (L₀ x) q 0)) i.2 - (φ q)⁻¹ * (R (readY (N₀ x) q 0)) i.2 =
      (φ q)⁻¹ * (R (ΔA (physicalCore c) q 0 - Δref (physicalCore c) q 0)) i.2
    rw [hphys.1, hphys.2, R.map_sub]
    simp only [PiLp.sub_apply, mul_sub]
  have hDense : DenseRange liftCore := original_core_dense_in_carrier E J S.atlas g μ Aref Dref 0 2 X encX
  have hAmbient : Z.comp L = Pert := by
    have he : (Z.comp L : X → Lp J0 2 μ) = Pert := by
      apply Continuous.ext_on hDense (Z.comp L).continuous Pert.continuous
      rintro _ ⟨c, rfl⟩
      exact Lp.ext ((hActualCore c).trans (hCorePert c).symm)
    exact DFunLike.coe_injective he
  have hLift : left.comp Pert = L := by
    rw [← hAmbient, ← ContinuousLinearMap.comp_assoc, hLeft, ContinuousLinearMap.id_comp]
  change IsCompactOperator L
  rw [← hLift]
  exact hPert.clm_comp left

run_cmd recordBoundary "EXACT_ORIGINAL_DIFFERENCE_COMPACT"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarConnectionPerturbationIsCompactOnTheSameGraph
