import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1500:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4f63ef9ca825_B1500_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open scoped InnerProductSpace

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_reference_cartan_column_has_the_same_native_high_value_and_low_read :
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
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      let Δref := scalarNativeDeltaCore E S.adjoint g S.reference.val.val Dref;
      let fR := fun q : P => (S.weight q)⁻¹ • Δref cR q;
      let J := S.adjoint;
      let μ := S.measure;
      let Aref := S.reference.val.val;
      let b := ASDDomains.coefficientBasis;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let Jet := fun k : ℕ => ASDDomains.JetSpace μ 0 k;
      let Native := fun k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
      let Sob := fun k : ℕ => ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k;
      let Core := fun k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
      let jet := fun (k : ℕ) (a : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k a;
      let coeff := fun (T : Tensor) (j : ℕ) => CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j;
      ∀ (X : (k : ℕ) → Submodule ℝ (Jet k)),
        (∀ k, (X k : Set (Jet k)) = Native k) →
        ∀ (encY : X 0 ≃ₜ Sob 0) (readY : X 0 → Tensor) (gRef : ℝ →L[ℝ] X 0),
          (∀ y, (encY y).val = y.val) →
          (∀ y, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 0 S.weight (encY y) (readY y)) →
          (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gRef c) q 0 = Δref (c • cR) q 0) →
          ∃ (A : ℕ → ℝ) (shell : ∀ k : ℕ, Core k) (gRefHigh : ∀ k : ℕ, ℝ →L[ℝ] X k),
            (∀ j : ℕ, 0 < A j ∧ MemLp (coeff cR j) ∞ μ ∧ ∀ q : P, ‖coeff cR j q‖ ≤ A j) ∧
            (∀ k, (shell k).val.val = fR) ∧
            (∀ k (c : ℝ), (gRefHigh k c).val = c • jet k (shell k)) ∧
            ∀ (k : ℕ) (down : X k →L[ℝ] X 0),
              (∀ y, (down y).val.ofLp 0 = y.val.ofLp 0) →
              down.comp (gRefHigh k) = gRef := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  intro E g Dref ad Adj Tan AdjMap TanMap hAdj hTan hGeom hRegular cyl em off
    region readTime hOpen hDis hRegion hTimeRead ζ hζ hζPar χ cR Δref fR J μ Aref b
    Tensor Jet Native Sob Core jet coeff X hX encY readY gRef hEnc hPhys hRef
  obtain ⟨hcSmooth,hcOrb,hfSmooth,hfOrb,hcNorm,_,hcExt,hfExt⟩ :=
    OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport.the_same_incoming_cartan_and_normalized_reference_shell_are_orbifold_smooth_with_exact_higher_support
      S hGeom hRegular region readTime hOpen hDis hRegion hTimeRead ζ hζ hζPar
  let B : Set P := {q | q.val ∈ originalCompletionCompactBody disk 3}
  have hBClosed : IsClosed B :=
    (original_completion_compact_body_isCompact disk 3).isClosed.preimage
      (continuous_subtype_val : Continuous (Subtype.val : P → Completion.Ambient disk))
  have hB : MeasurableSet B := hBClosed.measurableSet
  have hFinite : μ B < ⊤ :=
    OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume.the_actual_original_measure_is_finite_on_each_completed_compact_body
      S hGeom 3
  have hMeas (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (j : ℕ) :
      AEStronglyMeasurable (coeff T j) μ := by
    let Value := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j
    letI : MeasurableSpace Value := borel Value
    letI : BorelSpace Value := ⟨rfl⟩
    have h : @Measurable P Value (borel P) (borel Value) (coeff T j) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 T hT (fun _ => 1) measurable_const j
    exact h.aestronglyMeasurable
  have hBound (T : Tensor) (hs : CovariantSobolev.SmoothTensor ad T)
      (ho : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T) (j : ℕ) :
      ∃ C > (0 : ℝ), ∀ q ∈ B, ‖coeff T j q‖ ≤ C := by
    obtain ⟨C,hC,h⟩ :=
      OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
        S hGeom 0 T hs ho 3 j
    exact ⟨C,hC,fun q hq => (h q hq).1⟩
  let Read (q : P) := CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q b
  have hTensorRead (T : Tensor) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T q = Read q (T q) := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [CovariantWeakSobolev.weightedTensor,Read,CFCMetricReadout.originalTensorReadout_full_value]
  have hZeroRead (T : Tensor) (q : P) : coeff T 0 q = Read q (T q) := by
    apply WithLp.ofLp_injective 2
    funext i
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g Dref.val T 0 q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q (T q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
    rw [one_mul]
    apply congrArg (fun x : Adj q => CovariantSobolev.metricFiberCoefficient ad b q x i.2)
    change T q _ = T q _
    exact congrArg (T q) (Subsingleton.elim _ _)
  have hZeroNorm (T : Tensor) (q : P) : ‖coeff T 0 q‖ = ‖T q 0‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let e := CFCMetricReadout.originalMetricONB g q
    have h := CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) ad g q b e (T q)
    rw [hZeroRead]
    change ‖Read q (T q)‖ ^ 2 = _
    refine h.trans ?_
    letI : Unique (Fin 0 → Fin 4) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → Tan q => ‖T q v‖ ^ 2) (Subsingleton.elim _ _)
  have coeffZero (T : Tensor) (j : ℕ) (q : P)
      (h : ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → Tan q,
        CovariantSobolev.jetAt ad g Dref.val T j q v = 0) :
      coeff T j q = 0 := by
    apply WithLp.ofLp_injective 2
    funext i
    have hz := h (fun l => CovariantSobolev.metricFrame g q (i.1 l))
    simp [coeff,CovariantSobolev.weightedJet,hz]
  choose Ac hAc hAcBound using hBound cR hcSmooth hcOrb
  choose Af hAf hAfBound using hBound fR hfSmooth hfOrb
  let A (j : ℕ) := max (Ac j) 1
  have hBoundC (j : ℕ) (q : P) : ‖coeff cR j q‖ ≤ A j := by
    by_cases hq : q ∈ B
    · exact (hAcBound j q hq).trans (le_max_left _ _)
    · cases j with
      | zero =>
        rw [hZeroNorm]
        exact (hcNorm q).trans (le_max_right _ _)
      | succ j =>
        rw [coeffZero cR (j+1) q (hcExt q hq j),norm_zero]
        exact zero_le_one.trans (le_max_right _ _)
  have hCartan (j : ℕ) : 0 < A j ∧ MemLp (coeff cR j) ∞ μ ∧ ∀ q : P, ‖coeff cR j q‖ ≤ A j :=
    ⟨zero_lt_one.trans_le (le_max_right _ _),
      memLp_top_of_bound (hMeas cR hcSmooth j) (A j) (ae_of_all _ (hBoundC j)),
      hBoundC j⟩
  run_tac liftM (recordBoundary "SAME_CARTAN_ALL_ORDER_CFC_LINFTY_AND_EXACT_RANK_ZERO_NORM")
  have hOff (j : ℕ) (q : P) (hq : q ∉ B) : coeff fR j q = 0 :=
    coeffZero fR j q (hfExt q hq j)
  have hMem (j : ℕ) : MemLp (coeff fR j) 2 μ := by
    have hRestr : MemLp (coeff fR j) 2 (μ.restrict B) := by
      letI : IsFiniteMeasure (μ.restrict B) := ⟨by simpa only [Measure.restrict_apply_univ] using hFinite⟩
      exact MemLp.of_bound (hMeas fR hfSmooth j).restrict (Af j)
        ((ae_restrict_mem hB).mono (hAfBound j))
    have hInd : B.indicator (coeff fR j) = coeff fR j := by
      funext q
      by_cases hq : q ∈ B
      · exact indicator_of_mem hq _
      · exact (indicator_of_notMem hq _).trans (hOff j q hq).symm
    exact hInd ▸ (memLp_indicator_iff_restrict hB).mpr hRestr
  let shell (k : ℕ) : Core k := ⟨⟨fR,hfSmooth,fun i => hMem i.val⟩,hfOrb⟩
  let highValue (k : ℕ) : X k :=
    ⟨jet k (shell k),by
      change jet k (shell k) ∈ (X k : Set (Jet k))
      rw [hX k]
      exact subset_closure (mem_range_self (shell k))⟩
  let high (k : ℕ) : ℝ →L[ℝ] X k := ContinuousLinearMap.toSpanSingleton ℝ (highValue k)
  have hHigh (k : ℕ) (c : ℝ) : (high k c).val = c • jet k (shell k) := rfl
  have hHighOne (k : ℕ) : (high k 1).val = jet k (shell k) := (hHigh k 1).trans (one_smul ℝ _)
  have hShell (k : ℕ) : ((jet k (shell k)).ofLp 0 : P → _) =ᵐ[μ] coeff fR 0 :=
    (hMem 0).coeFn_toLp
  run_tac liftM (recordBoundary "ACTUAL_REFERENCE_SHELL_IN_EVERY_NATIVE_CORE_AND_HIGH_DOMAIN")
  have hw (q : P) : 0 < S.weight q :=
    (OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds.the_actual_positive_weight_and_reciprocal_have_all_normalized_physical_covariant_bounds_on_the_same_compact_body
      S hGeom (fun e => e = false) hRegular).2.1 q
  let Y := gRef 1
  have hPhysY := hPhys Y
  change (fun q => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (readY Y) q) =ᵐ[μ]
    (fun q => S.weight q • ((encY Y).val.ofLp 0) q) at hPhysY
  rw [hEnc Y] at hPhysY
  have hLow : (Y.val.ofLp 0 : P → _) =ᵐ[μ] coeff fR 0 := by
    filter_upwards [hPhysY,hRef 1] with q hPhysq hRefq
    have hTensor : readY Y q = Δref cR q := by
      apply ContinuousMultilinearMap.ext
      intro v
      have hv : v = (0 : Fin 0 → Tan q) := Subsingleton.elim _ _
      change readY Y q v = Δref cR q v
      rw [hv]
      exact hRefq.trans (congrArg (fun C : Tensor => Δref C q 0) (one_smul ℝ cR))
    have hWeight : S.weight q • coeff fR 0 q = Read q (Δref cR q) := by
      rw [hZeroRead]
      change S.weight q • Read q ((S.weight q)⁻¹ • Δref cR q) = _
      rw [map_smul,smul_smul,mul_inv_cancel₀ (hw q).ne',one_smul]
    have hEq : S.weight q • (Y.val.ofLp 0) q = S.weight q • coeff fR 0 q :=
      hPhysq.symm.trans ((hTensorRead (readY Y) q).trans
        ((congrArg (Read q) hTensor).trans hWeight.symm))
    have h := congrArg (fun z : CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 0 => (S.weight q)⁻¹ • z) hEq
    simpa only [smul_smul,inv_mul_cancel₀ (hw q).ne',one_smul] using h
  refine ⟨A,shell,high,hCartan,fun _ => rfl,hHigh,?_⟩
  intro k down hDown
  apply ContinuousLinearMap.ext_ring
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext i
  obtain rfl : i = 0 := Fin.eq_zero i
  change (down (high k 1)).val.ofLp 0 = Y.val.ofLp 0
  rw [hDown,hHighOne]
  exact Lp.ext ((hShell k).trans hLow.symm)

run_cmd recordBoundary "SAME_LINEAR_REFERENCE_CARTAN_COLUMN_ON_EVERY_ZERO_SLOT_DESCENT"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain
