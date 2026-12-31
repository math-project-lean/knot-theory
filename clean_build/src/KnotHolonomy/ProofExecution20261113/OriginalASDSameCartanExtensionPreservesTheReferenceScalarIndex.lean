import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceParametrixSuppliesTheActualScalarFredholmWithItsCartanColumn
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanExtensionPreservesTheReferenceScalarIndex

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1361:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_576759111a7c_B1361_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
private theorem reference_delta_const_smul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (T : ASDAdjoint.CovariantTensor E 0) (a : ℝ),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ q : ASDGeometry.Complement G,
      scalarNativeDeltaCore E J g A D (a • T) q 0 =
        a • scalarNativeDeltaCore E J g A D T q 0 := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro g A D T a hT q
  have hScaled : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (a • T) :=
    original_smooth_scalar_mul_tensor E J (fun _ => a) contMDiff_const 0 T hT
  have hApply (τ : ASDAdjoint.Section E) (hτ : ASDAdjoint.SmoothSection E J τ)
      (p : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) p) :
      D.val (a • τ) p v = a • D.val τ p v :=
    DFunLike.congr_fun (D.val.isCovariantDerivativeOnUniv.smul_const a
      ((hτ p).mdifferentiableAt (by simp))) v
  have hJet (v w : TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (a • T) 2 q ![v,w] =
        a • CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 2 q ![v,w] := by
    obtain ⟨X,hX,hXq⟩ := original_global_smooth_vector_field_with_value q v
    obtain ⟨Y,hY,hYq⟩ := original_global_smooth_vector_field_with_value q w
    rw [← hXq,← hYq,
      original_adjoint_scalar_second_jet_native_value E J g A D _ hScaled X Y hX hY,
      original_adjoint_scalar_second_jet_native_value E J g A D T hT X Y hX hY]
    let τ : ASDAdjoint.Section E := fun p => T p 0
    let τY : ASDAdjoint.Section E := fun p => D.val τ p (Y p)
    have hτ := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
    have hτY := original_native_scalar_covariant_directional_section_smooth E J g A D T hT Y hY
    have hDir : (fun p => D.val (a • τ) p (Y p)) = a • τY := by
      funext p
      exact hApply τ hτ p (Y p)
    let vLC := CovariantSobolev.leviCivitaFormula g Y X q
    change D.val (fun p => D.val (a • τ) p (Y p)) q (X q) - D.val (a • τ) q vLC =
      a • (D.val τY q (X q) - D.val τ q vLC)
    rw [hDir,hApply τY hτY q (X q),hApply τ hτ q vLC,smul_sub]
  have hTrace (U : ASDAdjoint.CovariantTensor E 0) (hU : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U) :
      scalarNativeDeltaCore E J g A D U q 0 =
        -(∑ i : Fin 4, CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val U 2 q
          ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]) := by
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val U 2 q
        ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = _
    exact congrArg Neg.neg (original_scalar_second_jet_trace E J g A D U hU q).symm
  rw [hTrace _ hScaled,hTrace _ hT]
  simp_rw [hJet]
  rw [← Finset.smul_sum,smul_neg]

private theorem fredholm_from_compact_defects {D Y : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (T : D →L[ℝ] Y) (Q : Y →L[ℝ] D)
    (hL : IsCompactOperator (ContinuousLinearMap.id ℝ D - Q.comp T : D →L[ℝ] D))
    (hR : IsCompactOperator (ContinuousLinearMap.id ℝ Y - T.comp Q : Y →L[ℝ] Y)) :
    T.IsFredholm := by
  let I := ContinuousLinearMap.id ℝ Y
  have hI : IsCompactOperator (I - I.comp I : Y →L[ℝ] Y) := by
    simpa [I] using (isCompactOperator_zero : IsCompactOperator ((0 : Y →L[ℝ] Y) : Y → Y))
  have hZero : IsCompactOperator ((0 : D →L[ℝ] Y) : D → Y) := isCompactOperator_zero
  have h :=
    OriginalASDWeightedScalarGaugeQuotient.original_weighted_scalar_factors_supply_two_exact_compact_defects_and_fredholm
      D Y Y T I Q Q I I (0 : D →L[ℝ] Y) hL hI hR hI hZero
  simpa only [I,ContinuousLinearMap.id_comp,add_zero] using h.2.2.2.2

private theorem compact_path_index {D Y : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (L Lref : D →L[ℝ] Y) (Q : Y →L[ℝ] D)
    (hL : IsCompactOperator (ContinuousLinearMap.id ℝ D - Q.comp L : D →L[ℝ] D))
    (hR : IsCompactOperator (ContinuousLinearMap.id ℝ Y - L.comp Q : Y →L[ℝ] Y))
    (hK : IsCompactOperator (L - Lref : D →L[ℝ] Y)) :
    (∀ s : ℝ, (Lref + s • (L - Lref)).IsFredholm) ∧ Lref.IsFredholm ∧ L.index = Lref.index := by
  let K := L - Lref
  let F (s : ℝ) : D →L[ℝ] Y := L + (s-1) • K
  have hSmooth : Continuous F := continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hSame (s : ℝ) : F s = Lref + s • (L-Lref) := by
    change L + (s-1) • K = Lref + s • K
    rw [sub_smul,one_smul]
    dsimp [K]
    abel
  have hFred (s : ℝ) : (F s).IsFredholm := by
    let T := (s-1) • K
    have hc : IsCompactOperator T := hK.smul (s-1)
    have hEqL : ContinuousLinearMap.id ℝ D - Q.comp (F s) =
        (ContinuousLinearMap.id ℝ D - Q.comp L) - Q.comp T := by
      apply ContinuousLinearMap.ext
      intro x
      change x - Q (L x + T x) = x - Q (L x) - Q (T x)
      rw [map_add]
      abel
    have hEqR : ContinuousLinearMap.id ℝ Y - (F s).comp Q =
        (ContinuousLinearMap.id ℝ Y - L.comp Q) - T.comp Q := by
      apply ContinuousLinearMap.ext
      intro y
      change y - (L (Q y) + T (Q y)) = y - L (Q y) - T (Q y)
      abel
    apply fredholm_from_compact_defects (F s) Q
    · rw [hEqL]
      exact hL.sub (hc.clm_comp Q)
    · rw [hEqR]
      exact hR.sub (hc.comp_clm Q)
  have hF0 : F 0 = Lref := by rw [hSame,zero_smul,add_zero]
  have hF1 : F 1 = L := by simp [F]
  have hLoc : IsLocallyConstant (fun s => (F s).index) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    exact hSmooth.continuousAt.tendsto.eventually (hFred s).eventually_nhds_index_eq
  have hIndex : (F 1).index = (F 0).index := hLoc.apply_eq_of_preconnectedSpace 1 0
  rw [hF1,hF0] at hIndex
  exact ⟨fun s => hSame s ▸ hFred s,hF0 ▸ hFred 0,hIndex⟩

run_cmd recordBoundary "REFERENCE_COLUMN_SCALING_AND_ACTUAL_COMPACT_PATH"

set_option linter.style.haveILetI false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 8192 in
theorem the_actual_and_reference_scalar_laplacians_with_the_same_cartan_extension_have_equal_index :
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
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e (z : cyl) => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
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
      let Core2 := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2;
      let liftCore := fun (a : Core2) =>
        encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2 a);
      let physicalCore := fun (a : Core2) (p : P) => S.weight p • a.val.val p;
      (∀ a : Core2, readX (liftCore a) = physicalCore a ∧
        CovariantSobolev.SmoothTensor ad (physicalCore a)) →
      ∀ (Nref : X →L[ℝ] Y) (Qref : Y →L[ℝ] X),
        (∀ a : Core2, ∀ᵐ p ∂S.measure,
          readY (Nref (liftCore a)) p 0 = Δref (physicalCore a) p 0) →
        IsCompactOperator (ContinuousLinearMap.id ℝ X - Qref.comp Nref : X →L[ℝ] X) →
        IsCompactOperator (ContinuousLinearMap.id ℝ Y - Nref.comp Qref : Y →L[ℝ] Y) →
      ∀ (ζ : ASDAdjoint.CovariantTensor S.bundle 0),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (region false) →
        (∀ q ∈ region false, ∀ i : Fin 4,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q
            ![CovariantSobolev.tangentFrame q i] = 0) →
        (∀ q ∈ region false, ‖ζ q 0‖ = 1) →
      let μ := S.measure;
      let b := ASDDomains.coefficientBasis;
      let D := WithLp 2 (X × ℝ);
      ∃ (χR : P → ℝ),
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χR ∧ tsupport χR ⊆ region false ∧
        (∀ p, 0 ≤ χR p ∧ χR p ≤ 1) ∧
        (∀ p, p ∉ region false → χR p = 0) ∧
        (∀ p ∈ region false, 3 ≤ r false p → χR p = 1) ∧
        (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
          χR (ASDGeometry.endPoint S.completion false z hz) = Real.smoothTransition (z.2.val-2)) ∧
        let cR : Tensor 0 := fun p => χR p • ζ p;
        let readD : D → Tensor 0 := fun x => readX (WithLp.ofLp x).1 + (WithLp.ofLp x).2 • cR;
        ∃ (L₀ Lref Pert : X →L[ℝ] Y) (gR : ℝ →L[ℝ] Y) (L : D →L[ℝ] Y),
          CovariantSobolev.SmoothTensor Adj cR ∧
          MemLp (CovariantWeakSobolev.weightedTensor Adj g b (fun q => (S.weight q)⁻¹) (ΔA cR)) 2 μ ∧
          L₀ = Lref + Pert ∧
          (∀ x, CovariantSobolev.SmoothTensor Adj (readX x) →
            ∀ᵐ q ∂μ, readY (Lref x) q 0 = Δref (readX x) q 0 ∧
              readY (Pert x) q 0 = ΔA (readX x) q 0 - Δref (readX x) q 0 ∧
              readY (L₀ x) q 0 = ΔA (readX x) q 0) ∧
          (∀ x : D, L x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2) ∧
          (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gR c) q 0 = ΔA (c • cR) q 0) ∧
          (∀ x : D, CovariantSobolev.SmoothTensor Adj (readD x) →
            ∀ᵐ q ∂μ, readY (L x) q 0 = ΔA (readD x) q 0) ∧
          let Kpert := L₀ - Nref;
          let Qx := ContinuousLinearMap.id ℝ X - Qref.comp Nref;
          let Qy := ContinuousLinearMap.id ℝ Y - Nref.comp Qref;
          let split := WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ;
          let PX := (ContinuousLinearMap.fst ℝ X ℝ).comp split.toContinuousLinearMap;
          let PC := (ContinuousLinearMap.snd ℝ X ℝ).comp split.toContinuousLinearMap;
          let IX := split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ X ℝ);
          let IC := split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ X ℝ);
          let Qext := IX.comp Qref;
          L₀ = Nref + Kpert ∧ IsCompactOperator Kpert ∧
          ContinuousLinearMap.id ℝ X - Qref.comp L₀ = Qx - Qref.comp Kpert ∧
          ContinuousLinearMap.id ℝ Y - L₀.comp Qref = Qy - Kpert.comp Qref ∧
          ContinuousLinearMap.id ℝ D - Qext.comp L =
            IX.comp ((Qx - Qref.comp Kpert).comp PX) + (IC - Qext.comp gR).comp PC ∧
          ContinuousLinearMap.id ℝ Y - L.comp Qext = Qy - Kpert.comp Qref ∧
          IsCompactOperator (ContinuousLinearMap.id ℝ D - Qext.comp L : D →L[ℝ] D) ∧
          IsCompactOperator (ContinuousLinearMap.id ℝ Y - L.comp Qext : Y →L[ℝ] Y) ∧
          L₀.IsFredholm ∧ L.IsFredholm ∧
          ∃ (gRef : ℝ →L[ℝ] Y) (LrefExt : D →L[ℝ] Y),
            (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gRef c) q 0 = Δref (c • cR) q 0) ∧
            (∀ q ∉ region false, Δref cR q 0 = 0) ∧
            (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
              let q := ASDGeometry.endPoint S.completion false z hz;
              Δref cR q 0 = (-deriv (deriv Real.smoothTransition) (z.2.val - 2)) • ζ q 0) ∧
            (∀ x : D, LrefExt x = Nref (WithLp.ofLp x).1 + gRef (WithLp.ofLp x).2) ∧
            L - LrefExt = Kpert.comp PX + (gR - gRef).comp PC ∧
            IsCompactOperator (L - LrefExt : D →L[ℝ] Y) ∧
            (∀ s : ℝ, (LrefExt + s • (L - LrefExt)).IsFredholm) ∧
            LrefExt.IsFredholm ∧ L.index = LrefExt.index


:= by
  classical
  intro K disk ν omega S hGeom hFlat hWeight P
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
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames hLift
  intro W Tensor Phys cyl off g ad region r hOpen hDisjoint hRegion hTime
  intro A aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model
  intro X Y _ _ _ _ _ _ encX encY readX readY hPhysX hPhysY hLinearX hLinearY
  intro Δref ΔA Core2 liftCore physicalCore hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit μ b D
  obtain ⟨χR,hχR,hχSupp,hχBound,hχOff,hχPlateau,hχTime,hFred⟩ :=
    OriginalASDReferenceParametrixSuppliesTheActualScalarFredholmWithItsCartanColumn.the_actual_connection_and_cartan_column_preserve_both_compact_parametrix_defects
      S hGeom hFlat hWeight hFrames hLift region r hOpen hDisjoint hRegion hTime
      A aRef aH hAReal hAWeighted Aactual hAc DA model
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY hCore
      Nref Qref hNref hQx hQy ζ hζ hPar hUnit
  obtain ⟨χC,_,hχCSupp,hχCTime,hCartan⟩ :=
    OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm.same_original_cartan_time_cutoff_has_its_actual_reference_laplacian_and_bounds
      S hGeom hWeight hFrames region r hOpen hDisjoint hRegion hTime
  have hCut : χC = χR := by
    funext q
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).mp hq
      exact (hχCTime z hz ht).trans (hχTime z hz ht).symm
    · have hZero : χC q = 0 := by
        by_contra hNZ
        exact hq (hχCSupp (subset_tsupport _ hNZ))
      exact hZero.trans (hχOff q hq).symm
  subst χC
  refine ⟨χR,hχR,hχSupp,hχBound,hχOff,hχPlateau,hχTime,?_⟩
  intro cR readD
  obtain ⟨L₀,Lref,Pert,gR,L,hcR,hLap,hDecomp,hReadOp,hL,hgR,hReadD,hDefects⟩ := hFred
  obtain ⟨_,_,_,hRefOutside,hRefTrace,hRefL2⟩ := hCartan ζ hζ hPar hUnit
  run_tac liftM (recordBoundary "SAME_ACTUAL_CARTAN_CUTOFF_AND_REFERENCE_COLLAR_TRACE")
  refine ⟨L₀,Lref,Pert,gR,L,hcR,hLap,hDecomp,hReadOp,hL,hgR,hReadD,?_⟩
  intro Kpert Qx Qy split PX PC IX IC Qext
  obtain ⟨hPertEq,hPertCmp,hDX,hDY,hDL,hDLY,hCmpX,hCmpY,hFredBase,hFredExt⟩ := hDefects
  refine ⟨hPertEq,hPertCmp,hDX,hDY,hDL,hDLY,hCmpX,hCmpY,hFredBase,hFredExt,?_⟩
  let φ := S.weight
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hWeight.1.1
  have hNe (q : P) : φ q ≠ 0 := (hWeight.1.2.1 q).1.ne'
  let rank := ASDDomains.coefficientDimension
  let Z := CovariantSobolev.JetValue (n := 4) (r := rank) 0 0
  let coef (w : P → ℝ) (T : Tensor 0) : P → Z := CovariantWeakSobolev.weightedTensor Adj g b w T
  let invWeight := fun q : P => (φ q)⁻¹
  have hZeroValue (w : P → ℝ) (T : Tensor 0) (q : P) :
      coef w T q = WithLp.toLp 2 (fun idx : CovariantSobolev.JetIndex (n := 4) (r := rank) 0 0 =>
        w q * (CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b (T q 0)) idx.2) := by
    apply PiLp.ext
    intro idx
    have he := show (fun j : Fin 0 => CovariantSobolev.metricFrame g q (idx.1 j)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) q) from Subsingleton.elim _ _
    change w q * CovariantSobolev.metricFiberCoefficient Adj b q
      (T q (fun j : Fin 0 => CovariantSobolev.metricFrame g q (idx.1 j))) idx.2 = _
    rw [he]
    rfl
  let nativeColumn := Δref cR
  have hSmoothNative : CovariantSobolev.SmoothTensor Adj nativeColumn :=
    original_scalar_native_delta_core_smooth S.bundle S.adjoint g Aref Dref cR hcR
  let column : Tensor 0 := fun q => invWeight q • nativeColumn q
  have hSmoothColumn : CovariantSobolev.SmoothTensor Adj column :=
    original_smooth_scalar_mul_tensor S.bundle S.adjoint invWeight (hφ.inv₀ hNe) 0 nativeColumn hSmoothNative
  let zeroRead := CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) column 0
  have hNormalizedRead : zeroRead = coef invWeight nativeColumn := by
    funext q
    have he := congrFun (original_zero_weighted_jet_eq_weighted_tensor S.bundle S.adjoint g Aref Dref column) q
    change zeroRead q = coef (fun _ => 1) column q at he
    rw [he,hZeroValue,hZeroValue]
    apply PiLp.ext
    intro idx
    let R := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b
    change 1 * (R ((φ q)⁻¹ • nativeColumn q 0)) idx.2 = (φ q)⁻¹ * (R (nativeColumn q 0)) idx.2
    rw [one_mul,R.map_smul]
    rfl
  have hL₂ : MemLp zeroRead 2 μ := by
    rw [hNormalizedRead]
    exact hRefL2
  obtain ⟨u₀,_,_,_,hu₀,_,_,_⟩ :=
    OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget.the_same_smooth_scalar_with_L2_coefficients_lies_in_the_actual_zero_jet_closure
      S column hSmoothColumn hL₂
  let y₀ := encY.symm u₀
  have hY₀ : ∀ᵐ q ∂μ, readY y₀ q 0 = nativeColumn q 0 := by
    have hy := hPhysY y₀
    change coef (fun _ => 1) (readY y₀) =ᵐ[μ] (fun q => φ q •
      (ASDDomains.zeroJet S.bundle S.adjoint S.atlas g μ Aref Dref 0 0 (encY y₀)) q) at hy
    have hEnc : encY y₀ = u₀ := encY.apply_symm_apply _
    rw [hEnc] at hy
    filter_upwards [hy,hL₂.coeFn_toLp] with q hyq hq
    change coef (fun _ => 1) (readY y₀) q = φ q •
      ASDDomains.zeroJet S.bundle S.adjoint S.atlas g μ Aref Dref 0 0 u₀ q at hyq
    change ASDDomains.zeroJet S.bundle S.adjoint S.atlas g μ Aref Dref 0 0 u₀ = hL₂.toLp zeroRead at hu₀
    change (hL₂.toLp zeroRead) q = zeroRead q at hq
    rw [hu₀,hq,hNormalizedRead,hZeroValue,hZeroValue] at hyq
    let R := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b
    apply R.injective
    apply PiLp.ext
    intro j
    have h := congrArg (fun v : Z => v (0,j)) hyq
    change 1 * R (readY y₀ q 0) j = φ q * ((φ q)⁻¹ * R (nativeColumn q 0) j) at h
    rwa [one_mul,← mul_assoc,mul_inv_cancel₀ (hNe q),one_mul] at h
  have hYZero : readY (0 : Y) = 0 := by
    have h : readY (0 : Y) = readY 0 + readY 0 := by
      simpa only [smul_zero,add_zero,one_smul] using hLinearY (0 : Y) 0 1
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hYSmul (a : ℝ) (y : Y) : readY (a • y) = a • readY y := by
    simpa only [zero_add,hYZero] using hLinearY (0 : Y) y a
  let gRef : ℝ →L[ℝ] Y := (ContinuousLinearMap.id ℝ ℝ).smulRight y₀
  have hColumn (a : ℝ) : ∀ᵐ q ∂μ, readY (gRef a) q 0 = Δref (a • cR) q 0 := by
    have hs : readY (gRef a) = a • readY y₀ := hYSmul a y₀
    filter_upwards [hY₀] with q hq
    change readY (gRef a) q 0 = Δref (a • cR) q 0
    rw [hs,reference_delta_const_smul S.bundle S.adjoint g Aref Dref cR a hcR q]
    change a • readY y₀ q 0 = a • nativeColumn q 0
    rw [hq]
  run_tac liftM (recordBoundary "SAME_NATIVE_ZERO_JET_REFERENCE_COLUMN")
  let LrefExt : D →L[ℝ] Y := Nref.comp PX + gRef.comp PC
  have hRefExt (x : D) : LrefExt x = Nref (WithLp.ofLp x).1 + gRef (WithLp.ofLp x).2 := rfl
  have hDiff : L - LrefExt = Kpert.comp PX + (gR - gRef).comp PC := by
    apply ContinuousLinearMap.ext
    intro x
    change L x - (Nref (PX x) + gRef (PC x)) = (L₀ - Nref) (PX x) + (gR - gRef) (PC x)
    have h := hL x
    change L x = L₀ (PX x) + gR (PC x) at h
    rw [h]
    change L₀ (PX x) + gR (PC x) - (Nref (PX x) + gRef (PC x)) =
      L₀ (PX x) - Nref (PX x) + (gR (PC x) - gRef (PC x))
    abel
  have hCompact : IsCompactOperator (L - LrefExt : D →L[ℝ] Y) := by
    rw [hDiff]
    have hFiniteColumn : IsCompactOperator ((gR - gRef : ℝ →L[ℝ] Y) : ℝ → Y) :=
      isCompactOperator_of_locallyCompactSpace_rng (gR - gRef)
    exact (hPertCmp.comp_clm PX).add (hFiniteColumn.comp_clm PC)
  obtain ⟨hPath,hReference,hIndex⟩ := compact_path_index L LrefExt Qext hCmpX hCmpY hCompact
  exact ⟨gRef,LrefExt,hColumn,hRefOutside,hRefTrace,hRefExt,hDiff,hCompact,hPath,hReference,hIndex⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanExtensionPreservesTheReferenceScalarIndex
