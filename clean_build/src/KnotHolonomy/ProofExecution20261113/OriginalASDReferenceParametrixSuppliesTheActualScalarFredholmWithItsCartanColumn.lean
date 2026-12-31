import KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarLaplacianHasItsActualCartanColumn
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarConnectionPerturbationIsCompactOnTheSameGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceParametrixSuppliesTheActualScalarFredholmWithItsCartanColumn

universe u v

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1350:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d750e244077b_B1350_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
          L₀.IsFredholm ∧ L.IsFredholm


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private theorem fredholm_of_two_compact_errors {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (Q : Y →L[ℝ] X)
    (hL : IsCompactOperator (ContinuousLinearMap.id ℝ X - Q.comp T : X →L[ℝ] X))
    (hR : IsCompactOperator (ContinuousLinearMap.id ℝ Y - T.comp Q : Y →L[ℝ] Y)) :
    T.IsFredholm := by
  let I := ContinuousLinearMap.id ℝ Y
  have hI : IsCompactOperator (I - I.comp I : Y →L[ℝ] Y) := by
    simpa [I] using (isCompactOperator_zero : IsCompactOperator ((0 : Y →L[ℝ] Y) : Y → Y))
  have hZero : IsCompactOperator ((0 : X →L[ℝ] Y) : X → Y) := isCompactOperator_zero
  have h :=
    KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient.original_weighted_scalar_factors_supply_two_exact_compact_defects_and_fredholm
      X Y Y T I Q Q I I (0 : X →L[ℝ] Y) hL hI hR hI hZero
  simpa only [I,ContinuousLinearMap.id_comp,add_zero] using h.2.2.2.2


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_connection_and_cartan_column_preserve_both_compact_parametrix_defects : literalOriginalJudgment.{u,v} := by
  classical
  intro K disk ν omega S hGeom hFlat hW P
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
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames hLift
    W Tensor Phys cyl off g ad region r hOpen hDisj hRegion hTime
    A aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model
    X Y _ _ _ _ _ _ encX encY readX readY hPhysX hPhysY hLinearX hLinearY
    Δref ΔA Core2 liftCore physicalCore hCore Nref Qref hReference hQx hQy ζ hζ hPar hUnit μ b D
  have hOperators :=
    KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarLaplacianHasItsActualCartanColumn.same_original_Cartan_cutoff_extends_the_actual_scalar_laplacian
      S hGeom hFlat hW hFrames hLift region r hOpen hDisj hRegion hTime
      A aRef aH hAReal hAWeighted Aactual hAc DA model
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY ζ hζ hPar hUnit
  obtain ⟨χR,hχ,hSupp,hBound,hOff,hPlateau,hTimeCut,hFields⟩ := hOperators
  refine ⟨χR,hχ,hSupp,hBound,hOff,hPlateau,hTimeCut,?_⟩
  intro cR readD
  obtain ⟨L₀,Lref,Pert,gR,L,hSmooth,hMem,hAdd,hCoreFormula,hSplit,hColumn,hActual⟩ := hFields
  refine ⟨L₀,Lref,Pert,gR,L,hSmooth,hMem,hAdd,hCoreFormula,hSplit,hColumn,hActual,?_⟩
  intro Kpert Qx Qy split PX PC IX IC Qext
  run_tac liftM (recordBoundary "SAME_B1027_CUTOFF_CARTAN_COLUMN_AND_BOUNDED_NATIVE_OPERATORS")
  have hPairRead (a : Core2) : ∀ᵐ q ∂μ,
      readY (Nref (liftCore a)) q 0 = Δref (physicalCore a) q 0 ∧
      readY (L₀ (liftCore a)) q 0 = ΔA (physicalCore a) q 0 := by
    obtain ⟨ha,hSmoothA⟩ := hCore a
    have hSmoothRead : CovariantSobolev.SmoothTensor Adj (readX (liftCore a)) := by
      rw [ha]
      exact hSmoothA
    have hRead := hCoreFormula (liftCore a) hSmoothRead
    rw [ha] at hRead
    filter_upwards [hReference a,hRead] with q hqRef hqActual
    exact ⟨hqRef,hqActual.2.2⟩
  have hCompactK : IsCompactOperator Kpert :=
    KnotHolonomy.ProofExecution20261113.OriginalASDScalarConnectionPerturbationIsCompactOnTheSameGraph.the_same_original_weighted_connection_perturbation_is_compact
      S hGeom hFlat hW hFrames hLift region hOpen hRegion A aRef aH hAReal hAWeighted
      Aactual hAc DA model X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY
      L₀ Nref hPairRead
  run_tac liftM (recordBoundary "SAME_B1142_COMPACT_CONNECTION_DIFFERENCE")
  have hPerturb (x : X) : L₀ x = Nref x + Kpert x := by
    change L₀ x = Nref x + (L₀ x - Nref x)
    abel
  have hLow : L₀ = Nref + Kpert := ContinuousLinearMap.ext hPerturb
  have hLeftLow : ContinuousLinearMap.id ℝ X - Qref.comp L₀ = Qx - Qref.comp Kpert := by
    apply ContinuousLinearMap.ext
    intro x
    change x - Qref (L₀ x) = (x - Qref (Nref x)) - Qref (Kpert x)
    rw [hPerturb x,map_add]
    abel
  have hRightLow : ContinuousLinearMap.id ℝ Y - L₀.comp Qref = Qy - Kpert.comp Qref := by
    apply ContinuousLinearMap.ext
    intro y
    change y - L₀ (Qref y) = (y - Nref (Qref y)) - Kpert (Qref y)
    rw [hPerturb (Qref y)]
    abel
  have hLowLc : IsCompactOperator (ContinuousLinearMap.id ℝ X - Qref.comp L₀ : X →L[ℝ] X) := by
    rw [hLeftLow]
    exact hQx.sub (hCompactK.clm_comp Qref)
  have hLowRc : IsCompactOperator (ContinuousLinearMap.id ℝ Y - L₀.comp Qref : Y →L[ℝ] Y) := by
    rw [hRightLow]
    exact hQy.sub (hCompactK.comp_clm Qref)
  have hL0Fredholm := fredholm_of_two_compact_errors L₀ Qref hLowLc hLowRc
  have hIX (x : X) : split (IX x) = (x,0) := split.apply_symm_apply (x,0)
  have hIC (c : ℝ) : split (IC c) = (0,c) := split.apply_symm_apply (0,c)
  have hCoords (x : D) : IX (PX x) + IC (PC x) = x := by
    apply split.injective
    rw [map_add,hIX,hIC]
    change ((split x).1, (0 : ℝ)) + ((0 : X),(split x).2) = split x
    simp
  have hPXIX (x : X) : PX (IX x) = x := congrArg Prod.fst (hIX x)
  have hPCIX (x : X) : PC (IX x) = 0 := congrArg Prod.snd (hIX x)
  have hSum (x : D) : L x = L₀ (PX x) + gR (PC x) := hSplit x
  have hLeft : ContinuousLinearMap.id ℝ D - Qext.comp L =
      IX.comp ((Qx - Qref.comp Kpert).comp PX) + (IC - Qext.comp gR).comp PC := by
    apply ContinuousLinearMap.ext
    intro x
    change x - Qext (L x) =
      IX ((Qx - Qref.comp Kpert) (PX x)) + (IC (PC x) - Qext (gR (PC x)))
    have hx : (Qx - Qref.comp Kpert) (PX x) = PX x - Qref (L₀ (PX x)) :=
      congrArg (fun f : X →L[ℝ] X => f (PX x)) hLeftLow.symm
    rw [hSum x,map_add,hx,map_sub]
    change x - (Qext (L₀ (PX x)) + Qext (gR (PC x))) =
      IX (PX x) - Qext (L₀ (PX x)) + (IC (PC x) - Qext (gR (PC x)))
    calc
      _ = (IX (PX x) + IC (PC x)) - (Qext (L₀ (PX x)) + Qext (gR (PC x))) :=
        congrArg (fun z : D => z - (Qext (L₀ (PX x)) + Qext (gR (PC x)))) (hCoords x).symm
      _ = _ := by abel
  have hRight : ContinuousLinearMap.id ℝ Y - L.comp Qext = Qy - Kpert.comp Qref := by
    apply ContinuousLinearMap.ext
    intro y
    change y - L (IX (Qref y)) = (Qy - Kpert.comp Qref) y
    rw [hSum,hPXIX,hPCIX,map_zero,add_zero]
    exact congrArg (fun f : Y →L[ℝ] Y => f y) hRightLow
  run_tac liftM (recordBoundary "LOW_AND_CARTAN_EXTENSION_EXACT_DEFECT_FORMULAS")
  have hRealColumn : IsCompactOperator ((IC - Qext.comp gR : ℝ →L[ℝ] D) : ℝ → D) :=
    isCompactOperator_of_locallyCompactSpace_rng (IC - Qext.comp gR)
  have hCColumn : IsCompactOperator ((IC - Qext.comp gR).comp PC : D →L[ℝ] D) :=
    hRealColumn.comp_clm PC
  have hCompactL : IsCompactOperator (ContinuousLinearMap.id ℝ D - Qext.comp L : D →L[ℝ] D) := by
    rw [hLeft]
    exact (((hQx.sub (hCompactK.clm_comp Qref)).comp_clm PX).clm_comp IX).add hCColumn
  have hCompactR : IsCompactOperator (ContinuousLinearMap.id ℝ Y - L.comp Qext : Y →L[ℝ] Y) := by
    rw [hRight]
    exact hQy.sub (hCompactK.comp_clm Qref)
  have hFredholm := fredholm_of_two_compact_errors L Qext hCompactL hCompactR
  exact ⟨hLow,hCompactK,hLeftLow,hRightLow,hLeft,hRight,hCompactL,hCompactR,hL0Fredholm,hFredholm⟩


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_connection_and_cartan_column_preserve_both_compact_parametrix_defects

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceParametrixSuppliesTheActualScalarFredholmWithItsCartanColumn
