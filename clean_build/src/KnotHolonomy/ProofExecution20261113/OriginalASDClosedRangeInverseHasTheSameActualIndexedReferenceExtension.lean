import KnotHolonomy.ProofExecution20261113.OriginalASDSameFredholmAndHarmonicGraphHasTheActualClosedRangeInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDSameExtendedReferenceLaplacianHasTrivialKernel
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedScalarGraphHasItsActualCovariantGradient
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedDomainHasItsActualWeightedEnergyPairingRead
import KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanExtensionPreservesTheReferenceScalarIndex

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDClosedRangeInverseHasTheSameActualIndexedReferenceExtension

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1403:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f5069c379b58_B1403_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"



open OriginalASDSameFredholmAndHarmonicGraphHasTheActualClosedRangeInverse
open OriginalASDSameExtendedReferenceLaplacianHasTrivialKernel
open OriginalASDReferenceExtendedScalarGraphHasItsActualCovariantGradient
open OriginalASDReferenceExtendedDomainHasItsActualWeightedEnergyPairingRead

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option linter.tacticAnalysis.introMerge false in
set_option maxHeartbeats 22000000 in
set_option synthInstance.maxHeartbeats 370000 in
theorem the_same_actual_original_and_reference_extensions_share_one_cartan_column_and_closed_range_inverse :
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
    (∀ e, Measurable (r e)) →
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
      let step : Bool → ℝ → P → ℝ := by
        classical
        exact fun e a q =>
          if q ∈ region e then Real.smoothTransition (r e q-a) else 0;
      let cR : Tensor 0 := fun q => step false 2 q • ζ q;
      let zero := fun (T : Tensor 0) => CovariantSobolev.weightedJet ad g Dref.val b
        (fun _ => 1) T (0 : ℕ);
      let grad := fun (T : Tensor 0) => CovariantSobolev.weightedJet ad g Dref.val b
        (fun _ => 1) T (1 : ℕ);
      ∃ (L₀ : X →L[ℝ] Y) (gR gRef : ℝ →L[ℝ] Y) (L LrefExt : D →L[ℝ] Y),
        CovariantSobolev.SmoothTensor ad cR ∧
        (∀ q : P, ‖cR q 0‖ ≤ 1) ∧ MemLp (zero cR) ∞ μ ∧ MemLp (grad cR) 2 μ ∧
        (∀ a : Core2, ∀ᵐ p : P ∂μ, readY (L₀ (liftCore a)) p 0 = ΔA (physicalCore a) p 0) ∧
        (∀ c : ℝ, ∀ᵐ p : P ∂μ,
          readY (gR c) p 0 = ΔA (c • cR) p 0) ∧
        (∀ c : ℝ, ∀ᵐ p : P ∂μ,
          readY (gRef c) p 0 = Δref (c • cR) p 0) ∧
        (∀ p ∉ region false, Δref cR p 0 = 0) ∧
        (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
          let p := ASDGeometry.endPoint S.completion false z hz;
          Δref cR p 0 = (-deriv (deriv Real.smoothTransition) (z.2.val-2)) • ζ p 0) ∧
        (∀ x : D, L x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2) ∧
        (∀ x : D, LrefExt x = Nref (WithLp.ofLp x).1 + gRef (WithLp.ofLp x).2) ∧
        IsCompactOperator (L - LrefExt : D →L[ℝ] Y) ∧
        L.IsFredholm ∧ LrefExt.IsFredholm ∧ L.index = LrefExt.index ∧
        Function.Injective L ∧ Function.Injective LrefExt ∧
        ∃ R : D ≃L[ℝ] L.range,
          (∀ x : D, (R x : Y) = L x) ∧
          (∀ y : L.range, L (R.symm y) = y.val) ∧
          ∃ C > (0 : ℝ), ∀ y : L.range, ‖R.symm y‖ ≤ C * ‖y‖


:= by
  classical
  intro K disk ν omega S hGeom hFlat hWeight P
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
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
  intro W Tensor Phys cyl off g ad region r hOpen hDisjoint hRegion hTime hTimeMeas
  intro A aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model
  intro X Y _ _ _ _ _ _ encX encY readX readY hPhysX hPhysY hLinearX hLinearY
  intro Δref ΔA Core2 liftCore physicalCore hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit
    μ b D step cR zero grad

  -- Keep the actual closed-range inverse and its exact original range.
  obtain ⟨χI,_hχI,_hχISupp,_hχIBnd,hχIOff,_hχIPlat,hχITime,hInvData⟩ :=
    the_same_original_extended_scalar_laplacian_is_injective_fredholm_with_its_closed_range_inverse
      S hGeom hFlat hWeight hFrames hLift region r hOpen hDisjoint hRegion hTime hTimeMeas
      A aRef aH hAReal hAWeighted Aactual hAc DA model
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY hCore
      Nref Qref hNref hQx hQy ζ hζ hPar hUnit
  obtain ⟨L₀,_LbaseI,_pertI,gR,L,_hSmoothI,_hLapI,_hDecompI,hReadI,hLSplit,hColI,_hReadDI,
    hInvDefs⟩ := hInvData
  obtain ⟨_hPertI,_hCmpI,_hDXI,_hDYI,_hDLI,_hDLYI,_hQXI,_hQYI,_hFredI,hFredL,
    _hNativeI,hGradData⟩ := hInvDefs
  obtain ⟨_dX,_dR,_dA,_hDA,_hDXCore,_hDR,_hDACore,hEnergy⟩ := hGradData
  obtain ⟨_ZY,_hZYCont,_hZY,_hGreen,_hZero,hInjectiveL,_hKer,R,hRValue,hRInverse,hRBound,
    _hRFull⟩ := hEnergy
  run_tac liftM (recordBoundary "ACTUAL_CLOSED_RANGE_INVERSE_AND_ORIGINAL_EXTENSION_SELECTED")

  -- The indexed extension uses the reference column of B1361 on the same core.
  obtain ⟨χJ,_hχJ,_hχJSupp,_hχJBnd,hχJOff,_hχJPlat,hχJTime,hIndexData⟩ :=
    the_same_original_extended_reference_laplacian_obeys_global_energy_and_is_injective
      S hGeom hFlat hWeight hFrames hLift region r hOpen hDisjoint hRegion hTime
      A aRef aH hAReal hAWeighted Aactual hAc DA model
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY hCore
      Nref Qref hNref hQx hQy ζ hζ hPar hUnit
  obtain ⟨L₀J,_LbaseJ,_pertJ,gRJ,LJ,_hSmoothJ,_hLapJ,_hDecompJ,hReadJ,hLSplitJ,hColJ,_hReadDJ,
    hIndexDefs⟩ := hIndexData
  obtain ⟨_hPertJ,_hCmpJ,_hDXJ,_hDYJ,_hDLJ,_hDLYJ,_hQXJ,_hQYJ,_hFredJ,_hFredLJ,
    hRefData⟩ := hIndexDefs
  obtain ⟨gRef,LrefExt,hRefColumn,hRefOff,hRefTime,hRefSplit,_hDiffJ,hCmpJ,_hPathJ,
    hFredRef,hIndexJ,hRefEnergy⟩ := hRefData
  obtain ⟨_dRef,_Z,_hDRef,_hZ,_hForm,hInjectiveRef⟩ := hRefEnergy
  run_tac liftM (recordBoundary "ACTUAL_INDEX_AND_INJECTIVE_REFERENCE_EXTENSION_SELECTED")

  have hStepOff (q : P) (hq : q ∉ region false) : step false 2 q = 0 := by
    simp [step,hq]
  have hStepTime (z : cyl) (hz : off false z) (ht : 1 < z.2.val) :
      step false 2 (ASDGeometry.endPoint S.completion false z hz) =
        Real.smoothTransition (z.2.val-2) := by
    have hq := (hRegion false (ASDGeometry.endPoint S.completion false z hz)).2 ⟨z,hz,ht,rfl⟩
    simp [step,hq,hTime false z hz ht]
  have sameCut (χ : P → ℝ) (hOff : ∀ q ∉ region false, χ q = 0)
      (hProfile : ∀ (z : cyl) (hz : off false z), 1 < z.2.val →
        χ (ASDGeometry.endPoint S.completion false z hz) = Real.smoothTransition (z.2.val-2)) :
      (fun q : P => χ q • ζ q) = cR := by
    have hCut : χ = step false 2 := by
      funext q
      by_cases hq : q ∈ region false
      · obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).1 hq
        exact (hProfile z hz ht).trans (hStepTime z hz ht).symm
      · exact (hOff q hq).trans (hStepOff q hq).symm
    exact congrArg (fun χ' : P → ℝ => fun q : P => χ' q • ζ q) hCut
  have hcI := sameCut χI hχIOff hχITime
  have hcJ := sameCut χJ hχJOff hχJTime
  have hCartanI (c : ℝ) : ∀ᵐ p : P ∂μ, readY (gR c) p 0 = ΔA (c • cR) p 0 := by
    have h := hColI c
    change (∀ᵐ p : P ∂μ, readY (gR c) p 0 = ΔA (c • (fun q : P => χI q • ζ q)) p 0) at h
    rw [hcI] at h
    exact h
  have hCartanJ (c : ℝ) : ∀ᵐ p : P ∂μ, readY (gRJ c) p 0 = ΔA (c • cR) p 0 := by
    have h := hColJ c
    change (∀ᵐ p : P ∂μ, readY (gRJ c) p 0 = ΔA (c • (fun q : P => χJ q • ζ q)) p 0) at h
    rw [hcJ] at h
    exact h
  have hCartanRef (c : ℝ) : ∀ᵐ p : P ∂μ, readY (gRef c) p 0 = Δref (c • cR) p 0 := by
    have h := hRefColumn c
    change (∀ᵐ p : P ∂μ, readY (gRef c) p 0 = Δref (c • (fun q : P => χJ q • ζ q)) p 0) at h
    rw [hcJ] at h
    exact h
  have hSameOff (p : P) (hp : p ∉ region false) : Δref cR p 0 = 0 := by
    have h := hRefOff p hp
    change Δref (fun q : P => χJ q • ζ q) p 0 = 0 at h
    rwa [hcJ] at h
  have hSameTime (z : cyl) (hz : off false z) (ht : 1 < z.2.val) :
      let p := ASDGeometry.endPoint S.completion false z hz
      Δref cR p 0 = (-deriv (deriv Real.smoothTransition) (z.2.val-2)) • ζ p 0 := by
    let p := ASDGeometry.endPoint S.completion false z hz
    have h := hRefTime z hz ht
    change Δref (fun q : P => χJ q • ζ q) p 0 =
      (-deriv (deriv Real.smoothTransition) (z.2.val-2)) • ζ p 0 at h
    rw [hcJ] at h
    exact h
  run_tac liftM (recordBoundary "BOTH_ACTUAL_CARTAN_COLUMNS_EQUAL_THE_SAME_LITERAL_TIME_CUT")

  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let zeroJet (y : Y) : Lp Z 2 μ :=
    ASDDomains.zeroJet S.bundle S.adjoint S.atlas g μ Aref Dref 0 0 (encY y)
  let zeroRead (T : Tensor 0) := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T
  have hTargetRead (y : Y) : zeroRead (readY y) =ᵐ[μ] fun q => S.weight q • zeroJet y q :=
    hPhysY y
  have hWeightNZ (q : P) : S.weight q ≠ 0 := (hWeight.1.2.1 q).1.ne'
  have hTargetInj (y y' : Y) (he : ∀ᵐ q ∂μ, readY y q 0 = readY y' q 0) : y = y' := by
    have hZ : zeroJet y = zeroJet y' := by
      apply Lp.ext
      filter_upwards [he,hTargetRead y,hTargetRead y'] with q hq hy hy'
      have ht : readY y q = readY y' q := by
        apply ContinuousMultilinearMap.ext
        intro z
        rw [show z = 0 from Subsingleton.elim _ _]
        exact hq
      have hc : zeroRead (readY y) q = zeroRead (readY y') q := by
        apply PiLp.ext
        intro i
        change 1 * CovariantSobolev.metricFiberCoefficient ad b q
            (readY y q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 =
          1 * CovariantSobolev.metricFiberCoefficient ad b q
            (readY y' q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
        rw [ht]
      change zeroRead (readY y) q = S.weight q • zeroJet y q at hy
      change zeroRead (readY y') q = S.weight q • zeroJet y' q at hy'
      exact smul_right_injective Z (hWeightNZ q) (hy.symm.trans (hc.trans hy'))
    apply encY.injective
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have hi : i = 0 := by
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)
    subst i
    exact hZ
  have hCoreDense : DenseRange (ASDDomains.ofCore S.bundle S.adjoint S.atlas
      g μ Aref Dref 0 2 : Core2 → W 0 2) := by
    intro x
    rw [closure_subtype]
    let O : Core2 → W 0 2 := ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2
    let j := ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ Aref Dref 0 2
    have hImage : Subtype.val '' range O = range j := by
      ext p
      constructor
      · rintro ⟨y,⟨a,rfl⟩,hp⟩
        exact ⟨a,hp⟩
      · rintro ⟨a,rfl⟩
        exact ⟨O a,⟨a,rfl⟩,rfl⟩
    rw [hImage]
    exact x.property
  have hDense : DenseRange liftCore :=
    encX.symm.surjective.denseRange.comp hCoreDense encX.symm.continuous
  have hCoreReadI (a : Core2) :
      ∀ᵐ p : P ∂μ, readY (L₀ (liftCore a)) p 0 = ΔA (physicalCore a) p 0 := by
    have hSm : CovariantSobolev.SmoothTensor ad (readX (liftCore a)) :=
      (hCore a).1.symm ▸ (hCore a).2
    filter_upwards [hReadI (liftCore a) hSm] with p h
    exact h.2.2.trans (congrArg (fun T : Tensor 0 => ΔA T p 0) (hCore a).1)
  have hSameBase : L₀J = L₀ := by
    apply ContinuousLinearMap.ext
    apply congrFun (hDense.equalizer L₀J.continuous L₀.continuous ?_)
    funext a
    have hSm : CovariantSobolev.SmoothTensor ad (readX (liftCore a)) :=
      (hCore a).1.symm ▸ (hCore a).2
    apply hTargetInj
    filter_upwards [hReadJ (liftCore a) hSm,hReadI (liftCore a) hSm] with p hj hi
    exact hj.2.2.trans hi.2.2.symm
  have hSameColumn : gRJ = gR := by
    apply ContinuousLinearMap.ext
    intro c
    apply hTargetInj
    filter_upwards [hCartanJ c,hCartanI c] with p hj hi
    exact hj.trans hi.symm
  have hSameExtension : LJ = L := by
    ext1 x
    rw [hLSplitJ x,hLSplit x,hSameBase,hSameColumn]
  have hCompact : IsCompactOperator (L - LrefExt : D →L[ℝ] Y) := by
    rw [← hSameExtension]
    exact hCmpJ
  have hIndex : L.index = LrefExt.index := by
    rw [← hSameExtension]
    exact hIndexJ
  run_tac liftM (recordBoundary "SAME_DENSE_CORE_COLUMN_AND_EXTENDED_OPERATOR_IDENTIFIED")

  obtain ⟨hSmooth,_hJetOff,hGradLp,_hGradTop,_hGradMaps⟩ :=
    the_same_reference_extended_scalar_graph_supplies_its_native_covariant_gradient
      S hGeom hFlat hWeight hFrames hLift region r hOpen hDisjoint hRegion hTime
      X encX readX hPhysX hLinearX ζ hζ hPar hUnit (step false 2) hStepOff hStepTime
  obtain ⟨hUnitBound,hTop,_hWeighted,_hZerothMaps⟩ :=
    the_same_reference_domain_has_its_physical_and_energy_weighted_zeroth_reads
      S hGeom hFlat hWeight hFrames hLift region r hOpen hDisjoint hRegion hTime
      X encX readX hPhysX hLinearX ζ hζ hPar hUnit (step false 2) hStepOff hStepTime
  have hZeroTop : MemLp (zero cR) ∞ μ := by
    change MemLp (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) cR 0) ∞ μ
    rw [original_zero_weighted_jet_eq_weighted_tensor S.bundle S.adjoint g Aref Dref cR]
    exact hTop
  exact ⟨L₀,gR,gRef,L,LrefExt,hSmooth,hUnitBound,hZeroTop,hGradLp,hCoreReadI,hCartanI,hCartanRef,
    hSameOff,hSameTime,hLSplit,hRefSplit,hCompact,hFredL,hFredRef,hIndex,hInjectiveL,hInjectiveRef,
    R,hRValue,hRInverse,hRBound⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDClosedRangeInverseHasTheSameActualIndexedReferenceExtension
