import KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeLeftReturnIsItsActualPhysicalCutoffSquare
import KnotHolonomy.ProofExecution20261113.OriginalASDLeftPhysicalScalarGraphHasTheSameCompactPeriodicComparison
import KnotHolonomy.ProofExecution20261113.OriginalASDRightPhysicalScalarBodyHasItsActualCompactDefect
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSquarePartitionAssemblesTheSameNativeParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeReadAndHaarRestoreAgreeInAllTwentyOneSlots

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped InnerProductSpace _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameBodyInverseHasBothNativeCompactDefects

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1203:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b3eec9f0e0a1_B1203_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem left_cutoff_defect {X Y H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : H →L[ℝ] X) (N₀ : X →L[ℝ] Y) (IY : Y →L[ℝ] H)
    (M Inv Pper : H →L[ℝ] H) (In W : X →L[ℝ] H) (CutX : X →L[ℝ] X)
    (hReturn : R.comp In = CutX)
    (hGraph : Pper.comp In = M.comp (IY.comp N₀) + W)
    (hW : IsCompactOperator W) :
    let KL := ContinuousLinearMap.id ℝ H - Inv.comp Pper
    IsCompactOperator KL →
    let B := R.comp (Inv.comp (M.comp IY))
    let KX := R.comp (KL.comp In + Inv.comp W)
    CutX - B.comp N₀ = KX ∧ IsCompactOperator KX := by
  intro KL hKL B KX
  refine ⟨?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    have hx : R (In x) = CutX x := DFunLike.congr_fun hReturn x
    have hPx : Pper (In x) = M (IY (N₀ x)) + W x := DFunLike.congr_fun hGraph x
    change CutX x - R (Inv (M (IY (N₀ x)))) = R ((In x - Inv (Pper (In x))) + Inv (W x))
    rw [← hx,hPx,Inv.map_add,sub_add_eq_sub_sub,sub_add_cancel,R.map_sub]
  · have hLead : IsCompactOperator (KL.comp In) := hKL.comp_clm In
    have hCorrection : IsCompactOperator (Inv.comp W) := hW.clm_comp Inv
    exact (hLead.add hCorrection).clm_comp R

run_cmd recordBoundary "ACTUAL_LEFT_DEFECT_PLUS_COMPARISON_AND_COMPACTNESS_CHECKED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem same_body_return_has_both_literal_compact_defects_on_the_original_native_spaces :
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
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  ∀ hGeom : S.GeometryConditions,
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
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0;
    ∀ Q : Set (Model 4), IsCompact Q → Q ⊆ U →
    let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ad;
    let muQ := (volume : Measure (Model 4)).restrict Q;
    let L := MeasureTheory.Lp Fc 2 muQ;
    let Jnative := ASDDomains.JetSpace μ 0 0;
    let Ynative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
    let covered : Set P := Subtype.val ⁻¹' (ASDGeometry.uniformizingMap G ν C.chart '' Q);
    let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0;
    let lift := fun (a : Core) (θ : Model 4 → Fc) =>
      ContDiffOn ℝ ∞ θ U ∧ ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
        (v : Fin 0 → Model 4), θ z.val v = C.fiberIsometry z
          (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)));
    ∀ (Y : Submodule ℝ Jnative), (Y : Set Jnative) = Ynative →
    ∀ (read : Y →L[ℝ] L),
      (∀ (a : Core) (y : Y), y.val = coreJet a →
        ∀ θ : Model 4 → Fc, lift a θ → (fun z => read y z) =ᵐ[muQ] θ) →
    ∀ (Gamma : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
      (∀ h : Gamma, MapsTo (h.val.1 : Model 4 → Model 4) Q Q) →
      (∀ h : Gamma, MeasurePreserving (h.val.1.symm : Model 4 → Model 4) muQ muQ) →
      (∀ k : ℤ, ∃ h : Gamma,
        (∀ z : Model 4, h.val.1 z = ASDAdjoint.deckCoordinates ν k z) ∧
        (∀ v : ad, h.val.2 v = C.isotropy k v)) →
      (∀ h : Gamma, ∃ j : ℤ,
        (∀ z : Model 4, h.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
        (∀ v : ad, h.val.2 v = C.isotropy j v)) →
      (∀ (y : Y) (h : Gamma),
        (fun z : Model 4 => fullCoverTensorDeckValue 0 h.val (read y (h.val.1.symm z))) =ᵐ[muQ]
          (fun z : Model 4 => read y z)) →
    ∀ (χ η : Model 4 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
      (∀ (k : ℤ) (z : Model 4), χ (ASDAdjoint.deckCoordinates ν k z) = χ z) →
      ContDiff ℝ ∞ η → tsupport η ⊆ Q → Set.EqOn η (fun _ => 1) (tsupport χ) →
      let avg := fun (θ : Model 4 → Fc) => fullCoverTensorDeckAverage 0 Gamma θ;
      let localized := fun (θ : Model 4 → Fc) => avg (fun z => η z • θ z);
      let supported := fun (y : Y) => (fun p : P => y.val 0 p) =ᵐ[μ.restrict coveredᶜ] 0;
      ∀ (Ret : L →L[ℝ] Y),
        (∀ f : L, supported (Ret f)) →
        (∀ f : L, (fun z => read (Ret f) z) =ᵐ[muQ] localized (fun z => f z)) →
        (∀ (f : L) (θ : Model 4 → Fc), ContDiff ℝ ∞ θ →
          (fun z => f z) =ᵐ[muQ] θ →
          ∃ a : Core, a.val.val = actualOriginalCoverTensorDescend S hGeom s 0 (localized θ) ∧
            (Ret f).val = coreJet a) →
        (∀ y : Y, supported y → read y = 0 → y = 0) →
      let XJet := ASDDomains.JetSpace μ 0 2;
      let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
      let CoreX := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      let coreJetX := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
      let liftX := fun (a : CoreX) (θ : Model 4 → Fc) =>
        ContDiffOn ℝ ∞ θ U ∧ ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
          (v : Fin 0 → Model 4), θ z.val v = C.fiberIsometry z
            (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
              (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)));
      ∀ (X : Submodule ℝ XJet), (X : Set XJet) = Xnative →
      let V := Model 4;
      let Ctor := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension);
      letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
      let Tor := UnitAddTorus (Fin 4);
      let muT := (volume : Measure Tor);
      let H := Lp Ctor 2 muT;
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let physRead := fun z : Tor => (WithLp.toLp 2 ((2 * Real.pi) •
        (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : V);
      let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi};
      ∀ (ads : Ctor ≃ₗᵢ[ℝ] ad) (x0 : V) (Laff : V ≃L[ℝ] V),
        let coord := fun x : V => x0 + Laff x;
        let jac := |LinearMap.det Laff.toLinearEquiv.toLinearMap|;
        0 < jac → Measure.map coord (volume : Measure V) = ENNReal.ofReal jac⁻¹ • volume →
        Q ⊆ coord '' box →
        let chart := coord ∘ physRead;
        let chartInv := fun x : V => fun i : Fin 4 =>
          ((((Laff.symm (x - x0)).ofLp i / (2 * Real.pi)) : ℝ) : UnitAddCircle);
        let region := chart ⁻¹' Q;
        let enc := fun (v : Ctor) => ContinuousMultilinearMap.uncurry0 ℝ V (ads v);
        let eval0 := fun (f : L) (z : V) => f z (0 : Fin 0 → V);
        let κ := χ ∘ coord;
        let dκ := fun i z => fderiv ℝ κ z (dir i);
        let ddκ := fun i j z => fderiv ℝ (dκ j) z (dir i);
        ∀ (R : H →L[ℝ] X) (N0 : X →L[ℝ] Y) (IY : Y →L[ℝ] H),
          (∀ y : Y, (fun z : Tor => IY y z) =ᵐ[muT]
            region.indicator (fun z => ads.symm (eval0 (read y) (chart z)))) →
          (∀ f : H, supported (N0 (R f))) →
        ∀ (J0 : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
        ∀ (a : Fin 4 → Fin 4 → V → ℝ) (b : Fin 4 → V → Ctor →L[ℝ] Ctor)
          (c : V → Ctor →L[ℝ] Ctor),
        ∀ (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H) (Cu : H →L[ℝ] H),
          (∀ (f : H) i j, (fun z : Tor => Au i j f z) =ᵐ[muT] fun z => a i j (physRead z) • f z) →
          (∀ (f : H) i, (fun z : Tor => Bu i f z) =ᵐ[muT] fun z => b i (physRead z) (f z)) →
          (∀ f : H, (fun z : Tor => Cu f z) =ᵐ[muT] fun z => c (physRead z) (f z)) →
          let Pper := -(∑ i : Fin 4, T i i) +
            (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
            (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J0;
        ∀ (M Scut Inv : H →L[ℝ] H) (M1 : Fin 4 → H →L[ℝ] H) (M2 : Fin 4 → Fin 4 → H →L[ℝ] H),
          (∀ f : H, (fun z : Tor => M f z) =ᵐ[muT] fun z => χ (chart z) • f z) →
          (∀ (f : H) i, (fun z : Tor => M1 i f z) =ᵐ[muT] fun z => dκ i (physRead z) • f z) →
          (∀ (f : H) i j, (fun z : Tor => M2 i j f z) =ᵐ[muT] fun z => ddκ i j (physRead z) • f z) →
          J0.comp Scut = M.comp J0 →
          (∀ i, (D i).comp Scut = M.comp (D i) + (M1 i).comp J0) →
          (∀ i j, (T i j).comp Scut = M.comp (T i j) +
            ((M1 i).comp (D j) + (M1 j).comp (D i) + (M2 i j).comp J0)) →
          (∀ f : H, (fun x : V => read (N0 (R f)) x) =ᵐ[muQ]
            avg (fun x : V => enc (Pper (Scut f) (chartInv x)))) →
          let B := R.comp (Inv.comp (M.comp IY));
          let ER := M.comp M - Pper.comp (Scut.comp (Inv.comp M));
          IsCompactOperator ER →
          let square := fun (θ : V → Fc) (z : V) =>
            @ite Fc (z ∈ U) (Classical.propDecidable _) ((χ z)^2 • θ z) 0;
          ∀ (In : X →L[ℝ] H) (CutX : X →L[ℝ] X) (W : X →L[ℝ] H),
            R.comp In = CutX →
            (∀ (a : CoreX) (x : X), x.val = coreJetX a →
              ∀ θ : V → Fc, liftX a θ →
                ∃ aχ : CoreX, aχ.val.val = actualOriginalCoverTensorDescend S hGeom s 0 (square θ) ∧
                  (CutX x).val = coreJetX aχ) →
            Pper.comp In = M.comp (IY.comp N0) + W →
            IsCompactOperator W →
            let KL := ContinuousLinearMap.id ℝ H - Inv.comp Pper;
            IsCompactOperator KL →
            let KX := R.comp (KL.comp In + Inv.comp W);
            ∃ (CutY KY : Y →L[ℝ] Y),
              CutX - B.comp N0 = KX ∧ IsCompactOperator KX ∧
            CutY - N0.comp B = KY ∧ IsCompactOperator KY ∧
            (∀ y : Y, supported (CutY y) ∧
              (fun z : V => read (CutY y) z) =ᵐ[muQ] (fun z => (χ z)^2 • read y z)) ∧
            ∀ (a : Core) (y : Y), y.val = coreJet a →
              ∀ θ : V → Fc, lift a θ →
                ∃ aχ : Core, aχ.val.val = actualOriginalCoverTensorDescend S hGeom s 0 (square θ) ∧
                  (CutY y).val = coreJet aχ
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  intro E J g Aref Dref ad μ hGeom Adj Tan AdjMap TanMap hAdj hTan s C U Core
    Q hQ hQU Fc muQ L Jnative Ynative covered coreJet lift Y hY read hCoreRead
    Gamma instGamma hDeck hMPdeck hDeckExact hDeckBack hInvariant χ η hχ hχQ hχDeck hη hηQ hηOne
    avg localized supported Ret hRetSupp hRetRead hRetCore hRetInject
    XJet Xnative CoreX coreJetX liftX X hX
    V Ctor Tor muT H dir physRead box ads x0 Laff coord jac hjac hvol hBox
    chart chartInv region enc eval0 κ dκ ddκ R N0 IY hIY hN0Supp
    J0 D T aCoef bCoef cCoef Au Bu Cu hAu hBu hCu Pper
    M Scut Inv M1 M2 hM hM1 hM2 hCut0 hCut1 hCut2 hNative B ER hER square
    In CutX W hReturn hCutXCore hGraph hW KL hKL KX
  run_tac liftM (recordBoundary "ORIGINAL_BODY_TELESCOPE_OPENED")
  have hLeft : CutX - B.comp N0 = KX ∧ IsCompactOperator KX :=
    left_cutoff_defect R N0 IY M Inv Pper In W CutX hReturn hGraph hW hKL
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_LEFT_DEFECT_ATTACHED")
  have hRightGeometry :=
    @OriginalASDRightPhysicalScalarBodyHasItsActualCompactDefect.same_native_scalar_right_composition_has_its_actual_physical_square_and_compact_defect.{u}
      K disk ν omega S hGeom hAdj hTan s Q hQ hQU
  have hRightCore := hRightGeometry Y hY read hCoreRead
  have hRightDeck := @hRightCore Gamma instGamma hDeck hMPdeck hDeckExact hDeckBack hInvariant
  run_tac liftM (recordBoundary "PUBLISHED_RIGHT_NATIVE_CORE_AND_DECK_INPUTS_ATTACHED")
  have hRightReturn := hRightDeck χ η hχ hχQ hχDeck hη hηQ hηOne Ret hRetSupp hRetRead hRetCore hRetInject
  have hRightMaps := hRightReturn X hX ads x0 Laff hjac hvol hBox R N0 IY hIY hN0Supp
  run_tac liftM (recordBoundary "PUBLISHED_RIGHT_SAME_RETURN_AND_AFFINE_INPUTS_ATTACHED")
  have hRightPeriodic := hRightMaps J0 D T aCoef bCoef cCoef Au Bu Cu hAu hBu hCu
  obtain ⟨CutY,KY,hRight,hKY,hRightRead,hRightCoreValue⟩ :=
    hRightPeriodic M Scut Inv M1 M2 hM hM1 hM2 hCut0 hCut1 hCut2 hNative hER
  run_tac liftM (recordBoundary "PUBLISHED_RIGHT_SAME_PERIODIC_COEFFICIENTS_AND_VALUES_ATTACHED")
  exact ⟨CutY,KY,hLeft.1,hLeft.2,hRight,hKY,hRightRead,hRightCoreValue⟩

run_cmd recordBoundary "SAME_BODY_MAP_WITH_BOTH_ORIGINAL_NATIVE_COMPACT_DEFECTS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameBodyInverseHasBothNativeCompactDefects
