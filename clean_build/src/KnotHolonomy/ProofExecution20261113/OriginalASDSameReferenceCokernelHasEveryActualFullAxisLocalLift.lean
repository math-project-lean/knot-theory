import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelHasItsActualFullAxisDistribution
import KnotHolonomy.ProofExecution20261113.OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredCoverCokernelHasItsPhysicalSmoothLocalLift
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelSuppliesItsActualNormalizedGreenTests

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasEveryActualFullAxisLocalLift

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1401:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d454d64a5224_B1401_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


private theorem inverse_square_scalar_read {A : Type*} [AddCommGroup A] [Module ℝ A]
    (r : ℝ) (hr : r ≠ 0) (a : A) : r⁻¹ • a = r • ((r^2)⁻¹ • a) := by
  rw [smul_smul, show r * (r^2)⁻¹ = r⁻¹ by field_simp]

set_option linter.style.haveILetI false in
theorem the_same_measured_reference_cokernel_supplies_every_original_uniformizing_local_lift :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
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
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  let μ := S.measure;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (s : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k s;
  ∀ (Y : Submodule ℝ (Jet 0)), (Y : Set (Jet 0)) = Native 0 →
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let Z := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 0;
  let coef := fun (T : Tensor) (p : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
      ad g p ASDDomains.coefficientBasis (T p) : Z);
  let φ := S.weight;
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  let Δref := scalarNativeDeltaCore E J g Aref Dref;
  let Nnative := fun (T : Tensor) (p : P) => (φ p)⁻¹ •
    Δref (fun q => φ q • T q) p 0;
  ∀ (a₀ : P) (readY : Y → Tensor) (y : Y),
    (fun p : P => coef (readY y) p) =ᵐ[μ] (fun p => φ p • zeroY y p) →
    let u₀ := fun p : P => (φ p)⁻¹ • readY y p;
    let v₀ := fun p : P => ((φ p)^2)⁻¹ • readY y p;
    (∀ a : Core 2,
      Integrable (fun p : P => inner ℝ (u₀ p 0) (Nnative a.val.val p)) μ ∧
      (∫ p : P, inner ℝ (u₀ p 0) (Nnative a.val.val p) ∂μ) = 0) →
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let V := Model 4;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z;
      let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
      let vol := (volume : Measure V);
      let mZ := (vol.comap (Subtype.val : Z → V)).withDensity
        (fun z => ENNReal.ofReal (ρ z.val));
      let raw := ASDAdjoint.localLift E C (fun p => v₀ p 0);
      Measure.IsOpenPosMeasure mZ ∧ Measure.QuasiMeasurePreserving pc mZ μ ∧
      (∀ x ∈ U, ∃ (W : Set V) (lift : V → ad),
        IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ lift W ∧
        lift =ᵐ[vol.restrict W] raw) ∧
      (∀ k : ℤ,
        MapsTo (ASDAdjoint.deckCoordinates ν k) U U ∧
        MeasurePreserving (ASDAdjoint.deckCoordinates ν k) (vol.restrict U) (vol.restrict U) ∧
        (fun x : V => raw (ASDAdjoint.deckCoordinates ν k x)) =ᵐ[vol.restrict U]
          (fun x => C.isotropy k (raw x))) := by
  classical
  intro K disk ν omega S G P V M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad hGeom hReg Adj Tan AdjMap TanMap adjPreferred tanFixed hAdj hTan
    μ Core Native Jet coreJet Y hY Tensor Coeff coef φ zeroY Δref Nnative a₀ readY y hRead u₀ v₀ hGreen
    s C Vc U Z pc ρ vol mZ raw
  obtain ⟨_,hWeightSmooth,hWeightPositive,hLift⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hReg
  have hPos (p : P) : 0 < S.weight p := (hWeightPositive p).1
  obtain ⟨w,hwDiff,hwRead,_,hwPos,_,_⟩ := hLift s
  obtain ⟨_,_,_,Gamma,iGamma,hActual,hFromDeck,hCenter,hFree,_⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  letI : Fintype Gamma := iGamma
  have hGamma (h : Gamma) : MapsTo (h.val.1 : Vc → Vc) U U := (hCenter h).2
  have hReciprocal (p : P) : u₀ p 0 = S.weight p • v₀ p 0 := by
    change (φ p)⁻¹ • (readY y p 0) = φ p • ((φ p)^2)⁻¹ • (readY y p 0)
    exact inverse_square_scalar_read (φ p) (hPos p).ne' (readY y p 0)
  obtain ⟨hOpenPos,hPres,hQuasi,hDeck,hNeighborhood,hReciprocalRead⟩ :=
    OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs.the_same_actual_cone_cover_preserves_the_native_measure_and_reciprocal_deck_read
      S hGeom s Gamma hActual hFromDeck a₀
  obtain ⟨hRawDeck,hReadWeight⟩ := hReciprocalRead v₀ u₀ w hReciprocal hwRead hwPos
  run_tac liftM (recordBoundary "ACTUAL_WEIGHT_DECK_AND_NATIVE_MEASURE")
  obtain ⟨gc,B,_,_,hGram,hGramPos,hLower,hZero,hOperator⟩ :=
    OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients.the_actual_normalized_reference_scalar_laplacian_has_its_same_full_cover_principal_and_lower_fields
      S hGeom hWeightSmooth s w hwDiff hwPos hwRead
  let d : Fin 4 → Vc := fun i => EuclideanSpace.single i (1 : ℝ)
  let Mat := Matrix (Fin 4) (Fin 4) ℝ
  let EndA := ad →L[ℝ] ad
  let gram (x : Vc) : Mat := fun i j =>
    gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d j))
  let Γ (i j k : Fin 4) (x : Vc) := (originalCoverChristoffelLinear gc x (d i) (d j)).ofLp k
  let I := ContinuousLinearMap.id ℝ ad
  let Bφ (i : Fin 4) (x : Vc) := B x (d i) + ((w x)⁻¹ * fderiv ℝ w x (d i)) • I
  let lower (k : Fin 4) (x : Vc) : EndA :=
    -∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
      (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I)
  let zero (x : Vc) : EndA :=
    -∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
      (fderiv ℝ (Bφ j) x (d i) + (Bφ i x).comp (Bφ j x) -
        ∑ k : Fin 4, (Γ i j k x) • Bφ k x)
  let Pcover (θ : Vc → ad) (x : Vc) : ad :=
    -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
      fderiv ℝ (fun z => fderiv ℝ θ z (d j)) x (d i)) +
      (∑ i : Fin 4, lower i x (fderiv ℝ θ x (d i))) + zero x (θ x)
  change ContDiffOn ℝ ∞ gram U at hGram
  change (∀ x ∈ U, Matrix.PosDef (gram x)) at hGramPos
  change (∀ i, ContDiffOn ℝ ∞ (lower i) U) at hLower
  change ContDiffOn ℝ ∞ zero U at hZero
  have hNativeRead (T : Tensor) (θ : Vc → ad) (hT : CovariantSobolev.SmoothTensor ad T)
      (hθ : ContDiffOn ℝ ∞ θ U)
      (hθRead : ∀ z : Z, θ z.val = C.fiberIsometry z (T (pc z) 0)) (z : Z) :
      Pcover θ z.val = C.fiberIsometry z (Nnative T (pc z)) :=
    (hOperator T θ hT hθ hθRead z).symm
  have hWeak :=
    (OriginalASDReferenceCokernelHasItsActualFullAxisDistribution.the_same_native_reference_dual_solves_the_reciprocal_weak_equation_on_every_full_cover
      S hGeom s hAdj hTan hWeightSmooth hPos Gamma hGamma hActual hFromDeck hFree
      gram lower zero hGram hGramPos hLower hZero hNativeRead).2 a₀
  have hν : 0 < ν := hGeom.metric.1
  obtain ⟨hρDiff,hρPos,_,_⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  run_tac liftM (recordBoundary "LITERAL_GRAM_LOWER_ZERO_AND_FULL_AXIS_DISTRIBUTION")
  refine ⟨hOpenPos,hQuasi,?_,?_⟩
  · intro x hx
    obtain ⟨W,hW,hxW,hCompact,hSub,hWDeck,hImage⟩ := hNeighborhood x hx
    let phys := (vol.restrict W).withDensity (fun x => ENNReal.ofReal (ρ x))
    obtain ⟨uG,huGRead,_,_,hZeroTests⟩ :=
      hWeak W hW hCompact hSub hWDeck hImage Y hY readY y hRead hGreen
    have hRawAE : raw =ᵐ[phys] (fun z : Vc => (w z)⁻¹ • uG z) :=
      hReadWeight W hW hCompact hSub hWDeck uG huGRead
    have hZeroIntegral (f : Vc → ad) (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f)
        (hfW : tsupport f ⊆ W) :
        (∫ z : Vc, inner ℝ (uG z) (Pcover f z) ∂phys) = 0 :=
      (hZeroTests f ⟨hf,hfs,hfW⟩).2
    have hWU : W ⊆ U := subset_closure.trans hSub
    obtain ⟨O,lift,hO,hxO,_,hOW,hLiftSmooth,hFlatAE,_⟩ :=
      OriginalASDMeasuredCoverCokernelHasItsPhysicalSmoothLocalLift.the_same_measured_elliptic_cover_value_has_its_native_smooth_reciprocal_local_representative
        W x hW hxW gram lower zero ρ w (hGram.mono hWU) (fun z hz => hGramPos z (hWU hz))
        (fun i => (hLower i).mono hWU) (hZero.mono hWU)
        hρDiff.contDiffOn (fun z _ => hρPos z) (hwDiff.mono hWU) (fun z hz => hwPos z (hWU hz))
        uG hZeroIntegral raw hRawAE
    exact ⟨O,lift,hO,hxO,subset_closure.trans (hOW.trans hWU),hLiftSmooth,hFlatAE⟩
  · intro k
    refine ⟨(hDeck k).1,(hDeck k).2,?_⟩
    filter_upwards [ae_restrict_mem (μ := vol) C.uniformizing_open.measurableSet] with z hz
    exact hRawDeck k hz

run_cmd recordBoundary "ACTUAL_SMOOTH_LOCAL_LIFTS_AND_ORIGINAL_AE_DECK_VALUES"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasEveryActualFullAxisLocalLift
