import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarKernelHasZeroActualCovariantEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakParallelGraphHasItsActualLocalNormLimits
import KnotHolonomy.ProofExecution20261113.OriginalFourBallL1GradientLimitIsTheActualConstantMean
import KnotHolonomy.ProofExecution20261113.OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedComplementPreservesNativeCoreConnectedness
import KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarVanishesFromItsActualLocalConstantNorms

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDClosedExtendedScalarLaplacianHasTrivialActualKernel

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1093:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8bae5b4b2686_B1093_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


/-- Equality on the actual product of the dense smooth core and the Cartan
coordinate determines a continuous map on the completed domain. -/
private theorem continuous_linear_maps_agree_on_core_product
    {Core X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (lift : Core → X) (hlift : DenseRange lift)
    (F G : WithLp 2 (X × ℝ) →L[ℝ] Y)
    (h : ∀ (t : Core) (c : ℝ), F (WithLp.toLp 2 (lift t,c)) = G (WithLp.toLp 2 (lift t,c))) :
    F = G := by
  let project := Prod.map lift (id : ℝ → ℝ)
  have hp : DenseRange project := hlift.prodMap Function.surjective_id.denseRange
  let equiv := WithLp.homeomorphProd 2 X ℝ
  have hd : DenseRange (equiv.symm ∘ project) :=
    equiv.symm.surjective.denseRange.comp hp equiv.symm.continuous
  apply ContinuousLinearMap.ext
  intro x
  exact congrFun (hd.equalizer F.continuous G.continuous (funext fun tc => h tc.1 tc.2)) x

/-- Transfer an almost-everywhere chart identity on the actual coordinate
ball to its physical open inverse image, with the original metric volume. -/
private theorem pull_ball_ae_const_to_actual_volume
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (f : P → ℝ) (a : P) (r c : ℝ),
        0 < r →
        let e := extChartAt (𝓡 4) a
        let B := Metric.ball (e a) r
        B ⊆ e.target →
        (∀ᵐ z ∂((volume : Measure (Model 4)).restrict B), f (e.symm z) = c) →
        ∃ U : Set P, IsOpen U ∧ a ∈ U ∧ ∀ᵐ q ∂(μ.restrict U), f q = c := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro P
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro g μ hVolume f a r c hr e B hB hAE
  let m : Measure (Model 4) := volume
  let U := e.source ∩ e ⁻¹' B
  let ρ := fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z)
  have hSource : IsOpen e.source := isOpen_extChartAt_source a
  have hBOpen : IsOpen B := Metric.isOpen_ball
  have hU : IsOpen U :=
    (continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage hSource hBOpen
  have ha : a ∈ U := ⟨mem_extChartAt_source a, Metric.mem_ball_self hr⟩
  refine ⟨U,hU,ha,?_⟩
  have hChart : AEMeasurable e (μ.restrict e.source) :=
    MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) a μ
  have hChartU : AEMeasurable e (μ.restrict U) := hChart.mono_ac
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono Set.inter_subset_left le_rfl))
  have hRestr : (μ.restrict e.source).restrict (e ⁻¹' B) = μ.restrict U := by
    rw [Measure.restrict_restrict' hSource.measurableSet, Set.inter_comm]
  have hMap : Measure.map e (μ.restrict e.source) = (m.restrict e.target).withDensity ρ :=
    AdjointCoordinateDensity.metricVolume_map_density (G := G) g a μ hVolume
  have hExact : Measure.map e (μ.restrict U) = (m.restrict B).withDensity ρ := by
    rw [← hRestr, ← Measure.restrict_map_of_aemeasurable hChart hBOpen.measurableSet, hMap,
      restrict_withDensity hBOpen.measurableSet, Measure.restrict_restrict_of_subset hB]
  have hAE' : ∀ᵐ z ∂Measure.map e (μ.restrict U), f (e.symm z) = c := by
    rw [hExact]
    exact (withDensity_absolutelyContinuous _ _).ae_le hAE
  have hPull : ∀ᵐ q ∂(μ.restrict U), f (e.symm (e q)) = c :=
    ae_of_ae_map hChartU hAE'
  filter_upwards [hPull, ae_restrict_mem (μ := μ) hU.measurableSet] with q hq hqU
  rwa [e.left_inv hqU.1] at hq

run_cmd recordBoundary "DENSE_CORE_PRODUCT_AND_ACTUAL_CHART_AE_TRANSPORT"

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_original_extended_scalar_laplacian_is_injective :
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
          (∀ (x : D) (T : Tensor 0),
            Phys 0 2 S.weight (encX (WithLp.ofLp x).1) T →
            CovariantSobolev.SmoothTensor Adj T →
            ∀ᵐ q ∂μ, readY (L x) q 0 = ΔA (T + (WithLp.ofLp x).2 • cR) q 0) ∧
          let rA := ASDDomains.coefficientDimension;
          let GradF := EuclideanSpace ℝ (Fin (4 * rA));
          let Mid := Lp GradF 2 μ;
          let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2;
          let J := fun z : Tensor 0 => CovariantSobolev.weightedJet Adj g DA.val b (fun _ => 1) z (1 : ℕ);
          let grad := fun (z : Tensor 0) (q : P) => KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalScalarGradientCoefficientIsometry rA (J z q);
          let liftCore := fun (a : Core) => encX.symm
            (ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2 a);
          ∃ (dX : X →L[ℝ] Mid) (dR : ℝ →L[ℝ] Mid) (dA : D →L[ℝ] Mid),
            (∀ x : D, dA x = dX (WithLp.ofLp x).1 + dR (WithLp.ofLp x).2) ∧
            (∀ t : Core, (fun q : P => dX (liftCore t) q) =ᵐ[μ]
              grad (fun q => S.weight q • t.val.val q)) ∧
            (∀ c : ℝ, (fun q : P => dR c q) =ᵐ[μ] grad (c • cR)) ∧
            (∀ (t : Core) (c : ℝ), (fun q : P => dA (WithLp.toLp 2 (liftCore t,c)) q) =ᵐ[μ]
              grad ((fun q => S.weight q • t.val.val q) + c • cR)) ∧
            let ambient := fun q : P => (q.val : Completion.Ambient disk);
            let ZF := EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin rA);
            let ZL := Lp ZF 2 μ;
            let iso := originalScalarGradientCoefficientIsometry rA;
            let zero := fun (T : Tensor 0) => CovariantWeakSobolev.weightedTensor Adj g b (fun _ => 1) T;
            ∃ ZY : Y → ZL,
              Continuous ZY ∧ (∀ y : Y, (fun q : P => ZY y q) =ᵐ[μ] zero (readY y)) ∧
              (∀ χA : Completion.Ambient disk → ℝ,
                ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χA → HasCompactSupport χA →
                let χ := fun p : P => χA (ambient p);
                let μK := μ.restrict (ambient ⁻¹' tsupport χA);
                (∀ p : P, 0 ≤ χ p ∧ χ p ≤ 1) →
                (∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin 4) (p : P),
                  |mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame g p i)| ≤ C) →
                MemLp (zero cR) 2 μK →
                let cut := fun (T : Tensor 0) (p : P) => iso (WithLp.toLp 2
                  (fun i : CovariantSobolev.JetIndex (n := 4) (r := rA) 0 1 =>
                    mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame g p (i.1 ⟨0, by decide⟩)) * zero T p (0,i.2)));
                ∃ (Zχ : D → ZL) (Mχ : D → Mid),
                  Continuous Zχ ∧ Continuous Mχ ∧
                  (∀ x : D, (fun p : P => Zχ x p) =ᵐ[μ] (fun p : P => (χ p)^2 • zero (readD x) p)) ∧
                  (∀ x : D, (fun p : P => Mχ x p) =ᵐ[μ] (fun p : P =>
                    (χ p)^2 • dA x p + (2 * χ p) • cut (readD x) p)) ∧
                  ∀ x : D, inner ℝ (ZY (L x)) (Zχ x) = inner ℝ (dA x) (Mχ x)) ∧
              (∀ x : D, L x = 0 → dA x = 0) ∧
              Function.Injective L := by
  classical
  intro K disk ν omega S hGeom hFlat hW P
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames hLift
    W Tensor Phys cyl off g ad region r hOpen hDisj hRegion hTime hTimeMeas
    A aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model
    X Y _ _ _ _ _ _ encX encY readX readY hPhysX hPhysY hLinearX hLinearY
    Δref ΔA ζ hζ hPar hUnit μ b D


  let E := S.bundle
  let Eadj := S.adjoint
  have hBlowup : PreconnectedSpace (GlobalBlowup disk) :=
    (OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell.same_actual_global_blowup_is_connected_over_the_same_shell disk).2.2.2.2
  have hConn : PreconnectedSpace P :=
    (OriginalASDCompletedComplementPreservesNativeCoreConnectedness.same_native_completion_and_deleted_axis_are_preconnected_from_the_actual_core S hBlowup).2.2.2
  obtain ⟨χR,hχR,hχSupp,hχBound,hχOff,hχPlateau,hχTime,hOriginal⟩ :=
    OriginalASDCompletedScalarKernelHasZeroActualCovariantEnergy.same_original_completed_scalar_laplacian_kernel_has_zero_gradient
      S hGeom hFlat hW hFrames hLift region r hOpen hDisj hRegion hTime hTimeMeas
      A aRef aH hAReal hAWeighted Aactual hAc DA model
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY ζ hζ hPar hUnit
  refine ⟨χR,hχR,hχSupp,hχBound,hχOff,hχPlateau,hχTime,?_⟩
  intro cR readD
  obtain ⟨L₀,Lref,Pert,gR,L,hcR,hLapInt,hDecomp,hReadX,hL,hgR,hReadD,hReadAll,hGrad⟩ := hOriginal
  refine ⟨L₀,Lref,Pert,gR,L,hcR,hLapInt,hDecomp,hReadX,hL,hgR,hReadD,hReadAll,?_⟩
  intro rA GradF Mid JCore jet grad liftCore
  obtain ⟨dX,dR,dA,hdA,hdX,hdR,hdCore,hPair⟩ := hGrad
  refine ⟨dX,dR,dA,hdA,hdX,hdR,hdCore,?_⟩
  intro ambient ZF ZL iso zero
  obtain ⟨ZY,hZY,hZYRead,hGreen,hEnergy⟩ := hPair
  refine ⟨ZY,hZY,hZYRead,hGreen,hEnergy,?_⟩
  run_tac liftM (recordBoundary "RETAINED_SAME_GREEN_AND_ENERGY_GRAPH")

  obtain ⟨χP,_,_,_,hχPOff,_,hχPTime,hParallel⟩ :=
    OriginalASDWeakParallelGraphHasItsActualLocalNormLimits.same_weakly_parallel_original_graph_gives_local_L1_fiber_norm_limits
      S hGeom hFlat hW hFrames hLift region r hOpen hDisj hRegion hTime
      A aRef aH hAReal hAWeighted Aactual hAc DA model
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY ζ hζ hPar hUnit
  have hχEq : χP = χR := by
    funext q
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).mp hq
      rw [hχPTime z hz ht,hχTime z hz ht]
    · rw [hχPOff q hq,hχOff q hq]
  rw [hχEq] at hParallel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hParallelGrad⟩ := hParallel
  obtain ⟨_,_,dP,_,_,_,hDPCore,hSeq⟩ := hParallelGrad
  have hLiftDense : DenseRange liftCore :=
    original_core_dense_in_carrier E Eadj S.atlas g μ Aref Dref 0 2 X encX
  have hdPA : dP = dA := by
    apply continuous_linear_maps_agree_on_core_product liftCore hLiftDense dP dA
    intro t c
    apply Lp.ext
    exact (hDPCore t c).trans (hdCore t c).symm
  run_tac liftM (recordBoundary "SAME_CUTOFF_AND_SAME_COMPLETED_NATIVE_GRADIENT")

  have hKernel : ∀ x : D, L x = 0 → x = 0 := by
    intro x hx
    have hp : dP x = 0 := by rw [hdPA]; exact hEnergy x hx
    obtain ⟨tN,_,hCharts⟩ := hSeq x hp
    have hLocal : ∀ a : P, ∃ (U : Set P) (c : ℝ), IsOpen U ∧ a ∈ U ∧
        ∀ᵐ q ∂(μ.restrict U), ‖readD x q 0‖ = c := by
      intro a
      let e := extChartAt (𝓡 4) a
      let center := e a
      let f := fun q : P => ‖readD x q 0‖
      let v := fun z : Model 4 => (f (e.symm z)) ^ 2
      let TN := fun n => (fun q : P => S.weight q • (tN n).val.val q) + (WithLp.ofLp x).2 • cR
      let vN := fun n (z : Model 4) => ‖TN n (e.symm z) 0‖ ^ 2
      obtain ⟨radius,hr,hC,hInt,hSmooth,hVal,hGrad⟩ := hCharts a
      let B := Metric.ball center radius
      let m := (volume : Measure (Model 4)).restrict B
      let avg := (∫ z, v z ∂m) / (m Set.univ).toReal
      have hMean : v =ᵐ[m] fun _ => avg :=
        (OriginalFourBallL1GradientLimitIsTheActualConstantMean.same_ball_L1_limit_with_vanishing_gradient_is_its_constant_mean
          center radius hr).2.2 v vN hInt hSmooth hVal hGrad
      have hNorm : ∀ᵐ z ∂m, f (e.symm z) = Real.sqrt avg := by
        filter_upwards [hMean] with z hz
        have hs := congrArg Real.sqrt hz
        change Real.sqrt (‖readD x (e.symm z) 0‖ ^ 2) = Real.sqrt avg at hs
        rw [Real.sqrt_sq (norm_nonneg _)] at hs
        exact hs
      obtain ⟨U,hU,ha,hq⟩ := pull_ball_ae_const_to_actual_volume S.completion g μ hGeom.volume f a radius
        (Real.sqrt avg) hr (Metric.ball_subset_closedBall.trans hC) hNorm
      exact ⟨U,Real.sqrt avg,hU,ha,hq⟩
    run_tac liftM (recordBoundary "SAME_CHART_L1_MEAN_IN_ORIGINAL_PHYSICAL_MEASURE")
    have hZero :=
      OriginalASDExtendedScalarVanishesFromItsActualLocalConstantNorms.same_original_locally_constant_ae_fiber_norm_forces_both_coordinates_to_vanish
        S hConn hGeom hW region r hOpen hRegion hTime hTimeMeas hDisj 2
        ζ χR hUnit hχOff hχPlateau X encX readX hPhysX hLinearX x hLocal
    have hz : WithLp.ofLp x = (0,0) :=
      Prod.ext hZero.2.1 hZero.2.2.1
    apply (WithLp.homeomorphProd 2 X ℝ).injective
    exact hz
  intro x y hxy
  apply sub_eq_zero.mp
  apply hKernel
  rw [map_sub,hxy,sub_self]

run_cmd recordBoundary "SAME_EXTENDED_SCALAR_LAPLACIAN_INJECTIVE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDClosedExtendedScalarLaplacianHasTrivialActualKernel
