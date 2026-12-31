import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenPassesBothActualJetsToItsCutoff
import KnotHolonomy.ProofExecution20261113.OriginalAmbientCutoffTestOfBoundedSmoothScalarHasActualCoreApproximants
import KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarGraphReadsItsActualSmoothCore
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactCutoffActsContinuouslyOnTheActualExtendedGraph

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDClosedScalarGraphSatisfiesItsActualCompactGreenIdentity

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1082:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_11303c7243b6_B1082_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

-- Use the exact continuously bounded coefficient action of the actual cutoff parent.
elab "boundedScalarAction1081" : term => do
  let root := Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalASDCompactCutoffActsContinuouslyOnTheActualExtendedGraph 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str "OriginalASDCompactCutoffActsContinuouslyOnTheActualExtendedGraph"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "bounded_scalar_Lp_action")

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_completed_original_scalar_graph_has_its_actual_cutoff_Green_identity :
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
              ∀ χA : Completion.Ambient disk → ℝ,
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
                  ∀ x : D, inner ℝ (ZY (L x)) (Zχ x) = inner ℝ (dA x) (Mχ x) := by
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
    W Tensor Phys cyl off g ad region r hOpen hDisj hRegion hTime
    A aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model
    X Y _ _ _ _ _ _ encX encY readX readY hPhysX hPhysY hLinearX hLinearY
    Δref ΔA ζ hζ hPar hUnit μ b D
  let E := S.bundle
  let Eadj := S.adjoint
  let φ := S.weight
  obtain ⟨χR,hχR,hχSupp,hχBound,hχOff,hχPlateau,hχTime,hOriginal⟩ :=
    OriginalASDExtendedScalarGraphReadsItsActualSmoothCore.the_same_original_extended_graph_reads_every_actual_smooth_scalar_core_representative
      S hGeom hFlat hW hFrames hLift region r hOpen hDisj hRegion hTime
      A aRef aH hAReal hAWeighted Aactual hAc DA model
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY ζ hζ hPar hUnit
  refine ⟨χR,hχR,hχSupp,hχBound,hχOff,hχPlateau,hχTime,?_⟩
  intro cR readD
  obtain ⟨L₀,Lref,Pert,gR,L,hcR,hLapInt,hDecomp,hReadX,hL,hgR,hReadD,hReadAll,hGrad⟩ := hOriginal
  refine ⟨L₀,Lref,Pert,gR,L,hcR,hLapInt,hDecomp,hReadX,hL,hgR,hReadD,hReadAll,?_⟩
  intro rA GradF Mid JCore jet grad liftCore
  obtain ⟨dX,dR,dA,hdA,hdX,hdR,hdCore⟩ := hGrad
  refine ⟨dX,dR,dA,hdA,hdX,hdR,hdCore,?_⟩
  intro ambient ZF ZL iso zero
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hφRange (p : P) : 0 ≤ φ p ∧ φ p ≤ 1 :=
    ⟨(hW.1.2.1 p).1.le,(hW.1.2.1 p).2⟩
  have hBoundedWeight : ∃ Wφ : ZL →L[ℝ] ZL,
      ∀ f : ZL, (fun p => Wφ f p) =ᵐ[μ] fun p => φ p • f p :=
    boundedScalarAction1081 μ φ hφ.continuous.measurable hφRange
  obtain ⟨Wφ,hWφ⟩ := hBoundedWeight
  let projectY : W 0 0 → ZL := ASDDomains.zeroJet E Eadj S.atlas g μ Aref Dref 0 0
  have hProjectY : Continuous projectY := by
    change Continuous (fun y : W 0 0 => y.val (0 : Fin 1))
    exact (PiLp.continuous_apply (p := 2) (β := fun j : Fin 1 =>
      Lp (CovariantSobolev.JetValue (n := 4) (r := rA) 0 j.val) 2 μ) (0 : Fin 1)).comp
      continuous_subtype_val
  let ZY : Y → ZL := fun y => Wφ (projectY (encY y))
  have hZY : Continuous ZY := Wφ.continuous.comp (hProjectY.comp encY.continuous)
  have hZYRead (y : Y) : (fun p : P => ZY y p) =ᵐ[μ] zero (readY y) :=
    (hWφ (projectY (encY y))).trans (hPhysY y).symm
  refine ⟨ZY,hZY,hZYRead,?_⟩
  intro χA hχA hχAC χ μK hBound hDerivative hCartan cut
  obtain ⟨Zχ,Mχ,hZχ,hMχ,hZχRead,hMχRead⟩ :=
    OriginalASDCompactCutoffActsContinuouslyOnTheActualExtendedGraph.same_original_compact_cutoff_defines_continuous_zero_and_gradient_test_reads
      S (fun a => (hFrames a).2.2.2) hW X encX readX hPhysX cR dA
      χA hχA hχAC hBound hDerivative hCartan
  refine ⟨Zχ,Mχ,hZχ,hMχ,hZχRead,hMχRead,?_⟩
  run_tac liftM (recordBoundary "SAME_ORIGINAL_EXTENDED_GRAPH_AND_CONTINUOUS_CUTOFF_READS")

  let smoothA : E.SmoothConnection := ⟨Ac, by
    rw [← hAc]
    exact Aactual.val.property⟩
  have hSmoothConnection : Aactual.val = smoothA := Subtype.ext hAc
  let Aphys : ASDConfiguration.SmoothSU2Connection E :=
    ⟨smoothA, hSmoothConnection ▸ Aactual.property⟩
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ :=
    hχA.comp (contMDiff_subtype_val (I := 𝓡 4) (U := S.completion.complementOpen))
  let coreT (t : JCore) : Tensor 0 := fun p => φ p • t.val.val p
  have hCoreSmooth (t : JCore) : CovariantSobolev.SmoothTensor Adj (coreT t) :=
    original_smooth_scalar_mul_tensor E Eadj φ hφ 0 t.val.val t.val.property.1
  have hZeroCFC (T : Tensor 0) (p : P) :
      zero T p = CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) Adj g p b (T p) := by
    change CovariantWeakSobolev.weightedTensor Adj g b (fun _ => 1) T p = _
    simp only [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value,one_mul]
    rfl
  have hZeroMul (a : P → ℝ) (T : Tensor 0) (p : P) :
      zero (fun q => a q • T q) p = a p • zero T p := by
    rw [hZeroCFC,hZeroCFC,map_smul]
  have hZeroAdd (T V : Tensor 0) (a : ℝ) (p : P) :
      zero (T + a • V) p = zero T p + a • zero V p := by
    rw [hZeroCFC,hZeroCFC,hZeroCFC]
    change CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) Adj g p b
      (T p + a • V p) = _
    rw [map_add,map_smul]
  have hZeroFiber (T V : Tensor 0) (p : P) (h : T p 0 = V p 0) :
      zero T p = zero V p := by
    have hv : T p = V p := by
      apply ContinuousMultilinearMap.ext
      intro args
      have he : args = 0 := Subsingleton.elim _ _
      rwa [he]
    rw [hZeroCFC,hZeroCFC,hv]
  let z₀ : W 0 2 → ZL := ASDDomains.zeroJet E Eadj S.atlas g μ Aref Dref 0 2
  have hCorePhys (t : JCore) : Phys 0 2 φ (encX (liftCore t)) (coreT t) := by
    have he : encX (liftCore t) = ASDDomains.ofCore E Eadj S.atlas g μ Aref Dref 0 2 t :=
      encX.apply_symm_apply _
    change zero (coreT t) =ᵐ[μ] fun p => φ p • z₀ (encX (liftCore t)) p
    rw [he]
    filter_upwards [(t.val.property.2 (0 : Fin 3)).coeFn_toLp] with p hp
    change z₀ (ASDDomains.ofCore E Eadj S.atlas g μ Aref Dref 0 2 t) p =
      CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) t.val.val 0 p at hp
    rw [hZeroMul, hp, original_zero_weighted_jet_eq_weighted_tensor E Eadj g Aref Dref]
  have hCoreMem (t : JCore) : MemLp (zero (coreT t)) 2 μ := by
    have hEq : (fun p => Wφ (z₀ (encX (liftCore t))) p) =ᵐ[μ] zero (coreT t) :=
      (hWφ (z₀ (encX (liftCore t)))).trans (hCorePhys t).symm
    exact (memLp_congr_ae hEq).mp (Lp.memLp _)
  let jZero := fun (T : Tensor 0) => CovariantSobolev.weightedJet Adj g DA.val b (fun _ => 1) T 0
  have hNativeZero (T : Tensor 0) : jZero T = zero T :=
    original_zero_weighted_jet_eq_weighted_tensor E Eadj g Ac DA T
  have hCartanNorm (p : P) : ‖cR p 0‖ ≤ 1 := by
    change ‖χR p • ζ p 0‖ ≤ 1
    by_cases hp : p ∈ region false
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχBound p).1,hUnit p hp,mul_one]
      exact (hχBound p).2
    · rw [hχOff p hp,zero_smul,norm_zero]
      norm_num
  run_tac liftM (recordBoundary "NATIVE_COMPACT_CORE_PHYSICAL_REALIZATION_AND_CARTAN_BOUND")
  have hCoreGreen (t : JCore) (c : ℝ) :
      let x : D := WithLp.toLp 2 (liftCore t,c)
      inner ℝ (ZY (L x)) (Zχ x) = inner ℝ (dA x) (Mχ x) := by
    intro x
    let T : Tensor 0 := coreT t + c • cR
    have hSmoothCartan : CovariantSobolev.SmoothTensor Adj (c • cR) :=
      original_smooth_scalar_mul_tensor E Eadj (fun _ => c) contMDiff_const 0 cR hcR
    have hT : CovariantSobolev.SmoothTensor Adj T := by
      intro p idx
      refine ((hCoreSmooth t p idx).add (hSmoothCartan p idx)).congr ?_
      intro z hz
      let q := (extChartAt (𝓡 4) p).symm z
      let args := fun j : Fin 0 => chartFrame p z (idx j)
      let e := (trivializationAt Adj AdjV p).continuousLinearEquivAt ℝ q hz.2
      exact map_add e (coreT t q args) ((c • cR) q args)
    obtain ⟨B,hB,hBNorm⟩ :=
      (scalar1043% "same_scalar_fiber_value_bounded_on_ambient_compact")
        S hGeom t.val.val t.val.property.1 t.property (tsupport χA) hχAC
    have hTBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : P, ambient p ∈ tsupport χA → ‖T p 0‖ ≤ C := by
      refine ⟨B + |c|,add_nonneg hB (abs_nonneg _),?_⟩
      intro p hp
      have hCoreNorm : ‖coreT t p 0‖ ≤ B := by
        change ‖φ p • t.val.val p 0‖ ≤ B
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφRange p).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφRange p).2).trans (hBNorm p hp)
      have hScaled : ‖(c • cR) p 0‖ ≤ |c| := by
        change ‖c • cR p 0‖ ≤ |c|
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hCartanNorm p)
      change ‖coreT t p 0 + (c • cR) p 0‖ ≤ B + |c|
      exact (norm_add_le _ _).trans (add_le_add hCoreNorm hScaled)
    have hTK : MemLp (jZero T) 2 μK := by
      rw [hNativeZero]
      have hPair := ((hCoreMem t).mono_measure (Measure.restrict_le_self : μK ≤ μ)).add
        (hCartan.const_smul c)
      exact (memLp_congr_ae (Eventually.of_forall fun p => (hZeroAdd (coreT t) cR c p).symm)).mp hPair
    have hReadGrad : (fun p : P => dA x p) =ᵐ[μ] grad T := hdCore t c
    have hGradT : MemLp (grad T) 2 μ := (memLp_congr_ae hReadGrad).mp (Lp.memLp (dA x))
    have hGradK : MemLp (grad T) 2 μK := hGradT.mono_measure Measure.restrict_le_self
    have hLapRead : ∀ᵐ p ∂μ, readY (L x) p 0 = ΔA T p 0 :=
      hReadAll x (coreT t) (hCorePhys t) (hCoreSmooth t)
    have hZΔ : (fun p : P => ZY (L x) p) =ᵐ[μ] jZero (ΔA T) := by
      rw [hNativeZero]
      exact (hZYRead (L x)).trans (hLapRead.mono fun p hp =>
        hZeroFiber (readY (L x)) (ΔA T) p hp)
    have hDelta : MemLp (jZero (ΔA T)) 2 μ := (memLp_congr_ae hZΔ).mp (Lp.memLp (ZY (L x)))
    have hReadXEq : zero (readX (liftCore t)) =ᵐ[μ] zero (coreT t) :=
      (show zero (readX (liftCore t)) =ᵐ[μ] _ from hPhysX (liftCore t)).trans (hCorePhys t).symm
    have hReadZero : zero (readD x) =ᵐ[μ] zero T := by
      filter_upwards [hReadXEq] with p hp
      change zero (readX (liftCore t) + c • cR) p = zero (coreT t + c • cR) p
      rw [hZeroAdd,hZeroAdd,hp]
    let U : Tensor 0 := fun p => (χ p)^2 • T p
    obtain ⟨_,hZeroU,hGradU,Wtest,hK,_,hConv0,hConv1⟩ :=
      OriginalAmbientCutoffTestOfBoundedSmoothScalarHasActualCoreApproximants.the_same_locally_bounded_native_scalar_cutoff_has_both_actual_deleted_axis_core_jet_limits
        S (fun a => (hFrames a).2.2.2) hGeom Aphys DA χA hχA hχAC hBound hDerivative
        T hT hTBound hTK hGradK
    have hGreen :=
      OriginalASDScalarGreenPassesBothActualJetsToItsCutoff.the_same_cutoff_Green_identity_is_the_limit_in_both_original_core_jets
        S (fun a => (hFrames a).2.2.2) hGeom Aphys DA T χ hT hχ hBound hGradT hDelta
        hZeroU hGradU ⟨Wtest,fun n => (hK n).1,hConv0,hConv1⟩
    have hGreenEq : (∫ p, inner ℝ (jZero (ΔA T) p) (jZero U p) ∂μ) =
        ∫ p, inner ℝ (grad T p) (grad U p) ∂μ := hGreen.2.2.1
    run_tac liftM (recordBoundary "SAME_NATIVE_TWO_JET_APPROXIMANTS_GIVE_CORE_GREEN")
    let χ₂ : P → ℝ := fun p => (χ p)^2
    have hχ₂ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ₂ := hχ.pow 2
    have hSect := original_smooth_scalar_tensor_has_smooth_native_section E Eadj T hT
    have hNative (p : P) (v : Tan p) :
        DA.val (fun q => U q 0) p v =
          χ₂ p • DA.val (fun q => T q 0) p v +
            (2 * χ p * mvfderiv (𝓡 4) χ p v) • T p 0 := by
      have hD := DA.val.isCovariantDerivativeOnUniv.leibniz
        ((hSect p).mdifferentiableAt (by simp)) (hχ₂.mdifferentiableAt (x := p) (by simp))
      have hL := DFunLike.congr_fun hD v
      change DA.val (fun q => U q 0) p v = _
      exact hL.trans (congrArg (fun c : ℝ => χ₂ p • DA.val (fun q => T q 0) p v + c • T p 0)
        ((scalarGreen1050% "same_smooth_scalar_square_differential") χ hχ p v))
    let first := fun (V : ASDAdjoint.CovariantTensor E 0) =>
      CovariantSobolev.weightedJet Adj g DA.val b (fun _ => 1) V 1
    have hGradProduct (p : P) :
        grad U p = χ₂ p • grad T p + (2*χ p) • cut T p := by
      let k := WithLp.toLp 2 (fun i : CovariantSobolev.JetIndex (n := 4) (r := rA) 0 1 =>
        mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame g p (i.1 ⟨0,by decide⟩)) *
          zero T p (0,i.2))
      have hProduct : first U p = χ₂ p • first T p + (2*χ p) • k := by
        apply PiLp.ext
        intro i
        let v := CovariantSobolev.metricFrame g p (i.1 ⟨0,by decide⟩)
        let F := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) Adj p b
        have hCoordT := (scalarGreen1050% "actual_scalar_zero_and_first_jet_coordinates") E Eadj g DA.val T p
        have hCoordU := (scalarGreen1050% "actual_scalar_zero_and_first_jet_coordinates") E Eadj g DA.val U p
        have hZ : zero T p (0,i.2) = F (T p 0) i.2 := by
          rw [← hNativeZero T]
          exact congrArg (fun (a : CovariantSobolev.JetValue (n := 4) (r := rA) 0 0) =>
            a (0,i.2)) hCoordT.1
        have hT' := hCoordT.2 i
        have hU' := hCoordU.2 i
        have hP := congrArg (fun x => F x i.2) (hNative p v)
        change first T p i = F (DA.val (fun q => T q 0) p v) i.2 at hT'
        change first U p i = F (DA.val (fun q => U q 0) p v) i.2 at hU'
        rw [PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,hT',hU']
        have hk : k i = mvfderiv (𝓡 4) χ p v * F (T p 0) i.2 :=
          congrArg (fun a => mvfderiv (𝓡 4) χ p v * a) hZ
        rw [hk]
        simp only [map_smul,map_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hP ⊢
        exact hP.trans (by ring)
      exact (congrArg iso hProduct).trans (by rw [map_add,map_smul,map_smul])
    have hZχActual : (fun p : P => Zχ x p) =ᵐ[μ] jZero U := by
      rw [hNativeZero]
      filter_upwards [hZχRead x,hReadZero] with p hzp hp
      change Zχ x p = χ₂ p • zero (readD x) p at hzp
      rw [hzp,hp]
      exact (hZeroMul χ₂ T p).symm
    have hMχActual : (fun p : P => Mχ x p) =ᵐ[μ] grad U := by
      filter_upwards [hMχRead x,hReadGrad,hReadZero] with p hm hg hz
      have hCut : cut (readD x) p = cut T p := by
        dsimp only [cut]
        rw [hz]
      change Mχ x p = χ₂ p • dA x p + (2 * χ p) • cut (readD x) p at hm
      rw [hm,hg,hCut]
      exact (hGradProduct p).symm
    have hLeft : inner ℝ (ZY (L x)) (Zχ x) =
        ∫ p, inner ℝ (jZero (ΔA T) p) (jZero U p) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hZΔ,hZχActual] with p hp hq
      rw [hp,hq]
    have hRight : inner ℝ (dA x) (Mχ x) =
        ∫ p, inner ℝ (grad T p) (grad U p) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hReadGrad,hMχActual] with p hp hq
      rw [hp,hq]
    exact hLeft.trans (hGreenEq.trans hRight.symm)
  run_tac liftM (recordBoundary "SAME_L2_READS_IDENTIFY_THE_CORE_PAIRING")
  let lift : JCore × ℝ → D := fun y => WithLp.toLp 2 (liftCore y.1,y.2)
  have hDenseCore : DenseRange liftCore :=
    original_core_dense_in_carrier E Eadj S.atlas g μ Aref Dref 0 2 X encX
  have hDenseProd : DenseRange (Prod.map liftCore (id : ℝ → ℝ)) :=
    hDenseCore.prodMap Function.surjective_id.denseRange
  let e := WithLp.homeomorphProd 2 X ℝ
  have hDense : DenseRange lift :=
    e.symm.surjective.denseRange.comp hDenseProd e.symm.continuous
  have hLeftContinuous : Continuous (fun x : D => inner ℝ (ZY (L x)) (Zχ x)) :=
    (hZY.comp L.continuous).inner hZχ
  have hRightContinuous : Continuous (fun x : D => inner ℝ (dA x) (Mχ x)) :=
    dA.continuous.inner hMχ
  intro x
  exact congrFun (hDense.equalizer hLeftContinuous hRightContinuous
    (funext fun z => hCoreGreen z.1 z.2)) x

run_cmd recordBoundary "EXACT_COMPLETED_GRAPH_COMPACT_GREEN"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDClosedScalarGraphSatisfiesItsActualCompactGreenIdentity
