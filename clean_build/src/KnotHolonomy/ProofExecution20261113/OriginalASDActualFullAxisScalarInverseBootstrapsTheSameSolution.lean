import KnotHolonomy.ProofExecution20261113.OriginalASDExistingFullAxisPairHasItsSameShiftedPrimalEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisInverseHasItsUniformHigherForcingStep
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedLowSolutionReadMatchesItsSamePhysicalCoverValue
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
open scoped Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisScalarInverseBootstrapsTheSameSolution

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1466:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_16e24eff8c61_B1466_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem finite_level_bounds (P : ℕ → ℝ → Prop) (h : ℕ)
    (base : ∃ D > (0 : ℝ), P 0 D)
    (step : ∀ n < h, ∀ D > (0 : ℝ), P n D → ∃ D' > (0 : ℝ), P (n+1) D') :
    ∃ D > (0 : ℝ), P h D := by
  have each (n : ℕ) : n ≤ h → ∃ D > (0 : ℝ), P n D := by
    induction n with
    | zero => exact fun _ => base
    | succ n ih =>
      intro hn
      have hlt : n < h := Nat.lt_of_succ_le hn
      obtain ⟨D,hD,hLevel⟩ := ih hlt.le
      exact step n hlt D hD hLevel
  exact each h le_rfl

private def orderedCount (k : ℕ) : ℝ :=
  ∑ j : Fin (k+1), ∑ _ : Fin j.val → Fin 4, (1 : ℝ)

private theorem orderedCount_nonneg (k : ℕ) : 0 ≤ orderedCount k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one

private theorem ordered_sum_bound {A : Type*} [Norm A]
    (a : List (Fin 4) → A) (k : ℕ) (M : ℝ)
    (h : ∀ word, word.length ≤ k → ‖a word‖ ≤ M) :
    (∑ j : Fin (k+1), ∑ b : Fin j.val → Fin 4, ‖a (List.ofFn b)‖) ≤ orderedCount k * M := by
  calc
    _ ≤ ∑ j : Fin (k+1), ∑ _ : Fin j.val → Fin 4, M :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ =>
        h (List.ofFn b) (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ j.isLt)
    _ = orderedCount k * M := by simp only [orderedCount, Finset.sum_mul, one_mul]

run_cmd recordBoundary "FINITE_LEVEL_AND_ORDERED_WORD_ESTIMATES_READY"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_weighted_inverse_gains_every_required_order_on_one_smaller_full_axis_ball :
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
  0 < ν → S.GeometryConditions → 4 ≤ S.order →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  S.EndWeightConditions (fun e : Bool => e = false) →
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
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let V := Model 4;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
        let d := Module.finrank ℝ ad;
        let F := EuclideanSpace ℝ (Fin d);
        let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
        let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
        let δ := fun (i : Fin 4) (v : V → F) (x : V) => fderiv ℝ v x (dir i);
        let vol := (volume : Measure V);
        let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
        let Test := fun (B : Set V) (v : V → F) =>
          ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B;
        let Weak := fun (B : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict B)) =>
          ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
          ∀ v, Test B v →
            (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict B)) =
              -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂(vol.restrict B));
        ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
          (∀ z : Off, w z.val = S.weight (pc z)) →
        ∀ (q₀ : P) (x₀ : V) (Rmax : ℝ), 0 < Rmax →
          let ec := originalComplementAdaptedChart G C.chart q₀;
          Metric.closedBall x₀ Rmax ⊆ U ∩ openBox →
          (∀ z : Off, z.val ∈ Metric.closedBall x₀ Rmax → pc z ∈ ec.target) →
          let Tensor := fun k => ASDAdjoint.CovariantTensor E k;
          let Sob := fun p k => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
          let Native := fun p k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
          let Jet := fun p k => ASDDomains.JetSpace μ p k;
          let Phys := fun (p k : ℕ) (a : Sob p k) (T : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight a T;
          let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
          ∀ (A1 : Submodule ℝ (Jet 1 S.order)), (A1 : Set (Jet 1 S.order)) = Native 1 S.order →
          ∀ (aH : Sob 1 S.order) (aRef : Tensor 1), Phys 1 S.order aH aRef →
            let Ac := ASDAdjoint.addToConnection E Aref aRef;
            ∀ (Aactual : ASDConfiguration.SmoothSU2Connection E), Aactual.val.val = Ac →
            ∀ (DA : ASDAdjoint.NativeAdjointConnection E J Ac) (_model : ASDAdjoint.ModelIdentification),
            let ΔA := scalarNativeDeltaCore E J g Ac DA;
            let Δref := scalarNativeDeltaCore E J g Aref Dref;
            ∀ (X : Submodule ℝ (Jet 0 2)) (Y : Submodule ℝ (Jet 0 0)),
              (X : Set (Jet 0 2)) = Native 0 2 → (Y : Set (Jet 0 0)) = Native 0 0 →
            ∀ (encX : X ≃ₜ Sob 0 2) (encY : Y ≃ₜ Sob 0 0)
              (L₀ Nref : X →L[ℝ] Y) (readX : X → Tensor 0) (readY : Y → Tensor 0),
              (∀ x, (encX x).val = x.val) → (∀ y, (encY y).val = y.val) →
              (∀ x, Phys 0 2 (encX x) (readX x)) →
              (∀ y, Phys 0 0 (encY y) (readY y)) →
              let coreIn := fun (a : Core2) => encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a);
              let physical := fun (a : Core2) (q : P) => S.weight q • a.val.val q;
              (∀ a : Core2, ∀ᵐ q ∂μ, readY (L₀ (coreIn a)) q 0 = ΔA (physical a) q 0) →
              (∀ a : Core2, ∀ᵐ q ∂μ, readY (Nref (coreIn a)) q 0 = Δref (physical a) q 0) →
              ∀ (gR gRef : ℝ →L[ℝ] Y)
                (Rfull : WithLp 2 (X × ℝ) ≃L[ℝ] Y),
                (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gR c) q 0 = ΔA (c • cR) q 0) →
                (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gRef c) q 0 = Δref (c • cR) q 0) →
                (∀ d : WithLp 2 (X × ℝ), Rfull d =
                  L₀ (WithLp.ofLp d).1 + gR (WithLp.ofLp d).2) →
                let h := S.order - 1;
                ∀ (Yh : Submodule ℝ (Jet 0 h)), (Yh : Set (Jet 0 h)) = Native 0 h →
                ∀ (toLow : Yh →L[ℝ] Y), (∀ y : Yh, (toLow y).val.ofLp 0 = y.val.ofLp 0) →
                ∀ W : Set V, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
                  Metric.closedBall x₀ Rmax ⊆ W →
                  let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
                  let phys := (vol.restrict W).withDensity (fun z => ENNReal.ofReal (ρ z));
                  let ρShift := fun z => ρ z * (w z)^2;
                  let physShift := (vol.restrict W).withDensity (fun z => ENNReal.ofReal (ρShift z));
                  let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
                    (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
                  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
                  ∀ (gram : V → Mat) (lower : Fin 4 → V → ad →L[ℝ] ad)
                    (zero : V → ad →L[ℝ] ad),
                    ContDiffOn ℝ ∞ gram W → (∀ z ∈ W, (gram z).PosDef) →
                    (∀ i, ContDiffOn ℝ ∞ (lower i) W) → ContDiffOn ℝ ∞ zero W →
                    let Pcover := fun (v : V → ad) (z : V) =>
                      -(∑ i : Fin 4, ∑ j : Fin 4,
                        ((@Inv.inv Mat Matrix.inv (gram z)) i j) •
                          fderiv ℝ (fun y => fderiv ℝ v y (dir j)) z (dir i)) +
                      (∑ i : Fin 4, lower i z (fderiv ℝ v z (dir i))) + zero z (v z);
                    let Qstar := fun (v : V → ad) z => (w z)^2 •
                      Pcover (fun q => ((w q)⁻¹)^2 • v q) z;
                    let TestAd := fun v : V → ad =>
                      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
                    ∃ (R₀ η : ℝ), 0 < R₀ ∧ R₀ ≤ Rmax ∧ 0 < η ∧ η < 1 ∧
                      let Rfinal := R₀ * (η / 2)^h;
                      let Bfinal := Metric.ball x₀ Rfinal;
                      let flatFinal := vol.restrict Bfinal;
                      0 < Rfinal ∧ Rfinal ≤ R₀ ∧
                      ∃ D > (0 : ℝ), ∀ y : Yh,
                        let low := toLow y;
                        let x := (WithLp.ofLp (Rfull.symm low)).1;
                        ∀ u f : Lp ad 2 phys,
                          (fun z : Off => u z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z
                            (((S.weight (pc z))⁻¹) • readX x (pc z) 0)) →
                          (fun z : Off => f z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z
                            (((S.weight (pc z))⁻¹) • readY (Nref x) (pc z) 0)) →
                          (∀ v : V → ad, TestAd v →
                            Integrable (fun z : V => inner ℝ (u z) (Qstar v z)) phys ∧
                            Integrable (fun z : V => inner ℝ (f z) (v z)) phys ∧
                            (∫ z : V, inner ℝ (u z) (Qstar v z) ∂phys) =
                              ∫ z : V, inner ℝ (f z) (v z) ∂phys) →
                          ∃ jets : List (Fin 4) → Lp F 2 flatFinal,
                            Weak Bfinal (S.order+1) jets ∧
                            (fun z : V => jets [] z) =ᵐ[flatFinal] (e ∘ (fun z => u z)) ∧
                            ∀ word, word.length ≤ S.order+1 →
                              ‖jets word‖ ≤ D * (‖y‖ + ‖u‖ + ‖f‖)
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
  intro E J g Aref Dref ad μ hν hGeom hOrder hWeight hWeightPos hEndWeight
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    cyl em off region readTime hOpen hDisj hRegion hTime ζ hζ hζPar χ cR
    s C V U Off pc d F e dir δ vol openBox Test Weak
    w hw hwPos hwRead q₀ x₀ Rmax hRmax ec hClosed hChart
    Tensor Sob Native Jet Phys Core2 A1 hA1 aH aRef hPhysA
    Ac Aactual hAactual DA model ΔA Δref X Y hX hY encX encY L₀ Nref readX readY
    hEncX hEncY hPhysX hPhysY coreIn physical hLCore hNCore
    gR gRef Rfull hgR hgRef hRfull h Yh hYh toLow hTrunc
    W hW hCompact hClosureW hBallW ρ phys ρShift physShift mZ
    Mat gram lower zero hg hgpos hl hz Pcover Qstar TestAd
  have hWU : W ⊆ U := subset_closure.trans hClosureW
  have hx₀ : x₀ ∈ W := hBallW (Metric.mem_closedBall_self hRmax.le)
  obtain ⟨hShiftSmooth,hShiftPos,_,_,_,_,_,Dshift,hDshift,shiftPair⟩ :=
    OriginalASDExistingFullAxisPairHasItsSameShiftedPrimalEquation.the_same_actual_full_axis_pair_changes_to_the_weight_squared_density
      S s hν W hW hCompact hClosureW w hw hwPos hwRead gram lower zero
  obtain ⟨Rgain,η,hRgain,hη,hηlt,_,gain⟩ :=
    OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls.the_same_original_reference_pair_has_two_more_jet_orders_on_each_shrunken_physical_ball
      W x₀ hW hx₀ gram lower zero ρShift hg hgpos hl hz
      (hShiftSmooth.mono hWU) (fun x hx => hShiftPos x (hWU hx))
  let R₀ := min Rgain Rmax
  have hR₀ : 0 < R₀ := lt_min hRgain hRmax
  have hR₀Max : R₀ ≤ Rmax := min_le_right _ _
  have hR₀Gain : R₀ ≤ Rgain := min_le_left _ _
  let r (n : ℕ) : ℝ := R₀ * (η / 2)^n
  let B (n : ℕ) : Set V := Metric.ball x₀ (r n)
  let mid (n : ℕ) := (r n + r n / 2) / 2
  have hHalfEta : 0 < η / 2 := half_pos hη
  have hHalfEtaLe : η / 2 ≤ 1 := by linarith
  have hrPos (n : ℕ) : 0 < r n := mul_pos hR₀ (pow_pos hHalfEta _)
  have hrLe (n : ℕ) : r n ≤ R₀ :=
    mul_le_of_le_one_right hR₀.le (pow_le_one₀ hHalfEta.le hHalfEtaLe)
  have hHalfPos (n : ℕ) : 0 < r n / 2 := half_pos (hrPos n)
  have hHalfMid (n : ℕ) : r n / 2 < mid n := by dsimp only [mid]; linarith [hrPos n]
  have hMidR (n : ℕ) : mid n < r n := by dsimp only [mid]; linarith [hrPos n]
  have hNext (n : ℕ) : η * (r n / 2) = r (n+1) := by simp only [r, pow_succ]; ring
  have hClosedR (n : ℕ) : Metric.closedBall x₀ (r n) ⊆ Metric.closedBall x₀ Rmax :=
    Metric.closedBall_subset_closedBall ((hrLe n).trans hR₀Max)
  have hB (n : ℕ) : B n ⊆ W := (Metric.ball_subset_closedBall.trans (hClosedR n)).trans hBallW
  have hHalfW (n : ℕ) : Metric.ball x₀ (r n / 2) ⊆ W :=
    (Metric.ball_subset_ball (half_le_self (hrPos n).le)).trans (hB n)
  run_tac liftM (recordBoundary "SAME_SHIFTED_MEASURE_AND_ACTUAL_AGY60_RADII")

  let forcing := fun (n m : ℕ) (hm : m+1 ≤ S.order) =>
    OriginalASDActualFullAxisInverseHasItsUniformHigherForcingStep.the_same_original_full_axis_inverse_has_the_actual_base_and_one_higher_forcing_order
      S hν hGeom hOrder hWeight hWeightPos hEndWeight hFrames region readTime hOpen hDisj hRegion hTime ζ hζ hζPar
      s w hw hwPos hwRead q₀ x₀ (r n) (mid n) (r n / 2) (hHalfPos n) (hHalfMid n) (hMidR n)
      ((hClosedR n).trans hClosed) (fun z hz => hChart z (hClosedR n hz))
      A1 hA1 aH aRef hPhysA Aactual hAactual DA model X Y hX hY encX encY L₀ Nref readX readY
      hEncX hEncY hPhysX hPhysY hLCore hNCore gR gRef Rfull hgR hgRef hRfull
      Yh hYh toLow hTrunc W hW (hB n) m hm

  let State : Yh →L[ℝ] WithLp 2 (X × ℝ) := Rfull.symm.toContinuousLinearMap.comp toLow
  let xOf (y : Yh) := (WithLp.ofLp (State y)).1
  let cOf (y : Yh) := (WithLp.ofLp (State y)).2
  have hXNorm (y : Yh) : ‖xOf y‖ ≤ ‖State‖ * ‖y‖ :=
    (WithLp.norm_fst_le (α := ↥X) (State y)).trans (State.le_opNorm y)
  have hCNorm (y : Yh) : |cOf y| ≤ ‖State‖ * ‖y‖ := by
    change |(WithLp.ofLp (State y)).2| ≤ ‖State‖ * ‖y‖
    rw [WithLp.ofLp_snd, ← Real.norm_eq_abs]
    exact (WithLp.norm_snd_le (α := ↥X) (State y)).trans (State.le_opNorm y)
  let Data (y : Yh) (u f : Lp ad 2 phys) : Prop :=
    ((fun z : Off => u z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z
      (((S.weight (pc z))⁻¹) • readX (xOf y) (pc z) 0))) ∧
    ((fun z : Off => f z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z
      (((S.weight (pc z))⁻¹) • readY (Nref (xOf y)) (pc z) 0)))
  let Shift (u f : Lp ad 2 phys) (uShift fShift : Lp ad 2 physShift) : Prop :=
    (fun z : V => uShift z) =ᵐ[vol.restrict W] (fun z => u z) ∧
    (fun z : V => fShift z) =ᵐ[vol.restrict W] (fun z => f z) ∧
    ‖uShift‖ ≤ Dshift * ‖u‖ ∧ ‖fShift‖ ≤ Dshift * ‖f‖ ∧
    ∀ v : V → ad, TestAd v →
      (∫ z : V, inner ℝ (uShift z) (Pcover v z) ∂physShift) =
        ∫ z : V, inner ℝ (fShift z) (v z) ∂physShift
  let mass (y : Yh) (u f : Lp ad 2 phys) : ℝ := ‖y‖ + ‖u‖ + ‖f‖
  have hYMass (y : Yh) (u f : Lp ad 2 phys) : ‖y‖ ≤ mass y u f := by
    dsimp only [mass]
    linarith [norm_nonneg u,norm_nonneg f]
  have hUFM (y : Yh) (u f : Lp ad 2 phys) : ‖u‖ + ‖f‖ ≤ mass y u f := by
    dsimp only [mass]
    linarith [norm_nonneg y]
  let Level (n : ℕ) (D : ℝ) : Prop :=
    ∀ (y : Yh) (u f : Lp ad 2 phys), Data y u f →
      ∀ uShift fShift : Lp ad 2 physShift, Shift u f uShift fShift →
      ∃ jets : List (Fin 4) → Lp F 2 (vol.restrict (B n)),
        Weak (B n) (n+2) jets ∧
        (fun z : V => jets [] z) =ᵐ[vol.restrict (B n)] (e ∘ (fun z => u z)) ∧
        ∀ word, word.length ≤ n+2 → ‖jets word‖ ≤ D * mass y u f
  run_tac liftM (recordBoundary "EXACT_ACTUAL_FORCING_SUPPLIER_AND_LEVEL_PROPOSITION")

  have base : ∃ D > (0 : ℝ), Level 0 D := by
    obtain ⟨D,hD,solve⟩ := forcing 0 0 (by omega)
    let D₀ := D * (‖State‖ + 1)
    have hD₀ : 0 < D₀ := mul_pos hD (add_pos_of_nonneg_of_pos (norm_nonneg State) zero_lt_one)
    refine ⟨D₀,hD₀,?_⟩
    intro y u f huv _uShift _fShift _hShift
    obtain ⟨⟨jets,hWeak,hZero,hBound⟩,_⟩ := solve y u f huv.1 huv.2
    refine ⟨jets,hWeak,hZero,?_⟩
    intro word hw
    calc
      ‖jets word‖ ≤ D * ‖xOf y‖ := hBound word hw
      _ ≤ D * (‖State‖ * ‖y‖) := mul_le_mul_of_nonneg_left (hXNorm y) hD.le
      _ ≤ D * ((‖State‖ + 1) * mass y u f) := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg y)).trans
          (mul_le_mul_of_nonneg_left (hYMass y u f) (add_nonneg (norm_nonneg State) zero_le_one))
      _ = D₀ * mass y u f := by simp only [D₀, mul_assoc]
  run_tac liftM (recordBoundary "ACTUAL_ORDER_TWO_BASE_HAS_THE_SAME_PHYSICAL_U")

  have step : ∀ n < h, ∀ D > (0 : ℝ), Level n D → ∃ D' > (0 : ℝ), Level (n+1) D' := by
    intro n hnh D hD prev
    have hmBound : (n+1)+1 ≤ S.order := by
      change n < S.order - 1 at hnh
      omega
    obtain ⟨Dsrc,hDsrc,solve⟩ := forcing n (n+1) hmBound
    have hHalfLe : r n / 2 ≤ Rgain :=
      (half_le_self (hrPos n).le).trans ((hrLe n).trans hR₀Gain)
    obtain ⟨Dgain,hDgain,solveGain⟩ := gain (r n / 2) (hHalfPos n) hHalfLe (n+1)
    let Msrc := Dsrc * (1 + ‖State‖ + orderedCount (n+2) * D)
    have hMsrc : 0 ≤ Msrc := mul_nonneg hDsrc.le (add_nonneg
      (add_nonneg zero_le_one (norm_nonneg State)) (mul_nonneg (orderedCount_nonneg _) hD.le))
    let D' := Dgain * (Dshift + orderedCount (n+1) * Msrc)
    have hD' : 0 < D' :=
      mul_pos hDgain (add_pos_of_pos_of_nonneg hDshift (mul_nonneg (orderedCount_nonneg _) hMsrc))
    refine ⟨D',hD',?_⟩
    intro y u f huv uShift fShift hShift
    obtain ⟨current,hCurrent,hCurrentRead,hCurrentBound⟩ := prev y u f huv uShift fShift hShift
    obtain ⟨huFlat,hfFlat,huBound,hfBound,hPrimal⟩ := hShift
    obtain ⟨_,solveSource⟩ := solve y u f huv.1 huv.2
    obtain ⟨src,hSrcWeak,hSrcRead,hSrcBound⟩ := solveSource current hCurrent hCurrentRead
    have hSourceZero : (fun z : V => src [] z) =ᵐ[vol.restrict (Metric.ball x₀ (r n / 2))]
        fun z => e (fShift z) := by
      filter_upwards [hSrcRead,ae_mono (Measure.restrict_mono (hHalfW n) le_rfl) hfFlat] with z hz hz'
      exact hz.trans (congrArg e hz'.symm)
    have hReturn := solveGain uShift fShift
      (fun v hvs hvc hvW => hPrimal v ⟨hvs,hvc,hvW⟩) src hSourceZero hSrcWeak
    rw [hNext n] at hReturn
    obtain ⟨jets,hJetsRead,hJets,hJetsBound⟩ := hReturn
    have hJetsZero : (fun z : V => jets [] z) =ᵐ[vol.restrict (B (n+1))]
        (e ∘ (fun z => u z)) := by
      filter_upwards [hJetsRead,ae_mono (Measure.restrict_mono (hB (n+1)) le_rfl) huFlat] with z hz hz'
      exact hz.trans (congrArg e hz')
    refine ⟨jets,hJets,hJetsZero,?_⟩
    have hEachSrc (word : List (Fin 4)) (hw : word.length ≤ n+1) : ‖src word‖ ≤ Msrc * mass y u f := by
      have hC : |cOf y| ≤ ‖State‖ * mass y u f :=
        (hCNorm y).trans (mul_le_mul_of_nonneg_left (hYMass y u f) (norm_nonneg State))
      calc
        _ ≤ Dsrc * (‖y‖ + |cOf y| +
            ∑ j : Fin (n+2+1), ∑ a : Fin j.val → Fin 4, ‖current (List.ofFn a)‖) :=
          hSrcBound word hw
        _ ≤ Dsrc * (mass y u f + ‖State‖ * mass y u f + orderedCount (n+2) * (D * mass y u f)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hYMass y u f) hC)
            (ordered_sum_bound current (n+2) (D * mass y u f) hCurrentBound)) hDsrc.le
        _ = Msrc * mass y u f := by dsimp only [Msrc]; ring
    have hShiftBound : ‖uShift‖ + ‖fShift‖ ≤ Dshift * mass y u f := calc
      _ ≤ Dshift * ‖u‖ + Dshift * ‖f‖ := add_le_add huBound hfBound
      _ = Dshift * (‖u‖ + ‖f‖) := (mul_add ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hUFM y u f) hDshift.le
    intro word hw
    have hh := hJetsBound word.length word.get hw
    rw [List.ofFn_get] at hh
    calc
      _ ≤ Dgain * (‖uShift‖ + ‖fShift‖ +
          ∑ j : Fin (n+1+1), ∑ a : Fin j.val → Fin 4, ‖src (List.ofFn a)‖) := hh
      _ ≤ Dgain * (Dshift * mass y u f + orderedCount (n+1) * (Msrc * mass y u f)) :=
        mul_le_mul_of_nonneg_left (add_le_add hShiftBound
          (ordered_sum_bound src (n+1) (Msrc * mass y u f) hEachSrc)) hDgain.le
      _ = D' * mass y u f := by dsimp only [D']; ring
  run_tac liftM (recordBoundary "EACH_ACTUAL_AGY60_RETURN_PRESERVES_U_AND_HAS_A_UNIFORM_NORM")

  obtain ⟨D,hD,final⟩ := finite_level_bounds Level h base step
  refine ⟨R₀,η,hR₀,hR₀Max,hη,hηlt,?_⟩
  intro Rfinal Bfinal flatFinal
  refine ⟨hrPos h,hrLe h,D,hD,?_⟩
  intro y low x u f hu hf heq
  have hFinalOrder : h+2 = S.order+1 := by
    change S.order - 1 + 2 = S.order+1
    omega
  obtain ⟨uShift,fShift,_,_,huFlat,hfFlat,huBound,hfBound,hPrimal⟩ := shiftPair u f heq
  have hShift : Shift u f uShift fShift :=
    ⟨huFlat,hfFlat,huBound,hfBound,fun v hv => (hPrimal v hv).2.2⟩
  simpa only [hFinalOrder] using final y u f ⟨hu,hf⟩ uShift fShift hShift

run_cmd recordBoundary "SAME_PHYSICAL_SOLUTION_HAS_ALL_REQUIRED_ORDERS_ON_THE_LITERAL_FINAL_BALL"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisScalarInverseBootstrapsTheSameSolution
