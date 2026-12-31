import KnotHolonomy.ProofExecution20261113.OriginalASDAxisMovedScalarReturnsItsSameSupportedNativePiece
import KnotHolonomy.ProofExecution20261113.OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisProfilesSupplyTheFiniteNativeReturn
universe u

private def expectedType : Prop :=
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  0 < ν →
  S.GeometryConditions →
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
  let endMap := fun i : Bool => ASDGeometry.openEndMap (d := disk) i;
  let Z0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let WJ := fun (T : ASDAdjoint.CovariantTensor E 0) (j : ℕ) =>
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j;
  ∀ (reducible : Bool → Prop), S.EndWeightConditions reducible →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ i, IsOpen (region i)) →
    (∀ i q, q ∈ region i ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : endMap i z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G i z hz = q) →
    (∀ i z (hz : endMap i z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
      readTime i (ASDGeometry.endPoint G i z hz) = z.2.val) →
    let V := Model 4;
    let M := Completion.Ambient disk;
    let k := S.order+1;
    let h := S.order-1;
    let Z := Z0;
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
    let lith : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
    let vol := (volume : Measure V);
    let H := SU2HilbertTrace.HilbertSU2;
    let I := AdjointModelIdentification.modelIdentification.val;
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    let native0 := fun (T : Tensor) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (T q);
    let Jet := ASDDomains.JetSpace μ 0;
    let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0;
    ∀ (Xs : (j : ℕ) → Submodule ℝ (Jet j)),
      (∀ j, (Xs j : Set (Jet j)) = Native j) →
      let X := Xs 2;
      ∀ (L₀ : X →L[ℝ] Xs 0) (q₀ : P),
        let cyl := UnitS3 × Completion.PositiveTime;
        let em := endMap;
        let off := fun e (z : cyl) => em e z ∉ Set.range (Completion.surfaceMap disk);
        let r := readTime;
        let Am := fun e m => em e '' {z : cyl | z.2.val ∈ Icc ((3/2 : ℝ)+m) (3+m)};
        let strip := fun e m => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
        let small := fun e m => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((23/16 : ℝ)+m) (49/16+m)};
        let tail := fun e m => {q : P | q ∈ region e ∧ 1+(m : ℝ) < r e q};
        let mode := fun m : ℕ => if m = 0 then (0 : Fin 3) else if m = 1 then 1 else 2;
        let Energy := fun (e : Bool) (m : ℕ) (x : X) (y : Xs h) =>
          (∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖^2 ∂μ) +
          (∑ j : Fin (h+1), ∫ q in small e m, ‖y.val.ofLp j q‖^2 ∂μ);
        let SmoothLift := fun (χ : M → ℝ) =>
          ∀ s : Completion.Surface disk,
            let C := S.atlas.charts s;
            let U := ASDGeometry.uniformizingSource S.completion ν C.chart;
            let Φ := ASDGeometry.uniformizingMap S.completion ν C.chart;
            ContDiffOn ℝ ∞ (χ ∘ Φ) U ∧
              ∀ a : ℤ, Set.EqOn ((χ ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (χ ∘ Φ) U;
        let ShiftData := fun (f : Bool → ℕ → OpenPartialHomeomorph P P) =>
          ∀ e m, (f e m).source = region e ∧ (f e m).target = tail e m ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m) (f e m).source ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m).symm (f e m).target ∧
            (∀ q ∈ region e, r e (f e m q) = r e q + m) ∧
            (∀ q ∈ region e, ∀ v w : TangentSpace (𝓡 4) q,
              g.tensor q v w = g.tensor (f e m q)
                (mfderiv (𝓡 4) (𝓡 4) (f e m) q v) (mfderiv (𝓡 4) (𝓡 4) (f e m) q w)) ∧
            (∀ (z : cyl) (ht : 1 < z.2.val) (hz : off e z),
              let hShift : 0 ≤ (m : ℝ) := Nat.cast_nonneg m;
              f e m (ASDGeometry.endPoint S.completion e z hz) =
                ASDGeometry.endPoint S.completion e (originalCylinderTimeShift (m : ℝ) hShift z)
                  (original_actual_end_time_shift_preserves_complement S.completion e z hz (m : ℝ) hShift)) ∧
            let push : P → P := by classical exact (region e).piecewise (f e m) id;
            MeasurePreserving push (μ.restrict (region e)) (μ.restrict (tail e m));
        ∀ (Ω : Bool → Set M) (rAxis : Bool → Completion.Surface disk → ℝ),
          (∀ e, IsOpen (Ω e)) →
          (∀ (e : Bool) (q : P), q.val ∈ Ω e → q ∈ region e ∧ r e q ∈ Ioo (23/16 : ℝ) (49/16)) →
          (∀ e, ∃ z : cyl, off e z) →
          (∀ e s, Completion.surfaceMap disk s ∈ Ω e →
            let C := S.atlas.charts s;
            let U := ASDGeometry.uniformizingSource G ν C.chart;
            let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
            let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
            let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
            let R := rAxis e s;
            let W := Metric.ball x₀ R;
            let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
            let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi};
            let ec := originalComplementAdaptedChart G C.chart q₀;
            let flat := vol.restrict W;
            let phys := flat.withDensity (fun z => ENNReal.ofReal (ρ z));
            let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
              (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
            let readCover := fun (z : Off) (v : ad) =>
              I (originalActualAdjointEndCoefficient E e (pc z) ((C.fiberIsometry z).symm v));
            0 < R ∧ Metric.closedBall x₀ R ⊆ U ∧ Metric.closedBall (0 : V) R ⊆ box ∧
            (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ region e ∩ ec.target) ∧
            ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (_ : Fintype Gamma),
              let IsActual := fun (u : Gamma) (a : ℤ) =>
                (∀ x : V, u.val.1 x = ASDAdjoint.deckCoordinates ν a x) ∧
                (∀ w : ad, u.val.2 w = C.isotropy a w);
              (∀ u : Gamma, ∃ a : ℤ, IsActual u a) ∧ (∀ a : ℤ, ∃ u : Gamma, IsActual u a) ∧
              (∀ u : Gamma, u.val.1 x₀ = x₀) ∧
              ∃ Cseed > (0 : ℝ),
                ∀ (f : Bool → ℕ → OpenPartialHomeomorph P P), ShiftData f → ∀ m : ℕ,
                  ∃ (Read : P → Z →L[ℝ] H)
                    (Gbase Gshift : Lp Z 2 μ →L[ℝ] Lp ad 2 phys),
                    (∀ q ∈ region e, Isometry (Read q)) ∧
                    (∀ q ∈ region e, ∀ T : Tensor,
                      Read q (native0 T q) = I (originalActualAdjointEndCoefficient E e q (T q 0))) ∧
                    (∀ v : Lp Z 2 μ, (fun z : Off => readCover z (Gbase v z.val)) =ᵐ[mZ]
                      fun z => Read (pc z) (v (pc z))) ∧
                    (∀ v : Lp Z 2 μ, (fun z : Off => readCover z (Gshift v z.val)) =ᵐ[mZ]
                      fun z => Read (f e m (pc z)) (v (f e m (pc z)))) ∧
                    ∀ (x : X) (y : Xs h), (L₀ x).val.ofLp 0 = y.val.ofLp 0 →
                      ∃ jets : List (Fin 4) → Lp F 2 flat,
                        ((fun z : V => jets [] z) =ᵐ[flat] fun z => lith (Gshift (x.val.ofLp 0) z)) ∧
                        (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                          ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                            (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂flat) =
                            -(∫ z : V, inner ℝ (jets word z) (δ i v z) ∂flat)) ∧
                        ∀ word, word.length ≤ k → ‖jets word‖^2 ≤ Cseed * Energy e m x y) →
          let AxisWindow := fun (e : Bool) (W : Set M) =>
            ∃ (s : Completion.Surface disk) (r : ℝ), Completion.surfaceMap disk s ∈ Ω e ∧
              0 < r ∧ r < rAxis e s ∧
              let C := S.atlas.charts s;
              let U := ASDGeometry.uniformizingSource G ν C.chart;
              let Φ := ASDGeometry.uniformizingMap G ν C.chart;
              let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
              let shell := Metric.closedBall x₀ r;
              let ball := Metric.ball x₀ r;
              x₀ ∈ U ∧ Φ x₀ = Completion.surfaceMap disk s ∧
              (∀ j : ℤ, ASDAdjoint.deckCoordinates ν j x₀ = x₀) ∧
              shell ⊆ U ∧ W = Φ '' ball ∧ IsCompact (Φ '' shell) ∧ Φ '' shell ⊆ Ω e ∧
              (∀ z ∈ U, Φ z ∈ Φ '' ball ↔ z ∈ ball) ∧
              (∀ z ∈ U, Φ z ∈ Φ '' shell ↔ z ∈ shell) ∧
              ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
                SmoothLift f →
                ∃ χ : V → ℝ,
                  ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ shell ∧
                  (∀ z ∈ U, χ z = f (Φ z)) ∧
                  (∀ z ∉ U, χ z = 0) ∧
                  (∀ (j : ℤ) (z : V), χ (ASDAdjoint.deckCoordinates ν j z) = χ z);
          let LocalReturn := fun (e : Bool) (W : Set M) =>
            ∀ β : Fin 3 → M → ℝ,
              (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (β j) ∧ HasCompactSupport (β j) ∧
                tsupport (β j) ⊆ W ∧ tsupport (β j) ⊆ Am e 0 ∧ SmoothLift (β j) ∧
                (∀ q : M, 0 ≤ β j q ∧ β j q ≤ 1)) →
              ∃ D > (0 : ℝ),
                ∀ (f : Bool → ℕ → OpenPartialHomeomorph P P), ShiftData f →
                  ∀ (m : ℕ) (γ : P → ℝ),
                    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ γ → tsupport γ ⊆ strip e m →
                    (∀ q ∈ region e, γ (f e m q) = β (mode m) q.val) →
                    ∀ (x : X) (yCorrected : Xs h), (L₀ x).val.ofLp 0 = yCorrected.val.ofLp 0 →
                      ∃ patch : Xs k,
                        ((fun q : P => patch.val.ofLp 0 q) =ᵐ[μ] fun q => γ q • x.val.ofLp 0 q) ∧
                        (∀ (j : Fin (k+1)), ∀ᵐ q ∂μ,
                          q ∉ strip e m → patch.val.ofLp j q = 0) ∧
                        ‖patch‖^2 ≤ D *
                          ((∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖^2 ∂μ) +
                           (∑ j : Fin (h+1), ∫ q in small e m, ‖yCorrected.val.ofLp j q‖^2 ∂μ));
          ∀ e W, IsOpen W → closure W ⊆ Ω e → AxisWindow e W → LocalReturn e W


private theorem inversePreservesRestrictedMeasure
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) (f : OpenPartialHomeomorph P P) {s t : Set P}
    (hs : f.source = s) (ht : f.target = t) :
    let push : P → P := by classical exact s.piecewise f id;
    let pull : P → P := by classical exact t.piecewise f.symm id;
    MeasurePreserving push (μ.restrict s) (μ.restrict t) →
      MeasurePreserving pull (μ.restrict t) (μ.restrict s) := by
  classical
  intro push pull hPush
  have hsMeas : MeasurableSet s := hs ▸ f.open_source.measurableSet
  have htMeas : MeasurableSet t := ht ▸ f.open_target.measurableSet
  have hInvContinuous : ContinuousOn f.symm t := ht ▸ f.symm.continuousOn
  have hPullMeas : Measurable pull :=
    hInvContinuous.measurable_piecewise continuousOn_id htMeas
  have hComp : pull ∘ push =ᵐ[μ.restrict s] id := by
    filter_upwards [ae_restrict_mem hsMeas] with q hq
    have hSource : q ∈ f.source := hs.symm ▸ hq
    have hTarget : f q ∈ t := ht ▸ f.map_source hSource
    change pull (push q) = q
    have hPushAt : push q = f q := Set.piecewise_eq_of_mem _ _ _ hq
    have hPullAt : pull (f q) = f.symm (f q) := Set.piecewise_eq_of_mem _ _ _ hTarget
    exact (congrArg pull hPushAt).trans (hPullAt.trans (f.left_inv hSource))
  refine ⟨hPullMeas, ?_⟩
  calc
    Measure.map pull (μ.restrict t) = Measure.map pull (Measure.map push (μ.restrict s)) :=
      congrArg (Measure.map pull) hPush.map_eq.symm
    _ = Measure.map (pull ∘ push) (μ.restrict s) :=
      Measure.map_map hPullMeas hPush.measurable
    _ = Measure.map id (μ.restrict s) := Measure.map_congr hComp
    _ = μ.restrict s := Measure.map_id

private theorem movedCutoffIsTheSamePiecewisePull
    {P : Type*} [TopologicalSpace P] (f : OpenPartialHomeomorph P P)
    {s t big : Set P} (hs : f.source = s) (ht : f.target = t) (hBigTail : big ⊆ t)
    (β γ : P → ℝ) (hSupp : tsupport γ ⊆ big)
    (hForward : ∀ q ∈ s, γ (f q) = β q) :
    γ = (by classical exact t.piecewise (β ∘ f.symm) 0 : P → ℝ) := by
  classical
  funext q
  by_cases hq : q ∈ t
  · have hTgt : q ∈ f.target := ht.symm ▸ hq
    have hSrc : f.symm q ∈ s := hs ▸ f.map_target hTgt
    rw [Set.piecewise_eq_of_mem _ _ _ hq]
    change γ q = β (f.symm q)
    exact (congrArg γ (f.right_inv hTgt)).symm.trans (hForward _ hSrc)
  · rw [Set.piecewise_eq_of_notMem _ _ _ hq]
    exact image_eq_zero_of_notMem_tsupport (fun h => hq (hBigTail (hSupp h)))

private theorem compactTimeBandInsideLiteralStrip {P : Type*}
    (region : Set P) (time : P → ℝ) (m : ℕ) :
    {q : P | q ∈ {p : P | p ∈ region ∧ 1+(m : ℝ) < time p} ∧
      time q - (m : ℝ) ∈ Icc (23/16 : ℝ) (49/16)} ⊆
      {q : P | q ∈ region ∧ time q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)} := by
  rintro q ⟨⟨hq, _⟩, hlo, hhi⟩
  exact ⟨hq, by linarith only [hlo], by linarith only [hhi]⟩

private theorem literalStripInsideShiftedTail {P : Type*}
    (region : Set P) (time : P → ℝ) (m : ℕ) :
    {q : P | q ∈ region ∧ time q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)} ⊆
      {p : P | p ∈ region ∧ 1+(m : ℝ) < time p} := by
  rintro q ⟨hq, hlo, _⟩
  exact ⟨hq, by linarith only [hlo]⟩

set_option linter.style.haveILetI false in
theorem the_same_three_original_axis_profiles_return_the_actual_high_native_end_pieces :
    expectedType := by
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
  intro E J g Aref Dref b ad μ hν hGeom Adj Tan AdjMap TanMap hAdj hTan
    endMap Z0 WJ reducible hWeight region readTime hOpenRegion hRegion hTime
    V M k h Z F lith dir δ vol H I Tensor native0 Jet Native Xs hXs X L₀ q₀
    cyl em off r Am strip small tail mode Energy SmoothLift ShiftData
    Ω rAxis hOpenΩ hInsideΩ hOffPoint hHighData AxisWindow LocalReturn
    e W _hOpenW _hClosureW hWindow β hβ
  obtain ⟨s, rSmall, hs, hr, hrR, hx₀, hΦ₀, hDeck₀, hShellU, hWValue, hCompact,
    hShellΩ, hPreBall, hPreShell, hLift⟩ := hWindow
  obtain ⟨hRPos, hClosedU, hBox, hCover, Gamma, iGamma, hFromDeck, hToDeck,
    hGammaFix, Cseed, hCseed, hHigh⟩ := hHighData e s hs
  letI : Fintype Gamma := iGamma
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let Φ := ASDGeometry.uniformizingMap G ν C.chart
  let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let pc (z : Off) := ASDAdjoint.coverPoint ν C.chart z
  let ec := originalComplementAdaptedChart G C.chart q₀
  let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
  let R := rAxis e s
  let Q := Metric.closedBall x₀ rSmall
  let B := Metric.ball x₀ rSmall
  let bigBall := Metric.ball x₀ R
  let Phys : Set P := {q | q.val ∈ Φ '' Q}
  let ATime := Icc (23/16 : ℝ) (49/16)
  have hATime : ATime ⊆ Ioi (1 : ℝ) := by
    intro t ht
    have hlo : (23/16 : ℝ) ≤ t := ht.1
    exact show (1 : ℝ) < t by linarith only [hlo]
  have hPhysEc : Phys ⊆ ec.target := by
    intro q hq
    obtain ⟨z, hz, hValue⟩ := hq
    have hOff : z ∈ Off := by
      refine ⟨hShellU hz, ?_⟩
      change Φ z ∉ range (Completion.surfaceMap disk)
      have hVal : Φ z = q.val := hValue
      rw [hVal]
      exact q.property
    let zo : Off := ⟨z, hOff⟩
    have hpq : pc zo = q := Subtype.ext hValue
    have hzBig : zo.val ∈ Metric.closedBall x₀ R :=
      Metric.closedBall_subset_closedBall hrR.le hz
    exact hpq ▸ (hCover zo hzBig).2
  have hPhysOff (z : Off) : pc z ∈ Phys ↔ z.val ∈ Q := by
    change Φ z.val ∈ Φ '' Q ↔ z.val ∈ Q
    exact hPreShell z.val z.property.1
  have hPhysSrc : Phys ⊆ {q : P | q ∈ region e ∧ readTime e q ∈ ATime} := by
    intro q hq
    obtain ⟨hReg, hLo, hHi⟩ := hInsideΩ e q (hShellΩ hq)
    exact ⟨hReg, hLo.le, hHi.le⟩
  have hEcBig (z : Off) (hz : z.val ∈ Metric.closedBall x₀ R) : pc z ∈ ec.target :=
    (hCover z hz).2
  have hBigRegion (z : Off) (hz : z.val ∈ bigBall) : pc z ∈ region e :=
    (hCover z (Metric.ball_subset_closedBall hz)).1
  let βP (j : Fin 3) (q : P) := β j q.val
  have hβMeas (j : Fin 3) : Measurable (βP j) := by
    have hContinuous : Continuous (βP j) :=
      (hβ j).1.continuous.comp (continuous_subtype_val : Continuous (Subtype.val : P → M))
    exact hContinuous.measurable
  have hβRange (j : Fin 3) (q : P) : 0 ≤ βP j q ∧ βP j q ≤ 1 :=
    (hβ j).2.2.2.2.2 q.val
  have hβZero (j : Fin 3) (q : P) (hq : q ∉ Phys) : βP j q = 0 := by
    change β j q.val = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have hInW := (hβ j).2.2.1 hx
    have hInBall : q.val ∈ Φ '' B := hWValue ▸ hInW
    exact hq (Set.image_mono Metric.ball_subset_closedBall hInBall)
  have hLiftAt (j : Fin 3) :=
    hLift (β j) (hβ j).1 (hβ j).2.1 (hβ j).2.2.1 (hβ j).2.2.2.2.1
  choose χ hχDiff hχSupp hχU hχOutside hχDeck using hLiftAt
  have hχGamma (j : Fin 3) (u : Gamma) (z : V) : χ j (u.val.1 z) = χ j z := by
    obtain ⟨i, hValue, _⟩ := hFromDeck u
    calc
      χ j (u.val.1 z) = χ j (ASDAdjoint.deckCoordinates ν i z) := congrArg (χ j) (hValue z)
      _ = χ j z := hχDeck j i z
  have hχOff (j : Fin 3) (z : Off) : χ j z.val = βP j (pc z) :=
    hχU j z.val z.property.1
  have hProfileReturn (j : Fin 3) :=
    OriginalASDAxisMovedScalarReturnsItsSameSupportedNativePiece.the_same_shifted_axis_scalar_and_ordered_jets_return_as_the_original_supported_native_piece
      S hν hGeom hAdj hTan reducible hWeight region readTime hOpenRegion hRegion hTime
      e ATime isCompact_Icc hATime s Gamma hFromDeck hToDeck q₀ k x₀ R rSmall hr hrR hGammaFix
      hClosedU hBox hEcBig hPhysEc hPhysOff (βP j) (χ j)
      (hβMeas j) (hβRange j) (hβZero j) (hχDiff j) (hχSupp j) (hχGamma j) (hχOff j)
      (Xs k) (hXs k) hPhysSrc hBigRegion
  choose Dprofile hDprofilePos hDprofile using hProfileReturn
  let Dall : ℝ := 1 + ∑ j : Fin 3, Dprofile j
  have hDallPos : 0 < Dall := by
    have hSum : 0 ≤ ∑ j : Fin 3, Dprofile j :=
      Finset.sum_nonneg fun j _ => (hDprofilePos j).le
    change 0 < 1 + ∑ j : Fin 3, Dprofile j
    linarith only [hSum]
  have hDle (j : Fin 3) : Dprofile j ≤ Dall :=
    (Finset.single_le_sum (fun i _ => (hDprofilePos i).le) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨Cseed * Dall, mul_pos hCseed hDallPos, ?_⟩
  intro f hf m γ hγ hγSupport hγMove x y hxy
  obtain ⟨p₀, hp₀⟩ := hOffPoint e
  obtain ⟨hSource, hTarget, hForward, hInverse, hTimeShift, hMetric, hShift, hPush⟩ :=
    hf e m
  have hPullClassical := inversePreservesRestrictedMeasure μ (f e m) hSource hTarget hPush
  have hPull (decideTail : DecidablePred (· ∈ tail e m)) :
      MeasurePreserving (@Set.piecewise P (fun _ => P) (tail e m) (f e m).symm id decideTail)
        (μ.restrict (tail e m)) (μ.restrict (region e)) := by
    have hd : decideTail = (fun q => Classical.propDecidable (q ∈ tail e m)) :=
      Subsingleton.elim _ _
    rw [hd]
    exact hPullClassical
  have hBigTail : strip e m ⊆ tail e m := literalStripInsideShiftedTail (region e) (readTime e) m
  have hΓClassical :=
    movedCutoffIsTheSamePiecewisePull (f e m) hSource hTarget hBigTail (βP (mode m)) γ
      hγSupport hγMove
  have hΓ (decideTail : DecidablePred (· ∈ tail e m)) :
      γ = @Set.piecewise P (fun _ => ℝ) (tail e m)
        (βP (mode m) ∘ (f e m).symm) 0 decideTail := by
    have hd : decideTail = (fun q => Classical.propDecidable (q ∈ tail e m)) :=
      Subsingleton.elim _ _
    rw [hd]
    exact hΓClassical
  obtain ⟨Read, Gbase, Gshift, hReadIso, hReadValue, hReadBase, hReadShift, hJets⟩ :=
    hHigh f hf m
  obtain ⟨jets, hJetsZero, hJetsWeak, hJetsBound⟩ := hJets x y hxy
  have hEnergy : 0 ≤ Energy e m x y := by
    change 0 ≤ (∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖ ^ 2 ∂μ) +
      (∑ j : Fin (h+1), ∫ q in small e m, ‖y.val.ofLp j q‖ ^ 2 ∂μ)
    exact add_nonneg
      (Finset.sum_nonneg fun j _ => integral_nonneg fun q => sq_nonneg ‖x.val.ofLp j q‖)
      (Finset.sum_nonneg fun j _ => integral_nonneg fun q => sq_nonneg ‖y.val.ofLp j q‖)
  have hE₀ : 0 ≤ Cseed * Energy e m x y := mul_nonneg hCseed.le hEnergy
  obtain ⟨Pull, hPullSupp, hPullRead, hPullNorm, hPullMatch, hReturn⟩ :=
    hDprofile (mode m) (m : ℝ) (Nat.cast_nonneg m) p₀ hp₀ (f e m) Read
      hSource hTarget hTimeShift (fun z hz ht => hShift z ht hz) hReadIso hReadValue
      hPush (hPull _) Gbase Gshift hReadBase hReadShift
  obtain ⟨patch, hPatch, hSlots, hBound⟩ :=
    hReturn (x.val.ofLp 0) jets hJetsZero hJetsWeak (Cseed * Energy e m x y) hE₀ hJetsBound
  have hDst : {q : P | q ∈ tail e m ∧ readTime e q - (m : ℝ) ∈ ATime} ⊆ strip e m :=
    compactTimeBandInsideLiteralStrip (region e) (readTime e) m
  refine ⟨patch, ?_, ?_, ?_⟩
  · refine hPatch.trans (Filter.Eventually.of_forall fun q => ?_)
    apply congrArg (fun α : P → ℝ => α q • x.val.ofLp 0 q)
    exact (hΓ _).symm
  · intro j
    filter_upwards [hSlots j] with q hq hqOutside
    exact hq (fun h => hqOutside (hDst h))
  · change ‖patch‖ ^ 2 ≤ (Cseed * Dall) * Energy e m x y
    calc
      ‖patch‖ ^ 2 ≤ Dprofile (mode m) * (Cseed * Energy e m x y) := hBound
      _ = (Cseed * Dprofile (mode m)) * Energy e m x y := by
        rw [← mul_assoc, mul_comm (Dprofile (mode m)) Cseed]
      _ ≤ (Cseed * Dall) * Energy e m x y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDle (mode m)) hCseed.le) hEnergy

end KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisProfilesSupplyTheFiniteNativeReturn
