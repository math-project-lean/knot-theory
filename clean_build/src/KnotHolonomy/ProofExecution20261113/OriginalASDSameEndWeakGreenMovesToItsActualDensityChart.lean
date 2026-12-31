import KnotHolonomy.ProofExecution20261113.OriginalASDEachPhysicalEndColorHasTheSameSupportedWeakGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDEndColorsReadTheSameWeightedFullCoverFibers
import KnotHolonomy.ProofExecution20261113.OriginalASDEndChartAveragedTestsAreActualNativeBandCores
import KnotHolonomy.ProofExecution20261113.OriginalASDSameFullCoverHasItsActualReciprocalWeightCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

open scoped Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameEndWeakGreenMovesToItsActualDensityChart

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1280:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1280_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_34aa17ef2755_B1280_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem weighted_band_embedding {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (i : X → Y) (hi : MeasurableEmbedding i)
    (μ : Measure Y) (W : Set Y) (hW : MeasurableSet W) (ρ : Y → ℝ≥0∞)
    (hRange : (μ.restrict W).restrict (Set.range i) = μ.restrict W) :
    MeasurePreserving i (((μ.comap i).withDensity (ρ ∘ i)).restrict (i ⁻¹' W))
      ((μ.restrict W).withDensity ρ) := by
  have hBase : MeasurePreserving i ((μ.restrict W).comap i) (μ.restrict W) :=
    ⟨hi.measurable, (hi.map_comap _).trans hRange⟩
  refine ⟨hi.measurable,?_⟩
  rw [restrict_withDensity (hi.measurable hW), ← hi.comap_restrict μ W]
  apply Measure.ext
  intro A hA
  rw [hi.map_apply, withDensity_apply _ (hi.measurable hA), withDensity_apply _ hA]
  exact hBase.setLIntegral_comp_preimage_emb hi ρ A

private theorem same_l2_value_on_embedding {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup A]
    (i : X → Y) (hi : MeasurableEmbedding i)
    {m : Measure X} {n : Measure Y} (h : MeasurePreserving i m n)
    (f : X → A) (hf : MemLp f 2 m) :
    ∃ F : Lp A 2 n, (fun x => F (i x)) =ᵐ[m] f := by
  let g := Function.extend i f fun _ => 0
  have hg : g ∘ i = f := funext (hi.injective.extend_apply f (fun _ => 0))
  have hgLp : MemLp g 2 n := by
    rw [← h.map_eq, hi.memLp_map_measure_iff, hg]
    exact hf
  refine ⟨hgLp.toLp g,?_⟩
  filter_upwards [h.quasiMeasurePreserving.ae_eq_comp hgLp.coeFn_toLp] with x hx
  exact hx.trans (congrFun hg x)

private theorem integral_restrict_eq_of_zero_outside {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (D : Set X) (hD : MeasurableSet D) (f : X → ℝ)
    (h : ∀ x, x ∉ D → f x = 0) :
    (∫ x, f x ∂(μ.restrict D)) = ∫ x, f x ∂μ := by
  rw [← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx, h x hx]

private theorem same_localized_pairing {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (i : X → Y) (hi : MeasurableEmbedding i) {m : Measure X} {n : Measure Y}
    (W : Set Y) (hW : MeasurableSet W)
    (hPres : MeasurePreserving i (m.restrict (i ⁻¹' W)) n)
    (f : X → A) (F : Lp A 2 n)
    (hf : (fun x => F (i x)) =ᵐ[m.restrict (i ⁻¹' W)] f)
    (g : Y → A) (hg : ∀ x, i x ∉ W → g (i x) = 0) :
    (∫ y, inner ℝ (F y) (g y) ∂n) = ∫ x, inner ℝ (f x) (g (i x)) ∂m := by
  calc
    _ = ∫ x, inner ℝ (F (i x)) (g (i x)) ∂(m.restrict (i ⁻¹' W)) :=
      (hPres.integral_comp hi (fun y => inner ℝ (F y) (g y))).symm
    _ = ∫ x, inner ℝ (f x) (g (i x)) ∂(m.restrict (i ⁻¹' W)) := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      exact congrArg (fun a => inner ℝ a (g (i x))) hx
    _ = _ := integral_restrict_eq_of_zero_outside m _ (hi.measurable hW) _
      (fun x hx => by rw [hg x hx, inner_zero_right])

run_cmd recordBoundary "EXACT_WEIGHTED_BAND_EMBEDDING_AND_PAIRING"

private abbrev V4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev DeckGroup := (V4 ≃ₗᵢ[ℝ] V4) × (Ad ≃ₗᵢ[ℝ] Ad)

private theorem average_smooth_in_original_open_support
    (Gamma : Subgroup DeckGroup) [Fintype Gamma] {W : Set V4}
    (hW : ∀ h : Gamma, MapsTo (h.val.1 : V4 → V4) W W)
    (v : V4 → Ad) (hv : ContDiff ℝ ∞ v) (hvK : HasCompactSupport v)
    (hvW : tsupport v ⊆ W) :
    let avg := fun x => (Fintype.card Gamma : ℝ)⁻¹ •
      ∑ h : Gamma, h.val.2 (v (h.val.1.symm x))
    ContDiff ℝ ∞ avg ∧ HasCompactSupport avg ∧ tsupport avg ⊆ W := by
  intro avg
  have hSmooth : ContDiff ℝ ∞ avg := by
    apply ContDiff.const_smul
    exact ContDiff.sum fun h _ =>
      h.val.2.toLinearIsometry.toContinuousLinearMap.contDiff.comp
        (hv.comp h.val.1.symm.toLinearIsometry.toContinuousLinearMap.contDiff)
  let K : Set V4 := ⋃ h : Gamma, (h.val.1 : V4 → V4) '' tsupport v
  have hK : IsCompact K := isCompact_iUnion fun h => hvK.image h.val.1.continuous
  have hSupp : tsupport avg ⊆ K := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    by_contra hn
    apply hx
    have hz (h : Gamma) : v (h.val.1.symm x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hy
      exact hn (Set.mem_iUnion.mpr ⟨h, h.val.1.symm x, hy, h.val.1.apply_symm_apply x⟩)
    simp [avg, hz]
  refine ⟨hSmooth,hK.of_isClosed_subset (isClosed_tsupport avg) hSupp,?_⟩
  intro x hx
  obtain ⟨h,y,hy,rfl⟩ := Set.mem_iUnion.mp (hSupp hx)
  exact hW h (hvW hy)

run_cmd recordBoundary "FINITE_NATIVE_DECK_AVERAGE_KEEPS_OPEN_SUPPORT"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_actual_end_green_test_is_the_same_local_density_weighted_adjoint_equation :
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
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let Δ := scalarNativeDeltaCore S.bundle J g Aref Dref;
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore S.bundle J S.atlas g S.measure Aref Dref 0 2;
  let ad0 := ASDAdjoint.AdjointModel;
  let adjFib := ASDAdjoint.Fiber S.bundle;
  let tanFib := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad0 →L[ℝ] ad0;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad0 adjFib q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad0 adjFib a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) tanFib a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) tanFib q).symmL ℝ q))) →
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) → S.BoundaryIsFlat →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let physVol := fun e : Bool => Measure.comap (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∀ (e : Bool) (hν : 0 < (ν : ℝ)) (z₀ : Circle),
          let Kb := ASDGeometry.endKnot (K := K) e;
          let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
          let μ := patchedConeMeasure Kb (ν : ℝ);
          let EndR := Lp Color 2 μ;
          let EndH := FixedCone.H Kb (ν : ℝ);
          let A := (S.boundary e).val;
          let hA := (S.boundary e).property.1;
          let hreg := (S.boundary e).property.2;
          let T := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
          let V := lp (fun _ : ℕ => ℂ) 2;
          let dt := (volume : Measure ℝ);
          let L := Lp V 2 dt;
          let paired := fun (x₀ x₁ y₀ y₁ : Color) =>
            ((inner ℝ x₀ y₀ + inner ℝ x₁ y₁ : ℝ) : ℂ) +
              Complex.I * ((inner ℝ x₀ y₁ - inner ℝ x₁ y₀ : ℝ) : ℂ);
          ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
            (C : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)) (ι : EndR →ₗᵢ[ℝ] EndH),
            (∀ f : EndR, (fun y : B => ι f y) =ᵐ[μ] fun y => FixedCone.zeroFormInclusion (f y)) →
            (∀ j : ℕ, 0 ≤ freq e j) →
            (∀ x : V, C ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(C x).snd,(C x).fst)) →
            IsClosed (T.graph : Set (EndH × EndH)) →
            (∀ x a y z : EndH, (x,a) ∈ T.graph → (y,z) ∈ T.graph →
              inner ℝ a y = inner ℝ x z) →
            let W := WithLp 2 (EndH × EndH);
            let includePair : V → W := fun v => WithLp.toLp 2 (ι (C v).fst, ι (C v).snd);
            let pairGraph : W → W → Prop := fun x y =>
              (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph;
            (∀ j : ℕ, ∃ h : W, pairGraph (includePair (b j)) h ∧
              pairGraph h (includePair (((freq e j : ℂ)^2) • b j))) →
            ∀ (TB : V →ₗ.[ℂ] V),
              (∀ x y : V, (x,y) ∈ TB.graph ↔
                ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
              (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
              let F := scalarFourierModes b;
              let q := normalWeight freq e;
              let τ := normalTimeFrequency;
              let ang := fun a : ℝ × ℕ => freq e a.2;
              let δ := S.delta false;
              ∀ (T0 Tt Ttt Tww Bop : L →L[ℂ] L),
                (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (q a : ℂ)⁻¹ * F f a) →
                (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
                  fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Bop f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
                ∃ (Full : Fin 2 → L →L[ℝ] Lp Color 2 (μ.prod dt))
                  (Local : Fin 2 → L →L[ℝ] Lp Color 2 (physVol e)),
                  (∀ (j : Fin 2) (f : L), ‖Local j f‖ ≤ ‖Full j f‖ ∧ ‖Full j f‖ ≤ ‖f‖) ∧
                  (∀ f : L, ∀ᵐ t : ℝ ∂dt,
                    ((fun y : B => (C (f t)).fst y) =ᵐ[μ] fun y => Full 0 f (y,t)) ∧
                    ((fun y : B => (C (f t)).snd y) =ᵐ[μ] fun y => Full 1 f (y,t))) ∧
                  (∀ (j : Fin 2) (f : L),
                    (fun z : Cyl e => Local j f (cyl e z)) =ᵐ[cylVol e]
                      fun z => Full j f (z.1,z.2.val)) ∧
                  let read := fun (q : P) (x : ASDAdjoint.Fiber S.bundle q) =>
                    (idColor (originalActualAdjointEndCoefficient S.bundle e q x) : Color);
                  let u := fun (s : Core) (q : region e) => read q.val (s.val.val q.val 0);
                  let ustar := fun (s : Core) (q : region e) =>
                    read q.val (φ q.val • Δ (fun p : P => (φ p)⁻¹ • s.val.val p) q.val 0);
                  (∀ (a b : ℝ), 1 < a → a ≤ b →
                    ∀ (s₀ s₁ : Core),
                      (∀ q : region e, readTime e q.val ∉ Set.Icc a b →
                        s₀.val.val q.val 0 = 0 ∧ s₁.val.val q.val 0 = 0) →
                    MemLp (u s₀) 2 (physVol e) ∧ MemLp (u s₁) 2 (physVol e) ∧
                    MemLp (ustar s₀) 2 (physVol e) ∧ MemLp (ustar s₁) 2 (physVol e) ∧
                    ∀ f : L,
                      let left := fun q : region e =>
                        paired (Local 0 (Bop f) q) (Local 1 (Bop f) q) (u s₀ q) (u s₁ q);
                      let right := fun q : region e =>
                        paired (Local 0 (T0 f) q) (Local 1 (T0 f) q) (ustar s₀ q) (ustar s₁ q);
                      Integrable left (physVol e) ∧ Integrable right (physVol e) ∧
                      (∫ q : region e, left q ∂(physVol e)) =
                        ∫ q : region e, right q ∂(physVol e)) ∧
                  (∀ (Kphys : Set P), IsClosed Kphys →
                    ∀ (a b : ℝ), 1 < a → a ≤ b →
                    ∀ s : Core,
                      (∀ p : P, p ∉ Kphys → s.val.val p = 0) →
                      (∀ q : region e, readTime e q.val ∉ Icc a b → s.val.val q.val 0 = 0) →
                      (∀ q : region e, q.val ∉ Kphys → u s q = 0 ∧ ustar s q = 0) ∧
                      MemLp (u s) 2 (physVol e) ∧ MemLp (ustar s) 2 (physVol e) ∧
                      ∀ (D : Set (region e : Set P)), MeasurableSet D →
                        (∀ q : region e, q.val ∈ Kphys → q ∈ D) →
                        ∀ (f : L) (j : Fin 2),
                          let left := fun q : region e =>
                            inner ℝ (Local j (Bop f) q) (u s q);
                          let right := fun q : region e =>
                            inner ℝ (Local j (T0 f) q) (ustar s q);
                          Integrable left (physVol e) ∧ Integrable right (physVol e) ∧
                          (∫ q : region e, left q ∂((physVol e).restrict D)) =
                            ∫ q : region e, right q ∂((physVol e).restrict D)) ∧
                  (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q : P, 0 < φ q) →
                  ∀ (s : Completion.Surface disk) (basePoint : P),
                    let V4 := Model 4;
                    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
                    let ad := ASDAdjoint.AdjointModel;
                    let Cb := S.atlas.charts s;
                    let U := ASDGeometry.uniformizingSource G ν Cb.chart;
                    let F := ASDGeometry.uniformizingMap G ν Cb.chart;
                    let off := ASDAdjoint.OffAxisSource (G := G) ν Cb.chart;
                    let pc := fun z : off => ASDAdjoint.coverPoint ν Cb.chart z;
                    let ec := originalComplementAdaptedChart G Cb.chart basePoint;
                    let ht := actualCompletedHeight disk;
                    ∀ (W : Set V4), IsOpen W → IsCompact (closure W) → closure W ⊆ U →
                      (∀ x ∈ closure W, 1 < ht (F x)) →
                      (∀ z : off, z.val ∈ closure W → pc z ∈ region e ∧ pc z ∈ ec.target) →
                      ∀ (w : V4 → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
                        (∀ z : off, w z.val = φ (pc z)) →
                      ∀ (Gamma : Subgroup ((V4 ≃ₗᵢ[ℝ] V4) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
                        (∀ h : Gamma, MapsTo (h.val.1 : V4 → V4) U U ∧
                          MapsTo (h.val.1 : V4 → V4) W W) →
                        let IsActual := fun (h : Gamma) (k : ℤ) =>
                          (∀ x : V4, h.val.1 x = ASDAdjoint.deckCoordinates ν k x) ∧
                          (∀ v : ad, h.val.2 v = Cb.isotropy k v);
                        (∀ h : Gamma, ∃ k : ℤ, IsActual h k) →
                        (∀ k : ℤ, ∃ h : Gamma, IsActual h k) →
                        (∀ (z : off) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
                        let ρ := fun x : V4 => ENNReal.ofReal
                          (originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) x);
                        let μW := ((volume : Measure V4).restrict W).withDensity ρ;
                        let ZR := {z : off // pc z ∈ region e};
                        let p := fun z : ZR => (⟨pc z.val,z.property⟩ : region e);
                        let pos := fun z : ZR => z.val.val;
                        let μZ := ((volume : Measure V4).comap pos).withDensity (ρ ∘ pos);
                        let avg := fun (v : V4 → ad) x =>
                          (Fintype.card Gamma : ℝ)⁻¹ •
                            ∑ h : Gamma, h.val.2 (v (h.val.1.symm x));
                        let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
                        let EndA := ad →L[ℝ] ad;
                        let mi := fun (M : Mat) => @Inv.inv Mat Matrix.inv M;
                        ∃ (Read : ZR → Color ≃ₗᵢ[ℝ] ad)
                          (gram : V4 → Mat) (lower : Fin 4 → V4 → EndA) (zero : V4 → EndA),
                          (∀ (z : ZR) (a : ASDAdjoint.Fiber S.bundle (pc z.val)),
                            Read z (read (pc z.val) a) = Cb.fiberIsometry z.val a) ∧
                          ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, Matrix.PosDef (gram x)) ∧
                          (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
                          let Pcover := fun (v : V4 → ad) (x : V4) =>
                            -(∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j •
                              fderiv ℝ (fun y => fderiv ℝ v y (dir j)) x (dir i)) +
                            (∑ i : Fin 4, lower i x (fderiv ℝ v x (dir i))) + zero x (v x);
                          (∀ (T : ASDAdjoint.CovariantTensor S.bundle 0) (v : V4 → ad),
                            CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ v U →
                            (∀ z : off, v z.val = Cb.fiberIsometry z (T (pc z) 0)) →
                            ∀ z : off, Cb.fiberIsometry z ((φ (pc z))⁻¹ •
                              Δ (fun q => φ q • T q) (pc z) 0) = Pcover v z.val) ∧
                          let Qstar := fun (v : V4 → ad) (x : V4) =>
                            (w x)^2 • Pcover (fun y => ((w y)⁻¹)^2 • v y) x;
                          ∀ (f : L) (j : Fin 2), ∃ uG yG : Lp ad 2 μW,
                            (fun z : ZR => uG (pos z)) =ᵐ[μZ.restrict (pos ⁻¹' W)]
                              (fun z : ZR => Read z (Local j (T0 f) (p z))) ∧
                            (fun z : ZR => yG (pos z)) =ᵐ[μZ.restrict (pos ⁻¹' W)]
                              (fun z : ZR => Read z (Local j (Bop f) (p z))) ∧
                            ∀ v : V4 → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                              HasCompactSupport (avg v) ∧ tsupport (avg v) ⊆ W ∧
                              (∫ x : V4, inner ℝ (uG x) (Qstar (avg v) x) ∂μW) =
                                ∫ x : V4, inner ℝ (yG x) (avg v x) ∂μW) := by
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
  letI : BorelSpace P := ⟨rfl⟩
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Color idColor J g Aref Dref Δ φ Core
    ad0 adjFib tanFib AdjMap TanMap hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime physVol
  obtain ⟨cyl,hPoint,hReadTime,hVol,hPhysical⟩ :=
    OriginalASDEachPhysicalEndColorHasTheSameSupportedWeakGreenPairing.the_same_original_physical_end_green_law_holds_for_each_supported_real_test
      S hGeom hReg hFlat region readTime hOpen hRegion hTime
  refine ⟨cyl,hPoint,hReadTime,hVol,?_⟩
  intro e hν z₀ Kb B μ EndR EndH A hA hreg T V dt L paired
    basis freq C ι hι hFreq hRot hClosed hSym W includePair pairGraph hModes TB hTB hFinite
    F q τ ang δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  obtain ⟨Full,Local,hNorm,hFull,hLocal,hComplexGreen,hRealGreen⟩ :=
    hPhysical e hν z₀ basis freq C ι hι hFreq hRot hClosed hSym hModes TB hTB hFinite
      T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  refine ⟨Full,Local,hNorm,hFull,hLocal,?_⟩
  intro read u ustar
  refine ⟨hComplexGreen,hRealGreen,?_⟩
  run_tac liftM (recordBoundary "SAME_ORIGINAL_END_COLORS_AND_GREEN_FUNCTIONAL")
  intro hWeight hWeightPos s basePoint V4 Mat ad Cb U Fcover off pc ec ht
    Wband hW hWcompact hWU hAbove hEndCover w hw hwPos hwRead
    Gamma iGamma hMaps IsActual hFromDeck hToDeck hFree ρ μW ZR p pos μZ avg dir EndA mi
  letI : Fintype Gamma := iGamma
  have hRegionEnd (q : P) (hq : q ∈ region e) := (hRegion e q).mp hq
  obtain ⟨_hMeasured, hFrame⟩ :=
    OriginalASDEndColorsReadTheSameWeightedFullCoverFibers.the_same_actual_end_colors_pull_back_with_the_original_cover_density
      S hGeom s basePoint e (region e) (hOpen e) hRegionEnd
  obtain ⟨Read,hRead,_hContinuous,hPullLp,_hPullEq,hPair⟩ :=
    hFrame Gamma (fun h => (hMaps h).1) hFromDeck hToDeck hFree
  have hOffOpen : IsOpen (off : Set V4) := original_off_axis_source_isOpen G ν Cb.chart
  have hPC : Continuous pc := by
    have hFCont : ContinuousOn Fcover U := fun x hx =>
      (actual_original_uniformizing_map_continuousAt G ν Cb.chart x hx).continuousWithinAt
    exact (hFCont.comp_continuous continuous_subtype_val (fun z : off => z.property.1)).subtype_mk
      (fun z : off => z.property.2)
  have hZR : MeasurableSet (pc ⁻¹' region e) :=
    hPC.measurable ((hOpen e).measurableSet)
  have hPos : MeasurableEmbedding pos :=
    (MeasurableEmbedding.subtype_coe hOffOpen.measurableSet).comp
      (MeasurableEmbedding.subtype_coe hZR)
  have hPosMem (z : ZR) : pos z ∈ U := z.val.property.1
  let AX : Set V4 := {x | ASDGeometry.normalProjection x = 0}
  have hNull : (volume : Measure V4) AX = 0 :=
    (OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis.the_actual_deleted_axis_does_not_change_the_measured_weak_first_chart_jets.{0}).1
  have hRangeBand : Set.range pos ∩ Wband = Wband \ AX := by
    ext x
    constructor
    · rintro ⟨⟨z,rfl⟩,hx⟩
      refine ⟨hx,?_⟩
      have hz : pos z ∈ ASDAdjoint.OffAxisSource (G := G) ν Cb.chart := z.val.property
      rw [original_off_axis_source_eq] at hz
      exact hz.2
    · rintro ⟨hx,hAx⟩
      have hxQ : x ∈ closure Wband := subset_closure hx
      have hxOff : x ∈ off := by
        change x ∈ ASDAdjoint.OffAxisSource (G := G) ν Cb.chart
        rw [original_off_axis_source_eq]
        exact ⟨hWU hxQ,hAx⟩
      let z : off := ⟨x,hxOff⟩
      exact ⟨⟨⟨z,(hEndCover z hxQ).1⟩,rfl⟩,hx⟩
  have hSameRestriction :
      ((volume : Measure V4).restrict Wband).restrict (Set.range pos) =
        (volume : Measure V4).restrict Wband := by
    rw [Measure.restrict_restrict hPos.measurableSet_range, hRangeBand]
    apply Measure.restrict_congr_set
    have hNoAxis : ∀ᵐ x ∂(volume : Measure V4), x ∉ AX := by
      rw [ae_iff]
      have hBad : {x : V4 | ¬ (x ∉ AX)} = AX := by
        ext x
        exact not_not
      rw [hBad]
      exact hNull
    filter_upwards [hNoAxis] with x hx
    change (x ∈ Wband ∧ x ∉ AX) = (x ∈ Wband)
    exact propext ⟨And.left, fun hw => ⟨hw,hx⟩⟩
  have hPres : MeasurePreserving pos (μZ.restrict (pos ⁻¹' Wband)) μW :=
    weighted_band_embedding pos hPos volume Wband hW.measurableSet ρ hSameRestriction
  run_tac liftM (recordBoundary "SAME_NESTED_CHART_MEASURE_ON_ORIGINAL_BAND")
  obtain ⟨gc,Bcov,_hConnection,_hMetric,hFields⟩ :=
    OriginalASDSameFullCoverHasItsActualReciprocalWeightCoefficients.the_same_full_cover_operator_has_the_original_reciprocal_weight_and_coefficients
      S hGeom hWeight hWeightPos s w hw hwPos hwRead
  run_tac liftM (recordBoundary "SAME_B1276_COEFFICIENT_PROVIDER_APPLIED")
  let gram : V4 → Mat := fun x i j =>
    gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j))
  let Γ := fun (i j k : Fin 4) (x : V4) =>
    (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k
  let I := ContinuousLinearMap.id ℝ ad
  let Bφ := fun (i : Fin 4) (x : V4) =>
    Bcov x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • I
  let lower : Fin 4 → V4 → EndA := fun k x =>
    -∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j •
      (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I)
  let zero : V4 → EndA := fun x =>
    -∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j •
      (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) -
        ∑ k : Fin 4, (Γ i j k x) • Bφ k x)
  obtain ⟨hGram,hGPos,hLower,hZero,hPrimal,_hRLower,_hRZero,hRecip,hRSupport,hRecipRead⟩ := hFields
  refine ⟨Read,gram,lower,zero,hRead,hGram,hGPos,hLower,hZero,?_⟩
  intro Pcover
  refine ⟨hPrimal,?_⟩
  intro Qstar
  run_tac liftM (recordBoundary "SAME_PRIMAL_OPERATOR_AND_COEFFICIENTS_SELECTED")
  have hDeckClosure (h : Gamma) : MapsTo (h.val.1 : V4 → V4) (closure Wband) (closure Wband) :=
    (hMaps h).2.closure_of_continuousOn h.val.1.continuous.continuousOn
  obtain ⟨hImage,lo,hi,hLo,hLe,_hHeight,hBand⟩ :=
    OriginalASDEndChartAveragedTestsAreActualNativeBandCores.the_same_averaged_end_chart_tests_descend_to_the_actual_native_band_cores
      S hGeom hAdj hTan s (closure Wband) hWcompact hWU hAbove
  obtain ⟨_c,_hc,hCore⟩ := hBand Gamma hDeckClosure hToDeck
  let Kphys : Set P := (Subtype.val : P → Completion.Ambient disk) ⁻¹' (Fcover '' closure Wband)
  have hKphys : IsClosed Kphys := by
    letI := G.ambientT2
    exact hImage.isClosed.preimage continuous_subtype_val
  let D : Set (region e : Set P) := (Subtype.val : region e → P) ⁻¹' ec.target
  have hD : MeasurableSet D := (ec.open_target.preimage continuous_subtype_val).measurableSet
  have hDK (a : region e) (hK : a.val ∈ Kphys) : a ∈ D := by
    obtain ⟨x,hx,he⟩ := hK
    have hoff : x ∈ off := by
      refine ⟨hWU hx,?_⟩
      change Fcover x ∉ Set.range (Completion.surfaceMap disk)
      rw [he]
      exact a.val.property
    let z : off := ⟨x,hoff⟩
    have hz : pc z = a.val := Subtype.ext he
    change a.val ∈ ec.target
    rw [← hz]
    exact (hEndCover z hx).2
  have hTimeEq (a : region e) : readTime e a.val = ht a.val.val := by
    obtain ⟨z,hz,hgt,he⟩ := hRegionEnd a.val a.property
    rw [← he,hTime e z hz hgt]
    exact (actualCompletedHeight_openEnd disk e z).symm
  run_tac liftM (recordBoundary "SAME_NATIVE_BAND_CORE_SUPPORT_AND_RECIPROCAL_COEFFICIENTS")
  intro f j
  let ux : ZR → ad := fun z => Read z (Local j (T0 f) (p z))
  let yx : ZR → ad := fun z => Read z (Local j (Bop f) (p z))
  have hUx : MemLp ux 2 μZ := (hPullLp _ (Lp.memLp (Local j (T0 f)))).1
  have hYx : MemLp yx 2 μZ := (hPullLp _ (Lp.memLp (Local j (Bop f)))).1
  obtain ⟨uG,huG⟩ := same_l2_value_on_embedding pos hPos hPres ux (hUx.restrict _)
  obtain ⟨yG,hyG⟩ := same_l2_value_on_embedding pos hPos hPres yx (hYx.restrict _)
  run_tac liftM (recordBoundary "SAME_LOCAL_COLOR_L2_REPRESENTATIVES_ON_WEIGHTED_BAND")
  refine ⟨uG,yG,huG,hyG,?_⟩
  intro v hv hvC hvW
  obtain ⟨hAvg,hAvgComp,hAvgSupp⟩ :=
    average_smooth_in_original_open_support Gamma (fun h => (hMaps h).2) v hv hvC hvW
  obtain ⟨_hTheta,_hThetaComp,_hThetaSupp,hAvgVal,_hDeck,a,_ha,hPointZero,hTimeZero,hAvgRead,_hJet⟩ :=
    hCore v hv (hvW.trans subset_closure)
  have hCoreTime (q : region e) (hq : readTime e q.val ∉ Icc lo hi) :
      a.val.val q.val 0 = 0 := by
    rw [hTimeEq q] at hq
    rw [hTimeZero q.val hq, zero_apply]
  have hCall := hRealGreen Kphys hKphys lo hi hLo hLe a hPointZero hCoreTime
  obtain ⟨_hTestSupp,hU,hUStar,hGreen⟩ := hCall
  run_tac liftM (recordBoundary "SAME_NATIVE_CORE_REAL_TEST_GREEN")
  have hSmoothA : CovariantSobolev.SmoothTensor ad a.val.val := a.val.property.1
  have hActual (z : off) : avg v z.val = Cb.fiberIsometry z (a.val.val (pc z) 0) :=
    (hAvgVal z.val).symm.trans (hAvgRead z).symm
  have hPrimalRead (z : ZR) : Read z (u a (p z)) = avg v (pos z) :=
    (hRead z _).trans (hActual z.val).symm
  have hReciprocalRead (z : ZR) : Read z (ustar a (p z)) = Qstar (avg v) (pos z) :=
    (hRead z _).trans ((hRecipRead a.val.val (avg v) hSmoothA hAvg.contDiffOn hActual z.val).trans
      (hRecip (avg v) hAvg.contDiffOn (pos z) (hPosMem z)))
  run_tac liftM (recordBoundary "SAME_ACTUAL_PRIMAL_AND_RECIPROCAL_FIBER_VALUES")
  have hQOutside (z : ZR) (hz : pos z ∉ Wband) : Qstar (avg v) (pos z) = 0 := by
    have vanishes {q : V4 → ad} (hq : tsupport q ⊆ tsupport (avg v)) : q (pos z) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (hAvgSupp (hq h)))
    have hZeroAt := vanishes (hRSupport (avg v) hAvg).2
    exact (hRecip (avg v) hAvg.contDiffOn (pos z) (hPosMem z)).symm.trans hZeroAt
  have hUIntegral := (hPair (Local j (T0 f)) (ustar a) (Lp.memLp (Local j (T0 f))) hUStar).2
  change (∫ z : ZR, inner ℝ (ux z) (Read z (ustar a (p z))) ∂μZ) =
    ∫ q : region e, inner ℝ (Local j (T0 f) q) (ustar a q) ∂((physVol e).restrict D) at hUIntegral
  have hYIntegral := (hPair (Local j (Bop f)) (u a) (Lp.memLp (Local j (Bop f))) hU).2
  change (∫ z : ZR, inner ℝ (yx z) (Read z (u a (p z))) ∂μZ) =
    ∫ q : region e, inner ℝ (Local j (Bop f) q) (u a q) ∂((physVol e).restrict D) at hYIntegral
  run_tac liftM (recordBoundary "SAME_TWO_REAL_PAIRINGS_TYPED_ON_THE_ORIGINAL_CHART")
  have hEq := (hGreen D hD hDK f j).2.2
  refine ⟨hAvgComp,hAvgSupp,?_⟩
  calc
    _ = ∫ z : ZR, inner ℝ (ux z) (Qstar (avg v) (pos z)) ∂μZ :=
      same_localized_pairing pos hPos Wband hW.measurableSet hPres ux uG huG (Qstar (avg v)) hQOutside
    _ = ∫ z : ZR, inner ℝ (ux z) (Read z (ustar a (p z))) ∂μZ :=
      integral_congr_ae (ae_of_all _ fun z =>
        congrArg (inner ℝ (ux z)) (hReciprocalRead z).symm)
    _ = ∫ q : region e, inner ℝ (Local j (T0 f) q) (ustar a q) ∂((physVol e).restrict D) :=
      hUIntegral
    _ = ∫ q : region e, inner ℝ (Local j (Bop f) q) (u a q) ∂((physVol e).restrict D) :=
      hEq.symm
    _ = ∫ z : ZR, inner ℝ (yx z) (Read z (u a (p z))) ∂μZ := hYIntegral.symm
    _ = ∫ z : ZR, inner ℝ (yx z) (avg v (pos z)) ∂μZ :=
      integral_congr_ae (ae_of_all _ fun z =>
        congrArg (inner ℝ (yx z)) (hPrimalRead z))
    _ = _ := (same_localized_pairing pos hPos Wband hW.measurableSet hPres yx yG hyG (avg v)
      (fun z hz => image_eq_zero_of_notMem_tsupport (fun hs => hz (hAvgSupp hs)))).symm

run_cmd recordBoundary "ACTUAL_DENSITY_GREEN_READY"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameEndWeakGreenMovesToItsActualDensityChart
