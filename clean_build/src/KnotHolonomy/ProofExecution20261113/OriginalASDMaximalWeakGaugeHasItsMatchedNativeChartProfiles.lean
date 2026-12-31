import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualRegularNormalizedCores
import KnotHolonomy.ProofExecution20261113.OriginalASDMaximalWeakGaugeGivesItsActualAxisNormalizedCores
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactCovariantGaugeJetsGiveTheirActualMixedOrderedProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeakEndJetsHaveTheirActualWeightedTests
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisWeakEndJetsRestrictWithTheirActualTests

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.FullContracts20261013.ASDSectors Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise Manifold
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMaximalWeakGaugeHasItsMatchedNativeChartProfiles

universe u

private abbrev GaugeZ := Model 4
private abbrev GaugeX := ASDWeightedGauge.EndModel
private abbrev GaugeWord (k : ℕ) := Fin k → Fin 4
private abbrev openGaugeBall (r : ℝ) : Set GaugeZ := Metric.ball 0 r
private abbrev closedGaugeBall (r : ℝ) : Set GaugeZ := Metric.closedBall 0 r

def windowMeasure (ρ : GaugeZ → ℝ) (r : ℝ) : Measure GaugeZ :=
  ((volume : Measure GaugeZ).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict (openGaugeBall r)
private abbrev ordinaryDirection (i : Fin 4) : GaugeZ := EuclideanSpace.single i (1 : ℝ)

private abbrev ordinaryDerivatives {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : List (Fin 4)) (f : GaugeZ → F) : GaugeZ → F :=
  word.foldr (fun i v z => fderiv ℝ v z (ordinaryDirection i)) f
private def mixedExponent (m : ℕ) (word : List (Fin 4)) : ℝ≥0∞ :=
  if word.length + 4 ≤ m then ∞ else if word.length + 2 ≤ m then 8 else
    if word.length + 1 ≤ m then 4 else 2

structure SourceProfiles (m : ℕ) (ρ : GaugeZ → ℝ) (r : ℝ) where
  approximants : ℕ → GaugeZ → GaugeX
  value : GaugeZ → GaugeX
  jet : List (Fin 4) → GaugeZ → GaugeX
  globallySmooth : ∀ n, ContDiff ℝ ∞ (approximants n)
  compact : ∀ n, HasCompactSupport (approximants n)
  support : ∀ n, tsupport (approximants n) ⊆ openGaugeBall (4*r)
  valueContinuous : ContinuousOn value (openGaugeBall (4*r))
  uniform : TendstoUniformlyOn approximants value atTop (closedGaugeBall r)
  zeroJet : jet [] =ᵐ[windowMeasure ρ (4*r)] value
  mixed : ∀ w, w.length ≤ m →
    let p := mixedExponent m w
    let μ := windowMeasure ρ (4*r)
    MemLp (jet w) p μ ∧
    (∀ n, MemLp (ordinaryDerivatives w (approximants n)) p μ) ∧
    Tendsto (fun n => eLpNorm (fun z => ordinaryDerivatives w (approximants n) z - jet w z)
      p μ) atTop (𝓝 0)
structure RecipientWeakProfile (m : ℕ) (ρ : GaugeZ → ℝ) (r : ℝ)
    (off : Set GaugeZ) (source : SourceProfiles m ρ r)
    (tensorRead : ∀ k : ℕ, GaugeWord k → GaugeZ → GaugeX) where
  connection : Fin 4 → GaugeZ → GaugeX →L[ℝ] GaugeX
  gamma : GaugeZ → Fin 4 → Fin 4 → Fin 4 → ℝ
  connectionSmooth : ∀ i, ContDiffOn ℝ ∞ (connection i) (openGaugeBall (4*r))
  gammaSmooth : ContDiffOn ℝ ∞ gamma (openGaugeBall (4*r))
  slots : ∀ k : ℕ, GaugeWord k → Lp GaugeX 2 (windowMeasure ρ r)
  readSlots : ∀ k, k ≤ m → ∀ w, (slots k w : GaugeZ → GaugeX) =ᵐ[windowMeasure ρ r] tensorRead k w
  zeroSlot : (slots 0 Fin.elim0 : GaugeZ → GaugeX) =ᵐ[windowMeasure ρ r] source.value
  tests : ∀ k, k < m → ∀ i (w : GaugeWord k) (v : GaugeZ → GaugeX),
    ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ openGaugeBall r ∩ off →
    let δρ := fun z => fderiv ℝ v z (ordinaryDirection i) +
      (fderiv ℝ ρ z (ordinaryDirection i) / ρ z) • v z
    let correction := fun z => connection i z (slots k w z) -
      ∑ l : Fin k, ∑ j : Fin 4, gamma z i (w l) j • slots k (Function.update w l j) z
    (∫ z, inner ℝ (slots (k+1) (Fin.cons i w) z) (v z) ∂windowMeasure ρ r) =
      -(∫ z, inner ℝ (slots k w z) (δρ z) ∂windowMeasure ρ r) +
      (∫ z, inner ℝ (correction z) (v z) ∂windowMeasure ρ r)

private theorem windowMeasure_weighted (ρ : GaugeZ → ℝ) (r : ℝ) :
    windowMeasure ρ r = ((volume : Measure GaugeZ).restrict (openGaugeBall r)).withDensity
      (fun z => ENNReal.ofReal (ρ z)) :=
  restrict_withDensity Metric.isOpen_ball.measurableSet _

private theorem ordinaryDerivatives_smooth {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : GaugeZ → F}
    (hf : ContDiff ℝ ∞ f) (word : List (Fin 4)) :
    ContDiff ℝ ∞ (ordinaryDerivatives word f) := by
  induction word with
  | nil => exact hf
  | cons i w ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem ordinaryDerivatives_decode {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃ₗᵢ[ℝ] GaugeX) {v : GaugeZ → F} (hv : ContDiff ℝ ∞ v)
    (word : List (Fin 4)) :
    ordinaryDerivatives word (e ∘ v) = e ∘ ordinaryDerivatives word v := by
  induction word with
  | nil => rfl
  | cons i w ih =>
    funext z
    change fderiv ℝ (ordinaryDerivatives w (e ∘ v)) z (ordinaryDirection i) =
      e (fderiv ℝ (ordinaryDerivatives w v) z (ordinaryDirection i))
    rw [ih]
    let L := e.toContinuousLinearEquiv.toContinuousLinearMap
    change fderiv ℝ (L ∘ ordinaryDerivatives w v) z (ordinaryDirection i) = _
    rw [fderiv_comp z L.differentiableAt
      ((ordinaryDerivatives_smooth hv w).differentiable (by simp) z), L.fderiv]
    rfl

private theorem eLpNorm_decode {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃ₗᵢ[ℝ] GaugeX) {ρ : Measure GaugeZ} {v : GaugeZ → F}
    (hv : AEStronglyMeasurable v ρ) (p : ℝ≥0∞) :
    eLpNorm (e ∘ v) p ρ = eLpNorm v p ρ := by
  apply eLpNorm_congr_norm_ae (e.continuous.comp_aestronglyMeasurable hv) hv
  exact ae_of_all _ (fun z => e.norm_map (v z))

private theorem memLp_decode {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃ₗᵢ[ℝ] GaugeX) {ρ : Measure GaugeZ} {v : GaugeZ → F} {p : ℝ≥0∞}
    (hv : MemLp v p ρ) : MemLp (e ∘ v) p ρ := by
  apply hv.congr_norm (e.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
  exact ae_of_all _ (fun z => (e.norm_map (v z)).symm)

private theorem profile_decode {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃ₗᵢ[ℝ] GaugeX) {ρ : Measure GaugeZ} (v : ℕ → GaugeZ → F)
    (hv : ∀ n, ContDiff ℝ ∞ (v n)) (lim : GaugeZ → F) (w : List (Fin 4)) (p : ℝ≥0∞)
    (hLim : MemLp lim p ρ) (hMem : ∀ n, MemLp (ordinaryDerivatives w (v n)) p ρ)
    (hConverges : Tendsto
      (fun n => eLpNorm (fun z => ordinaryDerivatives w (v n) z - lim z) p ρ)
        atTop (𝓝 0)) :
    MemLp (e ∘ lim) p ρ ∧
      (∀ n, MemLp (ordinaryDerivatives w (e ∘ v n)) p ρ) ∧
      Tendsto (fun n => eLpNorm (fun z =>
        ordinaryDerivatives w (e ∘ v n) z - e (lim z)) p ρ) atTop (𝓝 0) := by
  refine ⟨memLp_decode e hLim, ?_, ?_⟩
  · intro n
    rw [ordinaryDerivatives_decode e (hv n) w]
    exact memLp_decode e (hMem n)
  · refine hConverges.congr' (Eventually.of_forall fun n => ?_)
    change _ = eLpNorm (fun z => ordinaryDerivatives w (e ∘ v n) z - e (lim z)) p ρ
    rw [ordinaryDerivatives_decode e (hv n) w]
    let F : GaugeZ → F := fun z => ordinaryDerivatives w (v n) z - lim z
    have hF : AEStronglyMeasurable F ρ := (hMem n).aestronglyMeasurable.sub hLim.aestronglyMeasurable
    have hf : (fun z => (e ∘ ordinaryDerivatives w (v n)) z - e (lim z)) = e ∘ F := by
      funext z
      exact (e.map_sub _ _).symm
    rw [hf, eLpNorm_decode e hF p]

private theorem windowMeasure_original {ρ d₀ : GaugeZ → ℝ} {r : ℝ}
    (h : Set.EqOn ρ d₀ (openGaugeBall r)) :
    windowMeasure ρ r = ((volume : Measure GaugeZ).restrict (openGaugeBall r)).withDensity
      (fun z => ENNReal.ofReal (d₀ z)) := by
  rw [windowMeasure_weighted]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  rw [h hz]

open private closedBall_in_regular_box from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualRegularNormalizedCores

private abbrev GaugeCoefficients := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension)

private theorem convertSource
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (m : ℕ) (hm : 4 ≤ m) (r : ℝ) (hr : 0 < r) (hFourPi : 4*r < Real.pi)
    (ρ : GaugeZ → ℝ) (hρMeasurable : Measurable ρ) (dom : Set GaugeZ) (hDom : IsOpen dom)
    (hBall : closedGaugeBall (4*r) ⊆ dom)
    (hρ : ContDiffOn ℝ ∞ ρ dom) (hPositive : ∀ z ∈ dom, 0 < ρ z)
    (enc : GaugeX ≃ₗᵢ[ℝ] GaugeCoefficients)
    (C : Fin 4 → GaugeZ → GaugeCoefficients →L[ℝ] GaugeCoefficients)
    (Γ : GaugeZ → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hC : ∀ b, ContDiffOn ℝ ∞ (C b) (dom))
    (hΓ : ContDiffOn ℝ ∞ Γ (dom))
    (Dcov : ∀ k : ℕ, (GaugeZ → GaugeCoefficients) → GaugeWord k → GaugeZ → GaugeCoefficients)
    (hD0 : ∀ f, Dcov 0 f Fin.elim0 = f)
    (hDS : ∀ k f b (w : GaugeWord k) z,
      Dcov (k+1) f (Fin.cons b w) z =
        fderiv ℝ (Dcov k f w) z (ordinaryDirection b) +
          (C b z (Dcov k f w z) -
            ∑ l : Fin k, ∑ j : Fin 4, Γ z b (w l) j • Dcov k f (Function.update w l j) z))
    (Kc : Set GaugeZ) (hKc : IsCompact Kc) (hKcSub : Kc ⊆ openGaugeBall (4*r))
    (fn : ℕ → GaugeZ → GaugeCoefficients) (u₀ : GaugeZ → GaugeCoefficients)
    (hFn : ∀ n, ContDiff ℝ ∞ (fn n) ∧ HasCompactSupport (fn n) ∧ tsupport (fn n) ⊆ Kc)
    (hU₀ : TendstoUniformlyOn fn u₀ atTop (closedGaugeBall (3 * r)))
    (large : Measure GaugeZ) (hLarge : windowMeasure ρ (4*r) = large)
    (J : ∀ k : ℕ, GaugeWord k → Lp GaugeCoefficients 2 large)
    (app : ∀ k : ℕ, GaugeWord k → ℕ → Lp GaugeCoefficients 2 large)
    (hApp : ∀ k, k ≤ m → ∀ w : GaugeWord k,
      (∀ n, (fun z : GaugeZ => app k w n z) =ᵐ[large] Dcov k (fn n) w) ∧
      Tendsto (app k w) atTop (𝓝 (J k w))) :
    ∃ result : SourceProfiles m ρ (r),
      (∀ n, result.approximants n = enc.symm ∘ fn n) ∧
      Set.EqOn result.value (enc.symm ∘ u₀) (closedGaugeBall (3 * r)) := by
  have hMoment := OriginalASDCompactCovariantGaugeJetsGiveTheirActualMixedOrderedProfiles.the_same_compact_native_gauge_sequence_has_its_ordered_mixed_norm_profiles S
      (4 * r) (by positivity) (closedBall_in_regular_box _ hFourPi)
      ρ hρMeasurable (hρ.continuousOn.mono hBall)
      (fun x hx => hPositive x (hBall hx))
      (dom) hDom hBall C Γ hC hΓ Dcov hD0 hDS
      m hm Kc hKc hKcSub fn (fun n => ⟨(hFn n).1, (hFn n).2.2⟩)
  rw [← windowMeasure_weighted, hLarge] at hMoment
  obtain ⟨jet, ord, ordinaryU, bound, hBound, hZero, hMixed, hUniform, hTail⟩ :=
    hMoment J app hApp
  obtain ⟨hTargetContinuous, hTargetSupp, hTargetAE, hTargetUniform⟩ :=
    hUniform [] (by simpa using hm)
  let f : ℕ → GaugeZ → GaugeX := fun n => enc.symm ∘ fn n
  let a : GaugeZ → GaugeX := enc.symm ∘ ordinaryU []
  let j : List (Fin 4) → GaugeZ → GaugeX := fun w => enc.symm ∘ jet w
  have hValue : Set.EqOn a (enc.symm ∘ u₀) (closedGaugeBall (3 * r)) := by
    intro z hz
    have hLeft : Tendsto (fun n => fn n z) atTop (𝓝 (ordinaryU [] z)) := by
      exact hTargetUniform.tendsto_at z
    have hRight : Tendsto (fun n => fn n z) atTop (𝓝 (u₀ z)) :=
      hU₀.tendsto_at hz
    exact congrArg enc.symm (tendsto_nhds_unique hLeft hRight)
  have hCompactSupport (n : ℕ) : tsupport (f n) ⊆ tsupport (fn n) :=
    tsupport_comp_subset (map_zero enc.symm) (fn n)
  have hUniformDecoded : TendstoUniformly f a atTop := by
    rw [Metric.tendstoUniformly_iff] at hTargetUniform ⊢
    intro ε hε
    filter_upwards [hTargetUniform ε hε] with n hn z
    simpa only [f, a, Function.comp_apply, enc.symm.dist_map, List.foldr_nil] using hn z
  refine ⟨⟨f, a, j, fun n => enc.symm.toContinuousLinearEquiv.contDiff.comp (hFn n).1,
    fun n => (hFn n).2.1.of_isClosed_subset (isClosed_tsupport _) (hCompactSupport n),
    fun n => (hCompactSupport n).trans ((hFn n).2.2.trans hKcSub),
    (enc.symm.continuous.comp hTargetContinuous).continuousOn,
    hUniformDecoded.tendstoUniformlyOn, ?_, ?_⟩, (fun _ => rfl), hValue⟩
  · rw [hLarge]
    exact hTargetAE.symm.fun_comp enc.symm
  · intro w hw
    change MemLp (j w) (mixedExponent m w) (windowMeasure ρ (4*r)) ∧
      (∀ n, MemLp (ordinaryDerivatives w (f n)) (mixedExponent m w) (windowMeasure ρ (4*r))) ∧
      Tendsto (fun n => eLpNorm (fun z => ordinaryDerivatives w (f n) z - j w z)
        (mixedExponent m w) (windowMeasure ρ (4*r))) atTop (𝓝 0)
    rw [hLarge]
    obtain ⟨hRep, hOrd, hSupport, hJLp, hJBound, hOrdBound, hConvergence⟩ := hMixed w hw
    exact profile_decode enc.symm fn (fun n => (hFn n).1) (jet w) w (mixedExponent m w)
      hJLp (fun n => (hOrdBound n).1) hConvergence

theorem the_same_actual_maximal_weak_gauge_has_matched_source_and_recipient_profiles :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : MeasurableSpace M := borel M;
  let Z := Model 4;
  let Tan := TangentSpace (𝓡 4) (M := M);
  0 < ν → S.GeometryConditions →
  letI := Classical.propDecidable;
  let g := S.metricData.metric;
  let μ := S.measure;
  let A := S.reference.val.val;
  let DE := S.nativeEnd;
  let m := S.order;
  ∀ (u : ASDWeightedGauge.ContinuousGauge E)
    (jets : ASDWeightedGauge.PositiveJetSpace μ m) (T₀ : ASDWeightedGauge.WeakJets E m),
    ASDWeightedGauge.WeakJetRealization E H g μ A DE m u jets T₀ →
    let Chart := M ⊕ Completion.Surface disk;
    let origin (s : Completion.Surface disk) :=
      (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s);
    let regular (a : M) := extChartAt (𝓡 4) a;
    let ordCoord (a : M) (z : Z) := regular a a + z;
    let U (s : Completion.Surface disk) :=
      ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart;
    let domain (c : Chart) : Set Z :=
      match c with
      | .inl a => ordCoord a ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a
      | .inr s => (fun z : Z => origin s + z) ⁻¹' U s;
    let base (c : Chart) : Z → Completion.Ambient disk :=
      match c with
      | .inl a => fun z => ((regular a).symm (ordCoord a z)).val
      | .inr s => fun z => ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart (origin s + z);
    let off (c : Chart) : Set Z :=
      match c with
      | .inl _ => domain c
      | .inr s => (fun z : Z => origin s + z) ⁻¹'
          ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart;
    let nativeDensity (c : Chart) : Z → ℝ :=
      match c with
      | .inl a => fun z => PhysicalChartL2Comparison.chartDensity G g a (ordCoord a z)
      | .inr s => fun z => OriginalASDDataToCoulombQuotient.originalConeVolumeDensity
          ν (S.metricData.surfaceMetrics s) (origin s + z);
    let endFrame := fun a : M => trivializationAt X Y a;
    let op := ASDAdjoint.FrobeniusEnd.toEnd V;
    let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
    let liftRead (s : Completion.Surface disk)
        (z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart)
        (P : Y (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) :=
      let C := (S.atlas.charts s).unitaryFrame z;
      ofOp (C.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ASDAdjoint.FrobeniusEnd.toEnd _ P).comp C.symm.toContinuousLinearEquiv.toContinuousLinearMap));
    let readValue : ∀ (c : Chart) (z : Z) (q : M), q.val = base c z → Y q → X :=
      fun c => match c with
      | .inl a => fun _ q _ T =>
          if hq : q ∈ (endFrame a).baseSet then
            (endFrame a).continuousLinearEquivAt ℝ q hq T
          else 0
      | .inr s => fun z q hq T =>
          let C := S.atlas.charts s;
          if hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart then
            let z' : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨origin s + z, hz⟩;
            let q' := ASDAdjoint.coverPoint ν C.chart z';
            let h : q = q' := Subtype.ext hq;
            liftRead s z' (Eq.mp (congrArg (fun p : M => Y p) h) T)
          else 0;
    let rank0 : ∀ k, CovariantSobolev.tensorRank 0 k = k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg (· + 1) ih;
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let weakRead (c : Chart) (k : ℕ) (w : Fin k → Fin 4) (z : Z) : X :=
      if hk : k ≤ m then
        let t := T₀ ⟨k, Nat.lt_succ_of_le hk⟩;
        let w' := fun j : Fin (CovariantSobolev.tensorRank 0 k) => w (Fin.cast (rank0 k) j);
        match c with
        | .inl a =>
            let q := (regular a).symm (ordCoord a z);
            (endFrame a).continuousLinearMapAt ℝ q
              (t q (fun j => chartFrame a (ordCoord a z) (w' j)))
        | .inr s =>
            let C := S.atlas.charts s;
            if hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart then
              let z' : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨origin s + z,hz⟩;
              let q := ASDAdjoint.coverPoint ν C.chart z';
              liftRead s z' (t q (fun j => ASDAdjoint.coverTangent ν C.chart z' (d (w' j))))
            else 0
      else 0;
    let deck (c : Chart) (f : Z → X) :=
      match c with
      | .inl _ => True
      | .inr s =>
        ∀ (k : ℤ) (z : Z) (v : V),
          let C := S.atlas.charts s;
          op (f (ASDAdjoint.deckCoordinates ν k (origin s + z) - origin s)) v =
            ASDAdjoint.deckUnitaryAction ν C.ell k
              (op (f z) (ASDAdjoint.deckUnitaryAction ν C.ell (-k) v));
    let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
    let SU := fun a : X =>
      (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
      ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
    let localCoefficients (chart : Chart)
        (C : Fin 4 → Z → X →L[ℝ] X) (Γ : Z → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop :=
      match chart with
      | .inl a =>
        (∀ b z (x : X), C b z x = ∑ out : Fin ASDWeightedGauge.endCoefficientDimension,
          (∑ j : Fin ASDWeightedGauge.endCoefficientDimension,
            CovariantWeakSobolev.connectionCoefficient X DE.val ASDWeightedGauge.endCoefficientBasis
              a b out j (extChartAt (𝓡 4) a a + z) *
                ASDWeightedGauge.endCoefficientBasis.repr x j) • ASDWeightedGauge.endCoefficientBasis out) ∧
        Γ = fun z i j l => CovariantSobolev.christoffel g a (extChartAt (𝓡 4) a a + z) l i j
      | .inr s =>
        let Ch := S.atlas.charts s
        let U₀ := ASDAdjoint.OffAxisSource (G := G) ν Ch.chart
        let pc := ASDAdjoint.coverPoint ν Ch.chart
        let tc := ASDAdjoint.coverTangent ν Ch.chart
        ∃ (gc : SmoothMetric (n := 4) Z) (BEnd : Z → Z →L[ℝ] X →L[ℝ] X),
          (∀ (z : U₀) (u v : Z), gc.tensor z.val
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
              g.tensor (pc z) (tc z u) (tc z v)) ∧
          (∀ v : Z, ContDiffOn ℝ ∞ (fun z => (BEnd z v : X →L[ℝ] X)) (U s)) ∧
          (∀ t : ASDWeightedGauge.EndSection E, ASDWeightedGauge.SmoothEndSection E H t →
            let a : Z → X := fun z => if hz : z ∈ U₀ then
              liftRead s ⟨z,hz⟩ (t (pc ⟨z,hz⟩)) else 0
            ContDiffOn ℝ ∞ a U₀ ∧
              ∀ (z : U₀) (v : Z), fderiv ℝ a z.val v + BEnd z.val v (a z.val) =
                liftRead s z (DE.val t (pc z) (tc z v))) ∧
          C = (fun i z => BEnd (origin s + z) (d i)) ∧
          Γ = (fun z i j l => (OriginalASDDataToCoulombQuotient.originalCoverChristoffelLinear gc
            (origin s+z) (d i) (d j)).ofLp l);
    ∀ (c : Chart) (r : ℝ) (ρ : Z → ℝ),
      0 < r → 4 * r < Real.pi → Metric.closedBall (0 : Z) (4*r) ⊆ domain c →
      Measurable ρ → ContDiffOn ℝ ∞ ρ (domain c) →
      (∀ z ∈ domain c, 0 < ρ z ∧ ρ z = nativeDensity c z) →
      (∀ᵐ z ∂windowMeasure ρ r, z ∈ off c ∧ z ∈ Metric.ball (0 : Z) r) →
      (match c with
        | .inl _ => True
        | .inr s => ∀ k : ℤ, ASDAdjoint.deckCoordinates ν k (origin s) = origin s) →
      ∃ (source : SourceProfiles m ρ r)
        (receiver : RecipientWeakProfile m ρ r (off c) source (weakRead c)),
        (∀ n, deck c (source.approximants n)) ∧
        (∀ z ∈ Metric.closedBall (0 : Z) r, SU (source.value z)) ∧
        (∀ z ∈ Metric.ball (0 : Z) (2*r), ∀ q : M, ∀ hq : q.val = base c z,
          source.value z = readValue c z q hq (show Y q from (u.map q).toContinuousLinearMap)) ∧
        localCoefficients c receiver.connection receiver.gamma := by
  classical
  intro Krep disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace M := borel M
  intro Z Tan hν hGeo
  letI := Classical.propDecidable
  intro g μ A DE m u jets T₀ hReal Chart origin regular ordCoord U domain base off nativeDensity
    endFrame op ofOp liftRead readValue rank0 d weakRead deck twoDet SU localCoefficients
    c r ρ hr hr4 hK4 hρMeas hρSmooth hρAgree hAe hDeckCenter
  have hm : 4 ≤ m := hGeo.order_admissible
  let Coeff := GaugeCoefficients
  let Ball := openGaugeBall
  let Kball := closedGaugeBall
  let phys := windowMeasure ρ r
  let srcMass := windowMeasure ρ (4*r)
  let value (q : M) : Y q := (u.map q).toContinuousLinearMap
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := Y)
  cases c with
  | inl a =>
    let coord : Z → Z := fun z => extChartAt (𝓡 4) a a + z
    let qPoint := fun z : Z => (extChartAt (𝓡 4) a).symm (coord z)
    let dom := coord ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a
    have hCoord : ContDiff ℝ ∞ coord := contDiff_const.add contDiff_id
    have hDomOpen : IsOpen dom :=
      (EndTensorChartWeakGreen.chartDomain_isOpen E H a).preimage hCoord.continuous
    have hSrcDom : Ball (4*r) ⊆ dom := Metric.ball_subset_closedBall.trans hK4
    have hSmallDom : Kball r ⊆ dom :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hK4
    have regularInput :=
      OriginalASDNativeWeakGaugesHaveTheirActualRegularNormalizedCores.the_same_original_maximal_weak_gauge_has_normalized_cores_on_its_actual_regular_charts S hGeo
    obtain ⟨enc, F, hF, hFValue, normalizeLocal⟩ := (regularInput a).2
    let C : Fin 4 → Z → Coeff →L[ℝ] Coeff := fun b z =>
      enc.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((F b z).comp enc.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    let Γ : Z → Fin 4 → Fin 4 → Fin 4 → ℝ := fun z i j l =>
      CovariantSobolev.christoffel g a (coord z) l i j
    have hC (b : Fin 4) : ContDiffOn ℝ ∞ (C b) dom :=
      contDiffOn_const.clm_comp ((hF b).clm_comp contDiffOn_const)
    have hΓ : ContDiffOn ℝ ∞ Γ dom := by
      apply contDiffOn_pi.mpr
      intro b
      apply contDiffOn_pi.mpr
      intro j
      apply contDiffOn_pi.mpr
      intro l
      exact (EndTensorChartWeakGreen.christoffel_contDiffOn_chartDomain E H g a l b j).comp
        hCoord.contDiffOn (fun _ hz => hz)
    obtain ⟨Dc, hD0, hDS, _, _, _, _, _, Kc, raw, approximants, u₀, n₀,
        hKc, hKcSub, hRaw, hExactNorm, hApproximants, hU₀, _, hU₀AE, hUSU, _, hUniform,
        ordinary, rawOrd, limitSlots, normalizedSlots, _, hSlots⟩ :=
      normalizeLocal (4*r) (3*r) (by positivity) hr4 hK4 (by positivity) (by linarith)
        m u jets T₀ hm hReal
    have hSameSrcMeasure : srcMass = ((volume : Measure Z).restrict (Ball (4*r))).withDensity
        (fun z => ENNReal.ofReal (PhysicalChartL2Comparison.chartDensity G g a (coord z))) :=
      windowMeasure_original (fun z hz => (hρAgree z (hSrcDom hz)).2)
    obtain ⟨src, hsrc, hValue⟩ :=
      convertSource S m hm r hr hr4 ρ hρMeas dom hDomOpen hK4 hρSmooth
        (fun z hz => (hρAgree z hz).1) enc C Γ hC hΓ Dc hD0 hDS Kc hKc hKcSub
        approximants u₀ hApproximants hUniform
        _ hSameSrcMeasure limitSlots normalizedSlots (fun k hk w => (hSlots k hk w).2)
    let nativeZero (z : Z) : X :=
      (endFrame a).continuousLinearMapAt ℝ (qPoint z) (value (qPoint z))
    have hRegularResult :=
      OriginalASDRegularWeakEndJetsHaveTheirActualWeightedTests.the_same_actual_regular_weak_end_slots_satisfy_their_original_density_tests
        S hGeo a r hr hSmallDom ρ hρMeas hρSmooth hρAgree F hFValue u jets T₀ hReal
    rw [← windowMeasure_weighted ρ r] at hRegularResult
    obtain ⟨Jphys, hNativeContinuous, hNativeZero, hNativeSlots, hNativeTests⟩ := hRegularResult
    let Bthree := Ball (3*r)
    have h3X : Bthree ⊆ Ball (4*r) := Metric.ball_subset_ball (by linarith)
    have h3D : Bthree ⊆ dom := h3X.trans hSrcDom
    have hUZeroAE : u₀ =ᵐ[windowMeasure ρ (3*r)] (enc ∘ nativeZero) := by
      have hSmallBig : windowMeasure ρ (3*r) ≤ srcMass.restrict (Kball (3*r)) := by
        unfold srcMass windowMeasure
        rw [Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet]
        have hSub : Bthree ⊆ Kball (3*r) ∩ Ball (4*r) :=
          fun _ hx => ⟨Metric.ball_subset_closedBall hx, h3X hx⟩
        exact Measure.restrict_mono_set _ hSub
      have hActualAE := hU₀AE
      rw [← hSameSrcMeasure] at hActualAE
      have hSourceAE := ae_mono hSmallBig hActualAE
      have h3 : ∀ᵐ z ∂windowMeasure ρ (3*r), z ∈ Bthree :=
        ae_restrict_mem Metric.isOpen_ball.measurableSet
      filter_upwards [hSourceAE, h3] with z hz hz3
      have hzD := h3D hz3
      have he := (endFrame a).continuousLinearMapAt_apply_of_mem ℝ hzD.2
      rw [hz]
      simp only [CovariantWeakSobolev.tensorCoefficient, Module.Basis.sum_repr,
        Function.comp_apply]
      have hTzero : T₀ ⟨0, Nat.lt_succ_of_le (Nat.zero_le m)⟩ =
          ASDWeightedGauge.gaugeTensor E u := hReal.1
      rw [hTzero]
      exact congrArg enc (he (value (qPoint z))).symm
    have hVolumeAE : u₀ =ᵐ[(volume : Measure Z).restrict Bthree] (enc ∘ nativeZero) := by
      rw [windowMeasure_weighted] at hUZeroAE
      have hPositive : ∀ᵐ z ∂(volume : Measure Z).restrict Bthree,
          ENNReal.ofReal (ρ z) ≠ 0 := by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
        exact ne_of_gt (ENNReal.ofReal_pos.mpr (hρAgree z (h3D hz)).1)
      exact (withDensity_ae_eq (hρMeas.ennreal_ofReal.aemeasurable) hPositive).1 hUZeroAE
    have hZeroPoint : Set.EqOn u₀ (enc ∘ nativeZero) Bthree :=
      (volume : Measure Z).eqOn_open_of_ae_eq hVolumeAE Metric.isOpen_ball hU₀.continuousOn
        (enc.continuous.comp_continuousOn (hNativeContinuous.mono h3D))
    have hSrcRead : Set.EqOn src.value nativeZero Bthree := by
      intro z hz
      rw [hValue (Metric.ball_subset_closedBall hz)]
      exact congrArg enc.symm (hZeroPoint hz) |>.trans (enc.symm_apply_apply _)
    have hZeroSlot : (Jphys 0 Fin.elim0 : Z → X) =ᵐ[phys] src.value := by
      filter_upwards [hNativeZero, hAe] with z hz hB
      have hInside : z ∈ Bthree := Metric.ball_subset_ball (by linarith) hB.2
      exact hz.trans (hSrcRead hInside).symm
    have hJRead (k : ℕ) (hk : k ≤ m) (w : GaugeWord k) :
        (Jphys k w : Z → X) =ᵐ[phys] weakRead (.inl a) k w := by
      have hh := (hNativeSlots k hk w).2
      simpa only [weakRead, dite_eq_left hk, endFrame, regular, ordCoord] using hh
    let receiver : RecipientWeakProfile m ρ r (off (.inl a)) src (weakRead (.inl a)) :=
      ⟨F, Γ, fun b => (hF b).mono hSrcDom, hΓ.mono hSrcDom, Jphys, hJRead, hZeroSlot,
        fun k hk b w v hv hvC hvS => hNativeTests k hk b w v hv hvC (hvS.trans inter_subset_left)⟩
    refine ⟨src, receiver, fun _ => True.intro, ?_, ?_, ⟨hFValue, rfl⟩⟩
    · intro z hz
      have hz3 : z ∈ Kball (3*r) := Metric.closedBall_subset_closedBall (by linarith) hz
      rw [hValue hz3]
      exact hUSU z hz3
    · intro z hz q hq
      have hqEq : q = qPoint z := Subtype.ext hq
      have hSmall : z ∈ Bthree := Metric.ball_subset_ball (by linarith) hz
      have hAt : qPoint z ∈ (endFrame a).baseSet := (h3D hSmall).2
      subst q
      rw [hSrcRead hSmall]
      change (endFrame a).continuousLinearMapAt ℝ (qPoint z) (value (qPoint z)) =
        if h : qPoint z ∈ (endFrame a).baseSet then
          (endFrame a).continuousLinearEquivAt ℝ (qPoint z) h (value (qPoint z)) else 0
      rw [dite_eq_left hAt]
      exact congrArg (fun L : Y (qPoint z) →L[ℝ] X => L (value (qPoint z)))
        ((endFrame a).coe_continuousLinearEquivAt_eq' (R := ℝ) hAt).symm
  | inr s =>
    letI : ∀ k : ℕ, DecidableEq (Fin k) := instDecidableEqFin
    have hDirection : d = ordinaryDirection := by
      funext b
      dsimp only [d, ordinaryDirection]
      exact congrArg (fun dec : DecidableEq (Fin 4) =>
        @EuclideanSpace.single (Fin 4) ℝ _ dec b 1) (Subsingleton.elim _ _)
    let Ch := S.atlas.charts s
    let shift : Z → Z := fun z => origin s + z
    have shiftSmooth : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
    let dom := shift ⁻¹' U s
    have hDomOpen : IsOpen dom := Ch.uniformizing_open.preimage shiftSmooth.continuous
    have hSrcDom : Ball (4*r) ⊆ dom := Metric.ball_subset_closedBall.trans hK4
    have hUpper : Metric.closedBall (origin s) (4*r) ⊆ U s := by
      intro z hz
      have hShift : shift (z - origin s) = z := by dsimp [shift]; abel
      have hCentered : z - origin s ∈ Kball (4*r) := by
        simpa only [Kball, closedGaugeBall, Metric.mem_closedBall, dist_zero_right, dist_eq_norm,
          sub_zero] using hz
      rw [← hShift]
      exact hK4 hCentered
    have axisInput :=
      OriginalASDMaximalWeakGaugeGivesItsActualAxisNormalizedCores.the_actual_maximal_weak_gauge_has_its_normalized_axis_cores_with_the_same_original_jets S hGeo
    obtain ⟨enc, Γgroup, hFiniteGroup, hActionToDeck, hDeckToAction, hRawAxis⟩ :=
      (axisInput s).2
    letI : Fintype Γgroup := hFiniteGroup
    obtain ⟨gc, BEnd, hMetric, hBSmooth, hBCorrect, axisLocal⟩ :=
      hRawAxis (4*r) (3*r) (by positivity) hr4 hUpper (by positivity) (by linarith)
    let conn : Fin 4 → Z → X →L[ℝ] X := fun b z => BEnd (shift z) (ordinaryDirection b)
    let C : Fin 4 → Z → Coeff →L[ℝ] Coeff := fun b z =>
      enc.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((conn b z).comp enc.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    let Γ : Z → Fin 4 → Fin 4 → Fin 4 → ℝ := fun z i j l =>
      (OriginalASDDataToCoulombQuotient.originalCoverChristoffelLinear gc
        (shift z) (ordinaryDirection i) (ordinaryDirection j)).ofLp l
    have hConn (b : Fin 4) : ContDiffOn ℝ ∞ (conn b) dom :=
      (hBSmooth (ordinaryDirection b)).comp shiftSmooth.contDiffOn (fun _ hz => hz)
    have hC (b : Fin 4) : ContDiffOn ℝ ∞ (C b) dom :=
      contDiffOn_const.clm_comp ((hConn b).clm_comp contDiffOn_const)
    have hΓ : ContDiffOn ℝ ∞ Γ dom := by
      apply contDiffOn_pi.mpr
      intro b
      apply contDiffOn_pi.mpr
      intro j
      apply contDiffOn_pi.mpr
      intro l
      let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) l
      have h := proj.contDiff.comp
        (OriginalASDDataToCoulombQuotient.original_cover_christoffel_smooth gc (ordinaryDirection b) (ordinaryDirection j))
      have hTranslated := h.comp shiftSmooth
      simpa only [Γ, proj, Function.comp_def, PiLp.proj_apply,
        OriginalASDDataToCoulombQuotient.original_cover_christoffel_linear_value] using
          hTranslated.contDiffOn (s := dom)
    obtain ⟨Jaxis, hReadAxis, hWeakAxis, Dc, hD0, hDS, _, _, _, _, _, Kc, raw, normalized, u₀, n₀,
        hKc, hKcSub, hRaw, hExactNorm, hNorm, hU₀, hRawUniform, hU₀Deck, hU₀AE, hU₀Read,
        hUSU, hNSU, hNormalizedUniform, ordinary, rawOrd, actual, normNative, _, hNative⟩ :=
      axisLocal u m jets T₀ hm hReal
    have hSameSrcMeasure : srcMass = ((volume : Measure Z).restrict (Ball (4*r))).withDensity
        (fun z => ENNReal.ofReal (OriginalASDDataToCoulombQuotient.originalConeVolumeDensity
          ν (S.metricData.surfaceMetrics s) (shift z))) :=
      windowMeasure_original (fun z hz => (hρAgree z (hSrcDom hz)).2)
    obtain ⟨src, hSequence, hValue⟩ :=
      convertSource S m hm r hr hr4 ρ hρMeas dom hDomOpen hK4 hρSmooth
        (fun z hz => (hρAgree z hz).1) enc C Γ hC hΓ Dc hD0
        (by
          intro k f b w z
          exact hDS k f b w z)
        Kc hKc hKcSub normalized u₀
        (fun n => ⟨(hNorm n).1, (hNorm n).2.1, (hNorm n).2.2.1⟩) hNormalizedUniform
        _ hSameSrcMeasure actual normNative (fun k hk w => (hNative k hk w).2.2)
    have hDeck : ∀ n, deck (.inr s) (src.approximants n) := by
      intro n
      rw [hSequence n]
      intro k z v
      obtain ⟨h, hCoord, hFiber⟩ := hDeckToAction k
      have hFixed : ASDAdjoint.deckCoordinates ν k (origin s) = origin s := hDeckCenter k
      have hTranslate : ASDAdjoint.deckCoordinates ν k (origin s + z) - origin s = h.val.1 z := by
        rw [← hCoord, map_add, hCoord (origin s), hFixed, add_sub_cancel_left]
      have hEquiv := congrFun ((hNorm n).2.2.2 h) (h.val.1 z)
      have hAt : normalized n (h.val.1 z) = h.val.2 (normalized n z) := by
        change h.val.2 (normalized n (h.val.1.symm (h.val.1 z))) =
          normalized n (h.val.1 z) at hEquiv
        simpa only [LinearIsometryEquiv.symm_apply_apply] using hEquiv.symm
      change op (enc.symm (normalized n
        (ASDAdjoint.deckCoordinates ν k (origin s + z) - origin s))) v = _
      rw [hTranslate, hAt]
      simpa only [V, op, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using
        hFiber (enc.symm (normalized n z)) v
    have hSU : ∀ z ∈ Kball r, SU (src.value z) := by
      intro z hz
      have hz3 : z ∈ Kball (3*r) := Metric.closedBall_subset_closedBall (by linarith) hz
      rw [hValue hz3]
      exact hUSU z hz3

    let Off := ASDAdjoint.OffAxisSource (G := G) ν Ch.chart
    let axis : Set Z := {z | ASDGeometry.normalProjection z = 0}
    let rawAxisZero (z : Z) : X :=
      if hz : shift z ∈ Off then
        let x : Off := ⟨shift z, hz⟩
        liftRead s x (value (ASDAdjoint.coverPoint ν Ch.chart x))
      else 0
    have hcenterSource : origin s ∈ Ch.chart.chart.source :=
      Ch.chart.chart.map_target (S.atlas.covers_surface s)
    have hcenterImage : Ch.chart.chart (origin s) = Completion.surfaceMap disk s :=
      Ch.chart.chart.right_inv (S.atlas.covers_surface s)
    have hcenterNormal : ASDGeometry.normalProjection (origin s) = 0 :=
      (OriginalASDDataToCoulombQuotient.original_normal_projection_zero_iff _).2
        ((Ch.chart.surface_iff _ hcenterSource).1 ⟨s, hcenterImage.symm⟩)
    have hOff : Off = U s \ axis :=
      OriginalASDDataToCoulombQuotient.original_off_axis_source_eq ν Ch.chart
    have hShiftNormal (z : Z) : ASDGeometry.normalProjection (shift z) =
        ASDGeometry.normalProjection z := by
      change ASDGeometry.normalProjection (origin s + z) = _
      rw [map_add, hcenterNormal, zero_add]
    have hBridge :=
      OriginalASDAxisWeakEndJetsRestrictWithTheirActualTests.the_same_actual_axis_weak_slots_restrict_with_the_original_tests_and_zero_read
        S hGeo s (4*r) (3*r) r hr (by linarith) (by linarith) hUpper ρ hρMeas hρSmooth hρAgree
        enc gc BEnd u jets T₀ hReal Jaxis u₀ hReadAxis hU₀ hU₀AE
        (fun k hk b w v hv hvC hvS => by
          have ht := hWeakAxis k hk b w v ⟨hv, hvC, hvS⟩
          simpa only [map_sub, map_sum, map_smul, C, conn, Γ, shift, origin, ordinaryDirection,
            ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_coe,
            LinearIsometryEquiv.apply_symm_apply] using ht)
    rw [← windowMeasure_weighted ρ r] at hBridge
    obtain ⟨hMeasure, hNativeCont, hZeroPoint, J, hJ, hJzero, hJTest⟩ := hBridge
    have hPoint (z : Z) (hz : z ∈ Ball (3*r)) (hOffz : shift z ∈ Off) :
        src.value z = rawAxisZero z := by
      rw [hValue (Metric.ball_subset_closedBall hz)]
      exact hZeroPoint z ⟨hOffz, hz⟩
    have hOffRegular (z : Z) (hz : z ∈ off (.inr s)) : shift z ∈ Off := hz
    have hJzeroSource : (J 0 Fin.elim0 : Z → X) =ᵐ[phys] src.value := by
      filter_upwards [hJzero, hAe] with z hJz hz
      have hSmall : z ∈ Ball (3*r) := Metric.ball_subset_ball (by linarith) hz.2
      exact hJz.trans ((hPoint z hSmall (hOffRegular z hz.1)).symm)
    have hCastRead {a b : ℕ} (h : a = b) (t : Tensor a) (q : M)
        (vv : Fin b → TangentSpace (𝓡 4) q) :
        cast (congrArg Tensor h) t q vv = t q (fun j => vv (Fin.cast h j)) := by
      subst b
      rfl
    have hSlotsRead (k : ℕ) (hk : k ≤ m) (word : GaugeWord k) :
        (J k word : Z → X) =ᵐ[phys] weakRead (.inr s) k word := by
      filter_upwards [(hJ k word).2.1, hAe] with z hJz hz
      have hoff : (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s) + z ∈
          ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart := hOffRegular z hz.1
      have hk' : k ≤ S.order := hk
      let x : Off := ⟨shift z, hOffRegular z hz.1⟩
      let q := ASDAdjoint.coverPoint ν Ch.chart x
      let args (l : Fin k) := ASDAdjoint.coverTangent ν Ch.chart x (ordinaryDirection (word l))
      let t := T₀ ⟨k, Nat.lt_succ_of_le hk⟩
      have hRank := hCastRead (rank0 k) t q args
      have hRead : J k word z = liftRead s x (cast (congrArg Tensor (rank0 k)) t q args) := by
        simpa only [m, origin, E, V, liftRead, ofOp, dite_eq_left hk', dite_eq_left hoff,
          x, q, args, ordinaryDirection, Ch, t, shift] using hJz
      refine hRead.trans ?_
      have hh := congrArg (liftRead s x) hRank
      exact hh.trans (by
        simp only [weakRead, hDirection, m, origin, dite_eq_left hk', dite_eq_left hoff,
          x, q, args, Ch, t, shift]
        rfl)
    have hTests : ∀ k, k < m → ∀ b (w : GaugeWord k) (v : Z → X),
        ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ball r ∩ off (.inr s) →
        let δρ := fun z => fderiv ℝ v z (ordinaryDirection b) +
          (fderiv ℝ ρ z (ordinaryDirection b) / ρ z) • v z
        let corr := fun z => conn b z (J k w z) -
          ∑ l : Fin k, ∑ j : Fin 4, Γ z b (w l) j • J k (Function.update w l j) z
        (∫ z, inner ℝ (J (k+1) (Fin.cons b w) z) (v z) ∂phys) =
          -(∫ z, inner ℝ (J k w z) (δρ z) ∂phys) +
          (∫ z, inner ℝ (corr z) (v z) ∂phys) := by
      intro k hk b w v hv hvC hvS
      have hSupport : tsupport v ⊆ Ball r \ axis := by
        intro z hz
        have hz' := hvS hz
        refine ⟨hz'.1, ?_⟩
        have hs := hOffRegular z hz'.2
        rw [hOff] at hs
        intro ha
        exact hs.2 (by change ASDGeometry.normalProjection (shift z) = 0
                       rw [hShiftNormal]
                       exact ha)
      simpa only [phys, conn, Γ, shift, origin, ordinaryDirection] using
        hJTest k hk b w v ⟨hv, hvC, hSupport⟩
    let receiver : RecipientWeakProfile m ρ r (off (.inr s)) src (weakRead (.inr s)) :=
      ⟨conn, Γ, fun b => (hConn b).mono hSrcDom, hΓ.mono hSrcDom, J, hSlotsRead, hJzeroSource, hTests⟩
    have hCoefficients : localCoefficients (.inr s) receiver.connection receiver.gamma := by
      refine ⟨gc, BEnd, hMetric, hBSmooth, hBCorrect, ?_, ?_⟩
      · change conn = _
        simp only [conn, shift, hDirection]
        rfl
      · change Γ = _
        simp only [Γ, shift, hDirection]
        rfl
    refine ⟨src, receiver, hDeck, hSU, ?_, hCoefficients⟩
    intro z hz q hq
    have hzQuad : z ∈ Ball (4*r) := Metric.ball_subset_ball (by linarith) hz
    have hzDom : shift z ∈ U s := hSrcDom hzQuad
    have hzOff : shift z ∈ Off := by
      refine ⟨hzDom, ?_⟩
      have hqBase : q.val = ASDGeometry.uniformizingMap G ν Ch.chart (shift z) := hq
      change ASDGeometry.uniformizingMap G ν Ch.chart (shift z) ∉ range (Completion.surfaceMap disk)
      rw [← hqBase]
      exact q.property
    let x : Off := ⟨shift z, hzOff⟩
    have he : q = ASDAdjoint.coverPoint ν Ch.chart x := Subtype.ext hq
    subst q
    have hzThree : z ∈ Ball (3*r) := Metric.ball_subset_ball (by linarith) hz
    rw [hPoint z hzThree hzOff]
    change rawAxisZero z =
      readValue (.inr s) z (ASDAdjoint.coverPoint ν Ch.chart x) hq
        (value (ASDAdjoint.coverPoint ν Ch.chart x))
    simp only [rawAxisZero, readValue, shift, dite_eq_left hzOff]
    have hzNative : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν
        (S.atlas.charts s).chart := hzOff
    rw [dite_eq_left hzNative]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDMaximalWeakGaugeHasItsMatchedNativeChartProfiles
