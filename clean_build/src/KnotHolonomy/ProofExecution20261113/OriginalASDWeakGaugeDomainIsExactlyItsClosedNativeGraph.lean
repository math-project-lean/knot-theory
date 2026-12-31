import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRecipientHasTheSameWeightedEndCutoffSequence
import KnotHolonomy.ProofExecution20261113.OriginalASDOnePartitionGivesTheSameSmoothNormalizedGauges
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalJetErrorsAdmitTheSameGlobalSmoothGauges
import KnotHolonomy.ProofExecution20261113.OriginalASDOneCutoffPreservesTheSameMixedJetProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDUniformPhysicalGaugesAndGlobalJetsGiveTheirGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeakEndJetsHaveTheirActualWeightedTests
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalChartJetsControlTheirActualPhysicalPositiveNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisWeakEndJetsRestrictWithTheirActualTests
import KnotHolonomy.ProofExecution20261113.OriginalASDMaximalWeakGaugeHasItsMatchedNativeChartProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNormalizedPatchHasItsLocalSmoothEndJetRead

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 300000
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeakGaugeDomainIsExactlyItsClosedNativeGraph
universe u

def expectedType : Prop :=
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
  (∀ a : M, @Measurable M (Z →L[ℝ] Z) (borel M) (borel (Z →L[ℝ] Z))
    (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Z Tan q).symmL ℝ q))) →
  (∀ a : M, @Measurable M (X →L[ℝ] X) (borel M) (borel (X →L[ℝ] X))
    (fun q => ((trivializationAt X Y q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt X Y a).symmL ℝ q))) →
  ASDWeightedGauge.OriginalWeakDomainAgreementGoal E H S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeEnd S.order

private abbrev GaugeZ := Model 4
private abbrev GaugeX := ASDWeightedGauge.EndModel
private abbrev GaugeWord (k : ℕ) := Fin k → Fin 4

private def sourceError (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 2)

private theorem sourceError_pos (n : ℕ) : 0 < sourceError n :=
  pow_pos (by norm_num) _

private theorem sourceError_decreases : Antitone sourceError := by
  intro a b hab
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hab 2)

private theorem sourceError_small (n : ℕ) : sourceError n ≤ (1 / 4 : ℝ) := by
  have h := sourceError_decreases (Nat.zero_le n)
  norm_num [sourceError] at h ⊢
  exact h

private theorem sourceError_tendsto : Tendsto sourceError atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) atTop (𝓝 0)
  simpa only [pow_add, zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ((1 / 2 : ℝ) ^ 2)

private def windowBudget (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i

private theorem windowBudget_pos (i : ℕ) : 0 < windowBudget i :=
  pow_pos (by norm_num) _

private theorem windowBudget_summable : Summable windowBudget :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem summable_window_allowances (cost : ℕ → ℝ) (hcost : ∀ i, 0 ≤ cost i) :
    ∃ δ : ℕ → ℝ, (∀ i, 0 < δ i ∧ δ i ≤ 1 ∧ cost i * δ i ≤ windowBudget i) ∧ Summable δ := by
  let mass := windowBudget
  let δ := fun i => mass i / (1 + cost i)
  have hmassPos (i : ℕ) : 0 < mass i := pow_pos (by norm_num) _
  have hmassSmall (i : ℕ) : mass i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hden (i : ℕ) : 0 < 1 + cost i := by linarith [hcost i]
  have hle (i : ℕ) : δ i ≤ mass i := by
    exact (div_le_iff₀ (hden i)).2 (by nlinarith [hmassPos i, hcost i])
  refine ⟨δ, ?_, ?_⟩
  · intro i
    refine ⟨div_pos (hmassPos i) (hden i), (hle i).trans (hmassSmall i), ?_⟩
    change cost i * (mass i / (1 + cost i)) ≤ mass i
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (hden i)).2
    nlinarith [hmassPos i]
  · exact windowBudget_summable.of_nonneg_of_le
      (fun i => (div_pos (hmassPos i) (hden i)).le) hle

private theorem stored_slot_error {M A : Type*} [MeasurableSpace M]
    [NormedAddCommGroup A] {μ : Measure M} (F G : Lp A 2 μ) {r : ℝ}
    (hr : 0 ≤ r) (h : eLpNorm (fun x => F x - G x) 2 μ ≤ ENNReal.ofReal r) :
    ‖F - G‖ ≤ r := by
  rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub F G)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hr)

private theorem physical_slot_error {M A : Type*} [MeasurableSpace M]
    [NormedAddCommGroup A] {μ : Measure M} (F G : Lp A 2 μ) {r : ℝ}
    (f g : M → A) (hF : (F : M → A) =ᵐ[μ] f) (hG : (G : M → A) =ᵐ[μ] g)
    (hr : 0 ≤ r) (h : ‖F - G‖ ≤ r) :
    MemLp (fun x => f x - g x) 2 μ ∧
      eLpNorm (fun x => f x - g x) 2 μ ≤ ENNReal.ofReal r := by
  have hfg : ((F - G : Lp A 2 μ) : M → A) =ᵐ[μ] fun x => f x - g x := by
    filter_upwards [Lp.coeFn_sub F G, hF, hG] with x hx xF xG
    simpa only [Pi.sub_apply, xF, xG] using hx
  refine ⟨MemLp.ae_eq hfg (Lp.memLp (F - G)), ?_⟩
  rw [← eLpNorm_congr_ae hfg, ← Lp.enorm_def]
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal h

private theorem tensorRank_zero (k : ℕ) : CovariantSobolev.tensorRank 0 k = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem sum_original_word_budgets {k m : ℕ} (hkm : k ≤ m)
    (L C ε δ budget : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hcost : (2 * L * C * (4 : ℝ)^m) * δ ≤ budget)
    (err : GaugeWord k → ℝ≥0∞)
    (hErr : ∀ w, err w ≤ ENNReal.ofReal (C * (2 * ε * δ))) :
    ENNReal.ofReal L * (∑ w : GaugeWord k, err w) ≤ ENNReal.ofReal (ε * budget) := by
  let e := C * (2 * ε * δ)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hCard : ((Fintype.card (GaugeWord k) : ℕ) : ℝ) = (4 : ℝ)^k := by
    simp [GaugeWord]
  have hPow : (4 : ℝ)^k ≤ 4^m := pow_le_pow_right₀ (by norm_num) hkm
  have hSum : ∑ w : GaugeWord k, ENNReal.ofReal e =
      ENNReal.ofReal (((Fintype.card (GaugeWord k) : ℕ) : ℝ) * e) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (_ : GaugeWord k) _ => he)]
    simp
  have hSumLe : (∑ w : GaugeWord k, err w) ≤ ENNReal.ofReal ((4 : ℝ)^k * e) := by
    rw [← hCard, ← hSum]
    exact Finset.sum_le_sum (fun w _ => hErr w)
  calc
    _ ≤ ENNReal.ofReal L * ENNReal.ofReal ((4 : ℝ)^k * e) :=
      by gcongr
    _ = ENNReal.ofReal (L * ((4 : ℝ)^k * e)) :=
      (ENNReal.ofReal_mul hL).symm
    _ ≤ ENNReal.ofReal (ε * budget) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        L * ((4 : ℝ)^k * e) ≤ L * ((4 : ℝ)^m * e) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow he) hL
        _ = ε * ((2 * L * C * (4 : ℝ)^m) * δ) := by dsimp [e]; ring
        _ ≤ ε * budget := mul_le_mul_of_nonneg_left hcost hε

private abbrev openGaugeBall (r : ℝ) : Set GaugeZ := Metric.ball 0 r
private abbrev closedGaugeBall (r : ℝ) : Set GaugeZ := Metric.closedBall 0 r

private def windowMeasure (ρ : GaugeZ → ℝ) (r : ℝ) : Measure GaugeZ :=
  ((volume : Measure GaugeZ).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict (openGaugeBall r)

private theorem windowMeasure_weighted (ρ : GaugeZ → ℝ) (r : ℝ) :
    windowMeasure ρ r = ((volume : Measure GaugeZ).restrict (openGaugeBall r)).withDensity
      (fun z => ENNReal.ofReal (ρ z)) :=
  restrict_withDensity Metric.isOpen_ball.measurableSet _

private structure PhysicalWindow {M P : Type*} [MeasurableSpace M]
    [TopologicalSpace M] [TopologicalSpace P] (μ : Measure M) (inc : M → P)
    (domain : Set GaugeZ) (base : GaugeZ → P) (nativeDensity : GaugeZ → ℝ)
    (W : Set P) (r : ℝ) where
  point : GaugeZ → M
  regular : Set GaugeZ
  density : GaugeZ → ℝ
  densityMeasurable : Measurable density
  domainOpen : 0 < r → IsOpen domain
  densityOnDomain : 0 < r → ContDiffOn ℝ ∞ density domain ∧
    ∀ z ∈ domain, 0 < density z ∧ density z = nativeDensity z
  densitySmooth : ContDiffOn ℝ ∞ density (openGaugeBall (4*r))
  densityPositive : ∀ z ∈ openGaugeBall (4*r), 0 < density z
  densityValue : Set.EqOn density nativeDensity (openGaugeBall (4*r))
  regularOpen : IsOpen regular
  regularSub : regular ⊆ domain
  centerAgreement : ∀ z ∈ regular, inc (point z) = base z
  shellSub : closedGaugeBall (4*r) ⊆ domain
  baseContinuous : ContinuousOn base (openGaugeBall (4*r))
  partitionImage : W = base '' openGaugeBall r
  smallLarge : ∀ z ∈ domain,
    base z ∈ W ↔ z ∈ openGaugeBall r
  sourceImageOpen : IsOpen (base '' openGaugeBall (4*r))
  sourceSaturated : ∀ z ∈ domain, base z ∈ base '' openGaugeBall (4*r) ↔ z ∈ openGaugeBall (4*r)
  nullException : (volume : Measure GaugeZ) (openGaugeBall r \ regular) = 0
  measureAt : ∀ t : ℝ, openGaugeBall t ⊆ openGaugeBall (4*r) →
    windowMeasure density t Set.univ < ⊤
  pointMeasurable : AEMeasurable point (windowMeasure density r)
  pointPushforward : Measure.map point (windowMeasure density r) = μ.restrict (inc ⁻¹' W)
  aePoint : ∀ᵐ z ∂windowMeasure density r, z ∈ regular ∧ z ∈ openGaugeBall r

private theorem physical_empty_window {M P : Type*} [MeasurableSpace M]
    [TopologicalSpace M] [TopologicalSpace P] (μ : Measure M) (inc : M → P)
    (domain : Set GaugeZ) (base : GaugeZ → P) (nativeDensity : GaugeZ → ℝ) (q₀ : M) :
    Nonempty (PhysicalWindow μ inc domain base nativeDensity ∅ (-1)) := by
  have hsmall : openGaugeBall (-1) = ∅ := Metric.ball_eq_empty.mpr (by norm_num)
  have hlarge : openGaugeBall (4 * (-1 : ℝ)) = ∅ := Metric.ball_eq_empty.mpr (by norm_num)
  have hclosed : closedGaugeBall (4 * (-1 : ℝ)) = ∅ :=
    Metric.closedBall_eq_empty.mpr (by norm_num)
  have hmass : ∀ t : ℝ, openGaugeBall t = ∅ → windowMeasure (fun _ => 0) t = 0 := by
    intro t ht
    simp only [windowMeasure, ht, Measure.restrict_empty]
  refine ⟨{
    point := fun _ => q₀
    regular := ∅
    density := fun _ => 0
    densityMeasurable := measurable_const
    domainOpen := fun h => (by norm_num at h)
    densityOnDomain := fun h => (by norm_num at h)
    densitySmooth := contDiffOn_const
    densityPositive := by rw [hlarge]; simp
    densityValue := by rw [hlarge]; exact fun _ hz => hz.elim
    regularOpen := isOpen_empty
    regularSub := Set.empty_subset _
    centerAgreement := by simp
    shellSub := by rw [hclosed]; exact Set.empty_subset _
    baseContinuous := by rw [hlarge]; exact continuousOn_empty base
    partitionImage := by rw [hsmall, Set.image_empty]
    smallLarge := by rw [hsmall]; simp
    sourceImageOpen := by rw [hlarge, Set.image_empty]; exact isOpen_empty
    sourceSaturated := by rw [hlarge, Set.image_empty]; simp
    nullException := by rw [hsmall]; simp
    measureAt := ?_
    pointMeasurable := measurable_const.aemeasurable
    pointPushforward := by simp [hmass _ hsmall]
    aePoint := by simp [hmass _ hsmall]
  }⟩
  intro t ht
  rw [hlarge, Set.subset_empty_iff] at ht
  rw [hmass t ht]
  simp

private theorem original_geometry_to_physical_window {M P : Type*} [MeasurableSpace M]
    [TopologicalSpace M] [TopologicalSpace P] (μ : Measure M) (inc : M → P)
    {domain regular : Set GaugeZ} {base : GaugeZ → P} {nativeDensity : GaugeZ → ℝ}
    {W : Set P} {r : ℝ}
    (point : GaugeZ → M)
    (hD : IsOpen domain) (hReg : IsOpen regular) (hRegDom : regular ⊆ domain)
    (hBase : ContinuousOn base domain) (hPoint : ∀ z ∈ regular, inc (point z) = base z)
    (hr : 0 < r) (hShell : closedGaugeBall (4*r) ⊆ domain)
    (hNull : (volume : Measure GaugeZ) (domain \ regular) = 0)
    (hW : W = base '' openGaugeBall r)
    (ρ : GaugeZ → ℝ) (hρMeas : Measurable ρ) (hρSmooth : ContDiffOn ℝ ∞ ρ domain)
    (hρPos : ∀ z ∈ domain, 0 < ρ z ∧ ρ z = nativeDensity z)
    (hGeom : ∀ t : ℝ, 0 < t → t ≤ 4*r →
      IsOpen (base '' openGaugeBall t) ∧
      (∀ z ∈ domain, base z ∈ base '' openGaugeBall t ↔ z ∈ openGaugeBall t) ∧
      windowMeasure ρ t Set.univ < ⊤ ∧
      AEMeasurable point (windowMeasure ρ t) ∧
      (∀ᵐ z ∂windowMeasure ρ t, z ∈ regular ∧ z ∈ openGaugeBall t) ∧
      Measure.map point (windowMeasure ρ t) = μ.restrict (inc ⁻¹' (base '' openGaugeBall t))) :
    ∃ window : PhysicalWindow μ inc domain base nativeDensity W r,
      window.point = point ∧ window.regular = regular ∧ window.density = ρ := by
  have hBig : openGaugeBall (4*r) ⊆ domain := Metric.ball_subset_closedBall.trans hShell
  obtain ⟨hWOpen, hWSat, hWMass, hQ, hAe, hPush⟩ := hGeom r hr (by linarith)
  obtain ⟨hSrcOpen, hSrcSat, hSrcMass, _, _, _⟩ := hGeom (4*r) (by positivity) le_rfl
  refine ⟨⟨point, regular, ρ, hρMeas, (fun _ => hD), (fun _ => ⟨hρSmooth, hρPos⟩), hρSmooth.mono hBig, fun z hz => (hρPos z (hBig hz)).1,
    fun z hz => (hρPos z (hBig hz)).2, hReg, hRegDom, hPoint, hShell, hBase.mono hBig, hW, ?_, hSrcOpen, hSrcSat, ?_, ?_,
    hQ, ?_, hAe⟩, rfl, rfl, rfl⟩
  · intro z hz
    rw [hW]
    exact hWSat z hz
  · refine measure_mono_null ?_ hNull
    intro z hz
    exact ⟨hBig (Metric.ball_subset_ball (by linarith) hz.1), hz.2⟩
  · intro t ht
    have hMeasure : windowMeasure ρ t ≤ windowMeasure ρ (4*r) :=
      Measure.restrict_mono ht le_rfl
    exact (hMeasure Set.univ).trans_lt hSrcMass
  · rwa [hW]

private abbrev ordinaryDirection (i : Fin 4) : GaugeZ := EuclideanSpace.single i (1 : ℝ)

private abbrev classicalDirection (i : Fin 4) : GaugeZ :=
  letI := Classical.propDecidable
  EuclideanSpace.single i (1 : ℝ)

private theorem classicalDirection_eq (i : Fin 4) :
    classicalDirection i = ordinaryDirection i := by
  apply PiLp.ext
  intro j
  by_cases h : j = i <;> simp [classicalDirection, ordinaryDirection, h]

private abbrev ordinaryDerivatives {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : List (Fin 4)) (f : GaugeZ → F) : GaugeZ → F :=
  word.foldr (fun i v z => fderiv ℝ v z (ordinaryDirection i)) f

private theorem cutoff_zero_extension {f : GaugeZ → ℝ} {O K : Set GaugeZ}
    (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O)
    (hf : ContDiffOn ℝ ∞ f O) (hZero : ∀ z ∈ O, z ∉ K → f z = 0) :
    ContDiff ℝ ∞ (O.indicator f) ∧ tsupport (O.indicator f) ⊆ K := by
  have hSupport : support (O.indicator f) ⊆ K := by
    intro z hz
    by_contra hzn
    apply hz
    by_cases hzo : z ∈ O
    · simp [hzo, hZero z hzo hzn]
    · simp [hzo]
  refine ⟨contDiff_iff_contDiffAt.2 ?_, closure_minimal hSupport hK⟩
  intro z
  by_cases hz : z ∈ O
  · exact (hf.contDiffAt (hO.mem_nhds hz)).congr_of_eventuallyEq <|
      Filter.Eventually.mono (hO.mem_nhds hz) (fun x hx => Set.indicator_of_mem hx f)
  · have hzK : z ∈ Kᶜ := fun hzK => hz (hKO hzK)
    exact contDiffAt_const.congr_of_eventuallyEq <|
      Filter.Eventually.mono (hK.isOpen_compl.mem_nhds hzK)
        (fun x hx => notMem_support.mp (fun h => hx (hSupport h)))

private theorem continuous_norm_bound_closed_ball {f g : GaugeZ → GaugeX} {r c : ℝ}
    (hr : 0 < r) (hf : ContinuousOn f (closedGaugeBall r))
    (hg : ContinuousOn g (closedGaugeBall r))
    (h : ∀ z ∈ openGaugeBall r, ‖f z - g z‖ ≤ c) :
    ∀ z ∈ closedGaugeBall r, ‖f z - g z‖ ≤ c := by
  have hh := (hf.sub hg).norm
  intro z hz
  have hClosure : closure (openGaugeBall r) = closedGaugeBall r := closure_ball _ hr.ne'
  letI : NeBot (𝓝[openGaugeBall r] z) :=
    mem_closure_iff_nhdsWithin_neBot.1 (hClosure.symm ▸ hz)
  exact le_of_tendsto ((hh z hz).mono_left (nhdsWithin_mono _ Metric.ball_subset_closedBall))
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[openGaugeBall r] z, x ∈ openGaugeBall r).mono h)

private theorem restrict_mixed_convergence {f : ℕ → GaugeZ → GaugeX}
    {g : GaugeZ → GaugeX} {μ ν : Measure GaugeZ} {p : ℝ≥0∞}
    (hν : ν ≤ μ)
    (h : Tendsto (fun n => eLpNorm (fun z => f n z - g z) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => f n z - g z) p ν) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => eLpNorm_mono_measure (fun z => f n z - g z) hν)

private theorem ordinaryDerivatives_zero (w : List (Fin 4)) :
    ordinaryDerivatives w (fun _ => (0 : GaugeX)) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext z
    change fderiv ℝ (ordinaryDerivatives w (fun _ => (0 : GaugeX))) z
      (ordinaryDirection i) = 0
    rw [ih]
    change (fderiv ℝ (Function.const GaugeZ (0 : GaugeX)) z) (ordinaryDirection i) = 0
    rw [fderiv_const]
    rfl

private def mixedExponent (m : ℕ) (word : List (Fin 4)) : ℝ≥0∞ :=
  if word.length + 4 ≤ m then ∞ else if word.length + 2 ≤ m then 8 else
    if word.length + 1 ≤ m then 4 else 2

private structure SourceProfiles (m : ℕ) (ρ : GaugeZ → ℝ) (r : ℝ) where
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

private theorem sourceProfiles_empty (m : ℕ) (ρ : GaugeZ → ℝ) :
    Nonempty (SourceProfiles m ρ (-1)) := by
  refine ⟨⟨fun _ _ => 0, fun _ => 0, fun _ _ => 0, fun _ => contDiff_const,
    fun _ => HasCompactSupport.zero, fun _ => ?_, continuousOn_const,
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : GaugeX)) atTop (𝓝 0)).tendstoUniformlyOn_const _, Filter.EventuallyEq.rfl, ?_⟩⟩
  · simp
  · intro w _
    simp only [ordinaryDerivatives_zero, sub_self, eLpNorm_fun_zero]
    exact ⟨MemLp.zero, fun _ => MemLp.zero, tendsto_const_nhds⟩

private structure RecipientWeakProfile (m : ℕ) (ρ : GaugeZ → ℝ) (r : ℝ)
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

private theorem empty_recipient_weak_profile (m : ℕ) (ρ : GaugeZ → ℝ)
    (off : Set GaugeZ) (source : SourceProfiles m ρ (-1))
    (tensorRead : ∀ k : ℕ, GaugeWord k → GaugeZ → GaugeX) :
    Nonempty (RecipientWeakProfile m ρ (-1) off source tensorRead) := by
  have hMass : windowMeasure ρ (-1) = (0 : Measure GaugeZ) := by
    simp only [windowMeasure, Metric.ball_eq_empty.mpr (by norm_num : (-1 : ℝ) ≤ 0),
      Measure.restrict_empty]
  refine ⟨⟨fun _ _ => 0, fun _ _ _ _ => 0, fun _ => contDiffOn_const,
    contDiffOn_const, fun _ _ => 0, ?_, ?_, ?_⟩⟩
  · intro k hk w
    simp [hMass, Filter.EventuallyEq]
  · simp [hMass, Filter.EventuallyEq]
  · intros
    simp [hMass]

open private frameEnd frameEnd_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
open private actual_su2_is_fixed OriginalSU2 from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

private def movePhysicalRead {Q : Type*} (B : Q → Type*)
    [∀ q, AddCommMonoid (B q)] [∀ q, Module ℝ (B q)] {q q' : Q}
    (h : q = q') (L : B q' →ₗ[ℝ] GaugeX) : B q →ₗ[ℝ] GaugeX :=
  h.symm ▸ L

private theorem movePhysicalRead_apply {Q : Type*} (B : Q → Type*)
    [∀ q, AddCommMonoid (B q)] [∀ q, Module ℝ (B q)] {q q' : Q}
    (h : q = q') (L : B q' →ₗ[ℝ] GaugeX) (T : ∀ q, B q) :
    movePhysicalRead B h L (T q) = L (T q') := by
  subst q'
  rfl

private theorem translatedGaugeBall (c : GaugeZ) (r : ℝ) :
    (fun z : GaugeZ => c+z) '' openGaugeBall r = Metric.ball c r := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] at *
    simpa using hz
  · intro hx
    refine ⟨x-c, ?_, by abel⟩
    simpa only [Metric.mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hx

private theorem windowMeasure_original {ρ d₀ : GaugeZ → ℝ} {r : ℝ}
    (h : Set.EqOn ρ d₀ (openGaugeBall r)) :
    windowMeasure ρ r = ((volume : Measure GaugeZ).restrict (openGaugeBall r)).withDensity
      (fun z => ENNReal.ofReal (d₀ z)) := by
  rw [windowMeasure_weighted]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  rw [h hz]

open private project retract project_formula retract_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
open private frameEnd_norm from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
open private projected_norm_lower from
  KnotHolonomy.ProofExecution20261113.OriginalASDOnePartitionGivesTheSameSmoothNormalizedGauges
open private actual_su_in_unitary_frame from
  KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm

open private continuousGauge_ext_map from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

private theorem closedGraph_of_empty_complement
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (one : S.Gauge)
    (hNoPoints : IsEmpty (ASDGeometry.Complement S.completion))
    (u : ASDWeightedGauge.ContinuousGauge S.bundle)
    (jets : ASDWeightedGauge.PositiveJetSpace S.measure S.order) :
    (u, jets) ∈ ASDWeightedGauge.GaugeJetSet S.bundle S.endGeometry S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order := by
  have hg : one.val.1 = u := by
    apply continuousGauge_ext_map
    funext q
    exact (hNoPoints.false q).elim
  have hj : one.val.2 = jets := by
    apply PiLp.ext
    intro j
    apply Lp.ext
    exact ae_of_all _ (fun q => (hNoPoints.false q).elim)
  have hp : one.val = (u, jets) := Prod.ext hg hj
  exact hp ▸ one.property

private theorem eLpNorm_slot_change_decEq {α : Type*} [MeasurableSpace α]
    {k : ℕ} (μ : Measure α)
    (f : α → EuclideanSpace ℝ ((Fin k → Fin 4) × Fin ASDWeightedGauge.endCoefficientDimension))
    (p : ℝ≥0∞) (d₁ d₂ : DecidableEq (Fin k)) :
    (letI := d₁; eLpNorm f p μ) = (letI := d₂; eLpNorm f p μ) := by
  have h : d₁ = d₂ := Subsingleton.elim _ _
  subst h
  rfl

private theorem same_core_enters_closed_graph :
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
  let μ := S.measure;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let DE := S.nativeEnd;
  let m := S.order;
  let Gauge := ASDWeightedGauge.ContinuousGauge E;
  let J := ASDWeightedGauge.PositiveJetSpace μ m;
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A DE m;
  let graph := ASDWeightedGauge.coreGraphMap E H S.atlas g μ A DE m;
  let pos := ASDWeightedGauge.positiveJetMap E H S.atlas g μ A DE m;
  let frame := fun (a : M) => trivializationAt X Y a;
  let value := fun (u : Gauge) (q : M) => (show Y q from (u.map q).toContinuousLinearMap);
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let I : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let removeTrace := fun a : X => a - (((trace a) / 2 : ℂ) • I);
  ∀ (u : Gauge) (jets : J) (v : ℕ → Core) (raw : ℕ → ASDWeightedGauge.EndSection E)
    (P : X →L[ℝ] X),
    (∀ a, P a = ((trace a).re / 2) • I + removeTrace (skew a)) →
    (∀ n (a q : M) (h : q ∈ (frame a).baseSet),
      let e := (frame a).continuousLinearEquivAt ℝ q h;
      let r := P (e (raw n q));
      e (value (graph (v n)).1 q) = (‖r‖)⁻¹ • r) →
    ∀ (ε : ℕ → ℝ) (D : ℝ), (∀ n, 0 ≤ ε n ∧ ε n ≤ (1/4 : ℝ)) → Tendsto ε atTop (nhds 0) →
      0 ≤ D → (∀ n q, ‖raw n q - value u q‖ ≤ ε n) →
      (∀ n (j : Fin m),
        let f := fun x : M => WithLp.ofLp (pos (v n)) j x - WithLp.ofLp jets j x;
        (letI := Classical.propDecidable; eLpNorm f 2 μ) ≤ ENNReal.ofReal (ε n * D)) →
      (u, jets) ∈ ASDWeightedGauge.GaugeJetSet E H S.atlas g μ A DE m := by
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : MeasurableSpace M := borel M
  intro μ g A DE m Gauge J Core graph pos frame value op ofOp I adj trace skew removeTrace u jets v raw P hP
    hNormalize ε D hε hε0 hD hRaw hSlots
  have hStored (n : ℕ) (j : Fin m) :
      ‖WithLp.ofLp (pos (v n)) j - WithLp.ofLp jets j‖ ≤ ε n * D := by
    have hSwap := eLpNorm_slot_change_decEq μ
      (fun x : M => WithLp.ofLp (pos (v n)) j x - WithLp.ofLp jets j x) 2
      (instDecidableEqFin (CovariantSobolev.tensorRank 0 j.succ.val))
      (fun a b => Classical.propDecidable (a = b))
    exact stored_slot_error _ _ (mul_nonneg (hε n).1 hD) (hSwap.le.trans (hSlots n j))
  exact (OriginalASDUniformPhysicalGaugesAndGlobalJetsGiveTheirGraph.the_same_normalized_native_gauges_with_global_positive_errors_enter_the_original_graph
      S u jets v raw P hP hNormalize ε D hε hε0 hD hRaw hStored).2.2

private theorem core_error_has_its_original_tensor_representative :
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
  let g := S.metricData.metric;
  let μ := S.measure;
  let A := S.reference.val.val;
  let DE := S.nativeEnd;
  let m := S.order;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := Y);
  let weight := fun (k : ℕ) (B : Tensor k) => CovariantWeakSobolev.weightedTensor X g b (fun _ => 1) B;
  let Gauge := ASDWeightedGauge.ContinuousGauge E;
  let J := ASDWeightedGauge.PositiveJetSpace μ m;
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A DE m;
  let rank := fun j : Fin m => CovariantSobolev.tensorRank 0 j.succ.val;
  let pos := ASDWeightedGauge.positiveJetMap E H S.atlas g μ A DE m;
  ∀ (u : Gauge) (jets : J) (T : ASDWeightedGauge.WeakJets E m),
    ASDWeightedGauge.WeakJetRealization E H g μ A DE m u jets T →
  ∀ (v : ASDConfiguration.SmoothGauge E) (vCore : Core), vCore.val = v →
  ∀ (hs : CovariantSobolev.SmoothTensor X
      (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v)))
    (j : Fin m),
    let B := EndHigherCovariantJets.smoothEndJetTensor E H g A DE
      (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v))
      hs j.succ.val;
    let err : Tensor (rank j) := fun q => B q - T j.succ q;
    (fun q => WithLp.ofLp (pos vCore) j q - WithLp.ofLp jets j q) =ᵐ[μ]
      weight (rank j) err := by
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : MeasurableSpace M := borel M
  intro Z g μ A DE m b Tensor weight Gauge J Core rank pos u jets T hT v vCore hv hs j B err
  subst v
  have hRep := MemLp.coeFn_toLp (vCore.property.2.2 j)
  have hWeak := hT.2.2 j
  filter_upwards [hRep, hWeak] with q hq hWeakq
  change ((vCore.property.2.2 j).toLp _ : Lp _ 2 μ) q -
    WithLp.ofLp jets j q = weight (rank j) err q
  rw [hq, ← hWeakq]
  apply PiLp.ext
  intro l
  simp only [weight, err, B, CovariantWeakSobolev.weightedTensor, CovariantSobolev.weightedJet,
    PiLp.toLp_apply, one_mul, PiLp.sub_apply, sub_apply, CovariantSobolev.metricFiberCoefficient,
    map_sub, mul_sub, Finset.sum_sub_distrib]
  rw [EndHigherCovariantJets.smoothEndJetTensor_full_value]
  simp only [X, b, Fin.val_succ, Finsupp.sub_apply, mul_sub, Finset.sum_sub_distrib]; rfl


private theorem finish_from_transfer_bundle :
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
  letI := Classical.propDecidable;
  let Z := Model 4;
  let Tan := TangentSpace (𝓡 4) (M := M);
  let Pbase := Completion.Ambient disk;
  let inc : M → Pbase := Subtype.val;
  let m := S.order;
  let g := S.metricData.metric;
  let μ := S.measure;
  let A := S.reference.val.val;
  let DE := S.nativeEnd;
  let Chart := (M × (Z ≃L[ℝ] Z)) ⊕ Completion.Surface disk;
  let origin := fun s : Completion.Surface disk =>
    (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s);
  let regular := fun a : M × (Z ≃L[ℝ] Z) => extChartAt (𝓡 4) a.1;
  let ordCoord := fun (a : M × (Z ≃L[ℝ] Z)) (z : Z) => regular a a.1 + a.2 z;
  let domain : Chart → Set Z := fun w =>
    match w with
    | Sum.inl a => ordCoord a ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a.1
    | Sum.inr s => (fun z : Z => origin s + z) ⁻¹'
        ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart;
  let base : Chart → Z → Completion.Ambient disk := fun w =>
    match w with
    | Sum.inl a => fun z => ((regular a).symm (ordCoord a z)).val
    | Sum.inr s => fun z => ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart (origin s + z);
  let endFrame := fun a : M => trivializationAt X Y a;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let read : ∀ (w : Chart) (z : Z) (q : M), q.val = base w z → Y q → X :=
    fun w => match w with
    | Sum.inl a => fun _ q _ T =>
        if hq : q ∈ (endFrame a.1).baseSet then
          (endFrame a.1).continuousLinearEquivAt ℝ q hq T
        else 0
    | Sum.inr s => fun z q hq T =>
        let C := S.atlas.charts s;
        if hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart then
          let off : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨origin s + z, hz⟩;
          let q' := ASDAdjoint.coverPoint ν C.chart off;
          let h : q = q' := Subtype.ext hq;
          let T' : Y q' := Eq.mp (congrArg (fun p : M => Y p) h) T;
          let F := C.unitaryFrame off;
          ofOp (F.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q') T').comp
              F.symm.toContinuousLinearEquiv.toContinuousLinearMap))
        else 0;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let U := fun s => ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart;
  let Φ := fun s => ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart;
  let liftRead := fun (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart)
      (P : Y (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) =>
    let C := (S.atlas.charts s).unitaryFrame z;
    ofOp (C.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ASDAdjoint.FrobeniusEnd.toEnd _ P).comp C.symm.toContinuousLinearEquiv.toContinuousLinearMap));
  let value := fun (u : ASDWeightedGauge.ContinuousGauge E) (q : M) =>
    (show Y q from (u.map q).toContinuousLinearMap);
  let I : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let removeTrace := fun a : X => a - (((trace a) / 2 : ℂ) • I);
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
  let SU := fun a : X =>
    (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
  let d := ordinaryDirection;
  let Kball := fun r : ℝ => Metric.closedBall (0 : Z) r;
  let Ball := fun r : ℝ => Metric.ball (0 : Z) r;
  let oneFrame : Z ≃L[ℝ] Z := ContinuousLinearEquiv.refl ℝ Z;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := Y);
  let At := fun (k : ℕ) (q : M) =>
    ContinuousMultilinearMap ℝ (fun _ : Fin k => TangentSpace (𝓡 4) q) (Y q);
  let weight := fun (k : ℕ) (B : Tensor k) => CovariantWeakSobolev.weightedTensor X g
    ASDWeightedGauge.endCoefficientBasis (fun _ => 1) B;
  let nativeDensity : Chart → Z → ℝ := fun a =>
    match a with
    | .inl b => fun z => PhysicalChartL2Comparison.chartDensity G g b.1 (ordCoord b z)
    | .inr s => fun z => OriginalASDDataToCoulombQuotient.originalConeVolumeDensity
        ν (S.metricData.surfaceMetrics s) (origin s + z);
  let nonramified : Chart → Set Z := fun a =>
    match a with
    | .inl _ => domain a
    | .inr s => (fun z : Z => origin s + z) ⁻¹'
        ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart;
  let localCoefficients := fun (chart : Chart)
      (C : Fin 4 → Z → X →L[ℝ] X) (Γ : Z → Fin 4 → Fin 4 → Fin 4 → ℝ) =>
    match chart with
    | .inl a =>
      (∀ b z (x : X), C b z x = ∑ out : Fin ASDWeightedGauge.endCoefficientDimension,
        (∑ j : Fin ASDWeightedGauge.endCoefficientDimension,
          CovariantWeakSobolev.connectionCoefficient X DE.val ASDWeightedGauge.endCoefficientBasis
            a.1 b out j (extChartAt (𝓡 4) a.1 a.1 + z) *
              ASDWeightedGauge.endCoefficientBasis.repr x j) • ASDWeightedGauge.endCoefficientBasis out) ∧
      Γ = fun z i j l => CovariantSobolev.christoffel g a.1 (extChartAt (𝓡 4) a.1 a.1 + z) l i j
    | .inr s =>
      let Ch := S.atlas.charts s;
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν Ch.chart;
      let pc := ASDAdjoint.coverPoint ν Ch.chart;
      let tc := ASDAdjoint.coverTangent ν Ch.chart;
      ∃ (gc : SmoothMetric (n := 4) Z) (BEnd : Z → Z →L[ℝ] X →L[ℝ] X),
        (∀ (z : U₀) (u v : Z), gc.tensor z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
            g.tensor (pc z) (tc z u) (tc z v)) ∧
        (∀ v : Z, ContDiffOn ℝ ∞ (fun z => (BEnd z v : X →L[ℝ] X)) (U s)) ∧
        (∀ t : ASDWeightedGauge.EndSection E, ASDWeightedGauge.SmoothEndSection E H t →
          let a : Z → X := fun z => if hz : z ∈ U₀ then
            liftRead s ⟨z,hz⟩ (t (pc ⟨z,hz⟩)) else 0;
          ContDiffOn ℝ ∞ a U₀ ∧
            ∀ (z : U₀) (v : Z), fderiv ℝ a z.val v + BEnd z.val v (a z.val) =
              liftRead s z (DE.val t (pc z) (tc z v))) ∧
        C = (fun i z => BEnd (origin s + z) (d i)) ∧
        Γ = (fun z i j l => (OriginalASDDataToCoulombQuotient.originalCoverChristoffelLinear gc
          (origin s+z) (d i) (d j)).ofLp l);
  0 < ν → S.GeometryConditions →
  (∀ a : M, @Measurable M (Z →L[ℝ] Z) (borel M) (borel (Z →L[ℝ] Z))
    (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Z Tan q).symmL ℝ q))) →
  (∀ a : M, @Measurable M (X →L[ℝ] X) (borel M) (borel (X →L[ℝ] X))
    (fun q => ((trivializationAt X Y q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt X Y a).symmL ℝ q))) →
  ∀ (u : ASDWeightedGauge.ContinuousGauge E)
    (jets : ASDWeightedGauge.PositiveJetSpace μ m)
    (T₀ : ASDWeightedGauge.WeakJets E m),
    ASDWeightedGauge.WeakJetRealization E H g μ A DE m u jets T₀ →
  ∀ (W : ℕ → Set Pbase) (η : ℕ → Pbase → ℝ),
    LocallyFinite (fun i => tsupport (η i)) →
  ∀ (Irec : ℕ → Finset ℕ),
    (∀ i j, i ∈ Irec j ↔ (tsupport (η i) ∩ closure (W j)).Nonempty) →
    (∀ (Q : ℕ → Set Z) (qMap : ℕ → Z → Pbase) (μs : ℕ → Measure Z),
      (∀ j, IsOpen (Q j) ∧ ContinuousOn (qMap j) (Q j) ∧ MapsTo (qMap j) (Q j) (W j)) →
      let νm := fun j => (μs j).restrict (Q j);
      ∀ (m' : ℕ), 4 ≤ m' →
        let exponent : List (Fin 4) → ℝ≥0∞ := mixedExponent m';
        ∀ (u' : ℕ → Z → X), (∀ j z, z ∈ Q j → ‖u' j z‖ ≤ 1) →
        ∀ (v : ℕ → ℕ → ℕ → Z → X) (lim : ℕ → ℕ → List (Fin 4) → Z → X),
          (∀ i j n, ContDiff ℝ ∞ (v i j n)) →
          (∀ i j n z, z ∈ Q j → qMap j z ∉ tsupport (η i) → v i j n z = 0) →
          (∀ i j, TendstoUniformlyOn (v i j) (fun z => η i (qMap j z) • u' j z) atTop (Q j)) →
          (∀ i j word, word.length ≤ m' →
            MemLp (lim i j word) (exponent word) (νm j) ∧
            (∀ n, MemLp (ordinaryDerivatives word (v i j n)) (exponent word) (νm j)) ∧
            Tendsto (fun n => eLpNorm (fun z => ordinaryDerivatives word (v i j n) z - lim i j word z)
              (exponent word) (νm j)) atTop (nhds 0)) →
        ∀ (ε δ' : ℕ → ℝ), (∀ n, 0 < ε n) → Antitone ε → Tendsto ε atTop (nhds 0) →
          (∀ j, 0 < δ' j) → Summable δ' →
          ∃ (select : ℕ → ℕ → ℕ) (raw : ℕ → ℕ → Z → X)
            (jet : ℕ → List (Fin 4) → Z → X) (B : ℕ → ℝ),
            (∀ i, Monotone (select i)) ∧ (∀ i n, n ≤ select i n) ∧ (∀ j, 1 ≤ B j) ∧
            (∀ j n z, raw j n z = ∑ i ∈ Irec j, v i j (select i n) z) ∧
            (∀ j word z, jet j word z = ∑ i ∈ Irec j, lim i j word z) ∧
            (∀ j n, ContDiff ℝ ∞ (raw j n)) ∧
            (∀ j n z, z ∈ Q j → ‖raw j n z - u' j z‖ ≤ ε n * δ' j ∧ ‖raw j n z‖ ≤ B j) ∧
            (∀ j, TendstoUniformlyOn (raw j) (u' j) atTop (Q j)) ∧
            (∀ j, (fun z => jet j [] z) =ᵐ[νm j] u' j) ∧
            (∀ j n word z, ordinaryDerivatives word (raw j n) z = ∑ i ∈ Irec j,
              ordinaryDerivatives word (v i j (select i n)) z) ∧
            (∀ j n word, word.length ≤ m' →
              MemLp (jet j word) (exponent word) (νm j) ∧
              MemLp (ordinaryDerivatives word (raw j n)) (exponent word) (νm j) ∧
              eLpNorm (ordinaryDerivatives word (raw j n)) (exponent word) (νm j) ≤ ENNReal.ofReal (B j) ∧
              eLpNorm (fun z => ordinaryDerivatives word (raw j n) z - jet j word z) (exponent word) (νm j) ≤
                ENNReal.ofReal (ε n * δ' j)) ∧
            ∀ j N n n', N ≤ n → N ≤ n' →
              (∀ z ∈ Q j, ‖raw j n z - raw j n' z‖ ≤ 2 * ε N * δ' j) ∧
              ∀ word, word.length ≤ m' →
                eLpNorm (fun z => ordinaryDerivatives word (raw j n) z - ordinaryDerivatives word (raw j n') z)
                  (exponent word) (νm j) ≤ ENNReal.ofReal (2 * ε N * δ' j)) →
  ∀ (chartIndex : ℕ → Chart) (radius : ℕ → ℝ),
    (∀ i, W i ≠ ∅ → 0 < radius i) →
  ∀ (win : ∀ i, PhysicalWindow μ inc (domain (chartIndex i)) (base (chartIndex i))
      (nativeDensity (chartIndex i)) (W i) (radius i)),
    (∀ i, W i ≠ ∅ → (win i).regular = nonramified (chartIndex i)) →
  let Bsmall := fun i => Ball (radius i);
  let Ksmall := fun i => Kball (radius i);
  let Qbuffer := fun i => Ball (2 * radius i);
  let Usource := fun i => Ball (4 * radius i);
  let phys := fun i => windowMeasure (win i).density (radius i);
  let ambientMass := fun i =>
    (volume : Measure Z).withDensity (fun z => ENNReal.ofReal ((win i).density z));
  let qp := fun i => (win i).point;
  let Ω := fun i => inc ⁻¹' W i;
  (⋃ i, Ω i) = univ →
  (∀ i, IsOpen (Ω i) ∧ AEMeasurable (qp i) (phys i) ∧
    Measure.map (qp i) (phys i) = μ.restrict (Ω i) ∧ phys i univ < ⊤) →
  (∀ i, Bsmall i ⊆ Qbuffer i) →
  (∀ i, Qbuffer i ⊆ Usource i) →
  (∀ i, Ksmall i ⊆ Usource i) →
  (∀ i, Qbuffer i ⊆ domain (chartIndex i)) →
  ∀ (readAt : ∀ (i k : ℕ), GaugeWord k → ∀ z : Z, At k (qp i z) →ₗ[ℝ] X),
    (∀ i, W i = ∅ → ∀ k w z, readAt i k w z = 0) →
  let readTensor := fun (i k : ℕ) (T : Tensor k) (w : GaugeWord k) (z : Z) =>
    readAt i k w z (T (qp i z));
  (∀ (i : ℕ) (hi : W i ≠ ∅) (a : M) (_ : chartIndex i = .inl (a, oneFrame))
      (k : ℕ) (B : Tensor k) (w : GaugeWord k) (z : Z),
    readTensor i k B w z =
      let x := ordCoord (a, oneFrame) z;
      let q := (regular (a, oneFrame)).symm x;
      (endFrame a).continuousLinearMapAt ℝ q (B q (fun j => chartFrame a x (w j)))) →
  (∀ (i : ℕ) (hi : W i ≠ ∅) (s : Completion.Surface disk) (_ : chartIndex i = .inr s)
      (k : ℕ) (B : Tensor k) (w : GaugeWord k) (z : Z),
    readTensor i k B w z =
      if hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart then
        let off : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart := ⟨origin s + z, hz⟩;
        let q := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart off;
        liftRead s off (B q (fun j => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart off (d (w j))))
      else 0) →
  ∀ (Lphys : ℕ → ℝ),
    (∀ i, 0 < Lphys i) →
    (∀ i k, 1 ≤ k → k ≤ m → ∀ B : Tensor k, MemLp (weight k B) 2 μ →
      (∀ w, MemLp (readTensor i k B w) 2 (phys i)) →
      eLpNorm (weight k B) 2 (μ.restrict (Ω i)) ≤
        ENNReal.ofReal (Lphys i) * ∑ w : GaugeWord k, eLpNorm (readTensor i k B w) 2 (phys i)) →
  (∀ i, W i ≠ ∅ → (∃ a : M, chartIndex i = .inl (a, oneFrame)) ∨
    ∃ s : Completion.Surface disk, chartIndex i = .inr s) →
  ∀ (srcValue : ℕ → Z → X),
    (∀ i, ContinuousOn (srcValue i) (Usource i)) →
    (∀ i, ∀ z ∈ Ksmall i, SU (srcValue i z)) →
  ∀ (Cconnection : ℕ → Fin 4 → Z → X →L[ℝ] X)
    (GammaChart : ℕ → Z → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (weakSlots : ∀ i k, GaugeWord k → Lp X 2 (phys i)),
    (∀ i b, ContDiffOn ℝ ∞ (Cconnection i b) (Usource i)) →
    (∀ i, ContDiffOn ℝ ∞ (GammaChart i) (Usource i)) →
    (∀ i, (weakSlots i 0 Fin.elim0 : Z → X) =ᵐ[phys i] srcValue i) →
    (∀ i k, k < m → ∀ b (w : GaugeWord k) (v : Z → X),
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ openGaugeBall (radius i) ∩ (win i).regular →
      let δρ := fun z => fderiv ℝ v z (d b) +
        (fderiv ℝ (win i).density z (d b) / (win i).density z) • v z;
      let correction := fun z => Cconnection i b z (weakSlots i k w z) -
        ∑ l : Fin k, ∑ j : Fin 4, GammaChart i z b (w l) j •
          weakSlots i k (@Function.update (Fin k) (fun _ => Fin 4) (instDecidableEqFin k) w l j) z;
      (∫ z, inner ℝ (weakSlots i (k+1) (Fin.cons b w) z) (v z) ∂phys i) =
        -(∫ z, inner ℝ (weakSlots i k w z) (δρ z) ∂phys i) +
        (∫ z, inner ℝ (correction z) (v z) ∂phys i)) →
    (∀ (i : ℕ) (_ : W i ≠ ∅) (j : Fin m)
        (w : GaugeWord (CovariantSobolev.tensorRank 0 j.succ.val)),
      let word : GaugeWord j.succ.val := fun l => w (Fin.cast (tensorRank_zero j.succ.val).symm l);
      (weakSlots i j.succ.val word : Z → X) =ᵐ[phys i]
        readTensor i (CovariantSobolev.tensorRank 0 j.succ.val) (T₀ j.succ) w) →
    (∀ (i : ℕ) (a : M), W i ≠ ∅ → chartIndex i = .inl (a, oneFrame) →
      ∀ b z (x : X), Cconnection i b z x = ∑ out : Fin ASDWeightedGauge.endCoefficientDimension,
        (∑ j : Fin ASDWeightedGauge.endCoefficientDimension,
          CovariantWeakSobolev.connectionCoefficient X DE.val ASDWeightedGauge.endCoefficientBasis
            a b out j (extChartAt (𝓡 4) a a + z) *
              ASDWeightedGauge.endCoefficientBasis.repr x j) • ASDWeightedGauge.endCoefficientBasis out) →
    (∀ (i : ℕ) (a : M), W i ≠ ∅ → chartIndex i = .inl (a, oneFrame) →
      GammaChart i = fun z k j l => CovariantSobolev.christoffel g a (extChartAt (𝓡 4) a a + z) l k j) →
    (∀ (i : ℕ) (s : Completion.Surface disk), chartIndex i = .inr s → W i ≠ ∅ →
      localCoefficients (.inr s) (Cconnection i) (GammaChart i)) →
  ∀ (sections : ℕ → ℕ → ∀ q : M, Y q)
    (liftSections : Completion.Surface disk → ℕ → ℕ → Z → X),
    (∀ s i n (z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart),
      liftSections s i n z.val = liftRead s z (sections i n (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))) →
    (∀ (u' : ASDWeightedGauge.ContinuousGauge E)
        (select : ℕ → ℕ → ℕ) (ε : ℕ → ℝ),
      (∀ n, 0 ≤ ε n ∧ ε n ≤ (1/4 : ℝ)) → Tendsto ε atTop (nhds 0) →
      (∀ j n q, η j q.val ≠ 0 → ‖sections j (select j n) q - value u' q‖ ≤ ε n) →
      let raw := fun (n : ℕ) (q : M) => ∑ᶠ j, η j q.val • sections j (select j n) q;
      let rawL := fun (s : Completion.Surface disk) (n : ℕ) (z : Z) =>
        ∑ᶠ j, η j (Φ s z) • liftSections s j (select j n) z;
      let Dcl := fun (word : List (Fin 4)) (f : Z → X) =>
        word.foldr (fun k g y => fderiv ℝ g y (classicalDirection k)) f;
      ∃ (P : X →L[ℝ] X) (R : X → X)
        (v : ℕ → ASDConfiguration.SmoothGauge E) (uL : Completion.Surface disk → Z → X),
        (∀ a, P a = ((trace a).re / 2) • I + removeTrace (skew a)) ∧
        (∀ a, R a = (‖P a‖)⁻¹ • P a) ∧
        (∀ n, ASDWeightedGauge.SmoothEndSection E H (raw n) ∧ ASDWeightedGauge.OrbifoldSmoothGauge E S.atlas (v n)) ∧
        (∀ n q, ‖raw n q - value u' q‖ ≤ ε n) ∧
        (∀ n (a q : M) (h : q ∈ (endFrame a).baseSet),
          let e := (endFrame a).continuousLinearEquivAt ℝ q h;
          let r := R (e (raw n q));
          e (value (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n)) q) = r ∧
          ((v n).map q).symm.toContinuousLinearMap =
            (ASDAdjoint.FrobeniusEnd.toEnd _ (e.symm r)).adjoint) ∧
        (∀ s, ContinuousOn (uL s) (U s) ∧ (∀ z ∈ U s, SU (uL s z)) ∧
          (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
            uL s z.val = liftRead s z (value u' (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))) ∧
          TendstoUniformlyOn (rawL s) (uL s) atTop (U s)) ∧
        ∀ s n,
          ContDiffOn ℝ ∞ (rawL s n) (U s) ∧ ContDiffOn ℝ ∞ (R ∘ rawL s n) (U s) ∧
          (∀ z ∈ U s, ‖rawL s n z - uL s z‖ ≤ ε n ∧ (3/4 : ℝ) ≤ ‖P (rawL s n z)‖) ∧
          (∀ word z, z ∈ U s → Dcl word (rawL s n) z =
            ∑ᶠ j, Dcl word (fun y => η j (Φ s y) • liftSections s j (select j n) y) z) ∧
          ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
            R (rawL s n z.val) =
              liftRead s z (value (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n))
                (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))) →
    (∀ i n (q : M), η i (inc q) ≠ 0 → ‖sections i n q - value u q‖ ≤ sourceError n) →
  ∀ (output : ℕ → ℕ → ℕ → Z → X)
    (limits : ℕ → ℕ → List (Fin 4) → Z → X)
    (Cpair : ℕ → ℕ → ℝ),
    (∀ i j, 1 ≤ Cpair i j) →
    (∀ i j n, ContDiff ℝ ∞ (output i j n)) →
    (∀ i j n z, z ∈ Bsmall j → base (chartIndex j) z ∉ tsupport (η i) → output i j n z = 0) →
    (∀ i j n z, z ∈ Bsmall j → ∀ q : M, ∀ hq : q.val = base (chartIndex j) z,
      output i j n z = read (chartIndex j) z q hq (η i (inc q) • sections i n q)) →
    (∀ i j n z, z ∈ Bsmall j → ‖output i j n z‖ ≤ Cpair i j) →
    (∀ i j, TendstoUniformlyOn (output i j) (fun z => η i (base (chartIndex j) z) • srcValue j z) atTop (Bsmall j)) →
    (∀ i j w, w.length ≤ m →
      MemLp (limits i j w) (mixedExponent m w) (phys j) ∧
      (∀ n, MemLp (ordinaryDerivatives w (output i j n)) (mixedExponent m w) (phys j) ∧
        eLpNorm (ordinaryDerivatives w (output i j n)) (mixedExponent m w) (phys j) ≤ ENNReal.ofReal (Cpair i j)) ∧
      Tendsto (fun n => eLpNorm (fun z => ordinaryDerivatives w (output i j n) z - limits i j w z)
        (mixedExponent m w) (phys j)) atTop (𝓝 0)) →
  (∀ (a : Chart) (p : M × (Z ≃L[ℝ] Z)), a = .inl p →
    ∀ (z : Z) (q : M) (hq : q.val = base a z) (T : Y q) (h : q ∈ (endFrame p.1).baseSet),
      read a z q hq T = (endFrame p.1).continuousLinearEquivAt ℝ q h T) →
  (∀ (a : Chart) (s : Completion.Surface disk), a = .inr s →
    ∀ (z : Z) (hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart)
      (hq : (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨origin s + z, hz⟩).val = base a z)
      (T : Y (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨origin s + z, hz⟩)),
      read a z _ hq T = frameEnd ((S.atlas.charts s).unitaryFrame ⟨origin s + z, hz⟩) T) →
  (∀ (a : Chart) (z : Z) (q : M) (hq : q.val = base a z),
    ∃ L : Y q →ₗ[ℝ] X, ∀ x, read a z q hq x = L x) →
  (u, jets) ∈ ASDWeightedGauge.GaugeJetSet E H S.atlas g μ A DE m := by
  classical
  intro K disk ν omega S G M E H V X Y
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
  letI := Classical.propDecidable
  intro Z Tan Pbase inc m g μ A DE Chart origin regular ordCoord domain base endFrame ofOp read
    op U Φ liftRead value I adj trace skew removeTrace twoDet SU d Kball Ball oneFrame Tensor At
    weight nativeDensity nonramified localCoefficients
    hν hGeo hTan hEnd u jets T₀ hReal W η hηLoc Irec hIrec hDiagonal
    chartIndex radius hRadiusPos win hWinReg Bsmall Ksmall Qbuffer Usource phys ambientMass qp Ω
    hCoversComplement hWinPhys hSmallLeBuffer hBufferLeSource hShellSmallLarge hBufferDom
    readAt hReadAtEmpty readTensor hReadTensorOrd hReadTensorAxis
    Lphys hLphys hPhysicalCompare hChartShape srcValue hSrcValueCont hSrcSU
    Cconnection GammaChart weakSlots hConnSmooth hGammaSmooth hWeakZero hWeakTests hWeakSlotRead
    hRegularCoefficient hRegularGamma hAxisCoefficient
    sections liftSections hLiftSectionRead hNormalize hUnweightedOnGauge
    output limits Cpair hCpair hOutSmooth hOutZero hOutRead hOutBound hOutUniform hOutMixed
    hReadOrd hReadCover hLinearRead
  have hm : 4 ≤ m := hGeo.order_admissible
  let weightedSection (i n : ℕ) (q : M) : Y q := η i (inc q) • sections i n q
  have hPexp (word : List (Fin 4)) : (1 : ℝ≥0∞) ≤ mixedExponent m word := by
    unfold mixedExponent
    split_ifs <;> norm_num
  let receiverBound (j : ℕ) : ℝ := 1 + ∑ i ∈ Irec j, Cpair i j
  have hReceiverBound (j : ℕ) : 1 ≤ receiverBound j := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (hCpair i j))
  have hWindowMap (j : ℕ) :
      IsOpen (Bsmall j) ∧ ContinuousOn (base (chartIndex j)) (Bsmall j) ∧
        MapsTo (base (chartIndex j)) (Bsmall j) (W j) := by
    refine ⟨Metric.isOpen_ball, (win j).baseContinuous.mono ?_, ?_⟩
    · exact (hSmallLeBuffer j).trans (hBufferLeSource j)
    · rw [(win j).partitionImage]
      exact mapsTo_image _ _
  have hGaugeNorm (j : ℕ) (z : Z) (hz : z ∈ Bsmall j) : ‖(srcValue j) z‖ ≤ 1 := by
    have h := (actual_su2_is_fixed ((srcValue j) z) (hSrcSU j z (Metric.ball_subset_closedBall hz))).1
    exact h.le
  let testRegion (j : ℕ) := Bsmall j ∩ (win j).regular
  have hTestRegionOpen (j : ℕ) : IsOpen (testRegion j) :=
    Metric.isOpen_ball.inter (win j).regularOpen
  have hTestRegionNull (j : ℕ) : (volume : Measure Z) (Bsmall j \ testRegion j) = 0 := by
    have hSet : Bsmall j \ testRegion j = Bsmall j \ (win j).regular := by
      ext z
      simp only [testRegion, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    exact hSet ▸ (win j).nullException
  obtain ⟨projector, patchRetract, smoothRetraction, χ, lip,
      hProjector, hRetract, hSmoothFormula, hSmoothRetract, hLip, hLipBound, makePatch⟩ :=
    OriginalASDNormalizedPatchErrorsConvergeToTheActualWeakJets.the_same_normalized_patch_errors_converge_to_all_original_weak_jet_values S hm
  have hPatchSetup (j : ℕ) (hr : 0 < radius j) :=
    makePatch (Usource j) (radius j) Metric.isOpen_ball hr (hShellSmallLarge j)
      (testRegion j) (hTestRegionOpen j) Set.inter_subset_left (hTestRegionNull j)
      (win j).density (win j).densityMeasurable (win j).densitySmooth (win j).densityPositive
      (Cconnection j) (GammaChart j) (hConnSmooth j) (hGammaSmooth j)
  obtain ⟨orderedCovariant, hPatchChosen⟩ :=
    Classical.axiomOfChoice (fun j => Classical.axiomOfChoice (hPatchSetup j))
  clear hPatchSetup makePatch
  let PatchProperty (j : ℕ) (hr : 0 < radius j) (C : ℝ) (μw : Measure Z) : Prop :=
    ∀ (v : ℕ → Z → X) (u : Z → X) (ε : ℕ → ℝ)
        (J : ∀ k : ℕ, GaugeWord k → Lp X 2 μw),
      (∀ n, ContDiff ℝ ∞ (v n) ∧ (∀ z ∈ Ksmall j, ‖v n z‖ ≤ receiverBound j) ∧
        ∀ w, w.length ≤ m → MemLp (ordinaryDerivatives w (v n)) (mixedExponent m w) μw ∧
          eLpNorm (ordinaryDerivatives w (v n)) (mixedExponent m w) μw ≤
            ENNReal.ofReal (receiverBound j)) →
      (∀ z ∈ Ksmall j, SU (u z)) → TendstoUniformlyOn v u atTop (Ksmall j) →
      (∀ n z, z ∈ Ksmall j → ‖v n z - u z‖ ≤ (1/4 : ℝ)) →
      (∀ N, 0 ≤ ε N) → Tendsto ε atTop (𝓝 0) →
      (∀ N n n', N ≤ n → N ≤ n' →
        (∀ z ∈ Ksmall j, ‖v n z - v n' z‖ ≤ ε N) ∧
        ∀ w, w.length ≤ m → eLpNorm (fun z => ordinaryDerivatives w (v n) z -
          ordinaryDerivatives w (v n') z) (mixedExponent m w) μw ≤ ENNReal.ofReal (ε N)) →
      ((J 0 Fin.elim0 : Z → X) =ᵐ[μw] u) →
      (∀ k, k < m → ∀ b (w : GaugeWord k) (ψ : Z → X), ContDiff ℝ ∞ ψ →
        HasCompactSupport ψ → tsupport ψ ⊆ testRegion j →
        let δρ := fun z => fderiv ℝ ψ z (d b) +
          (fderiv ℝ (win j).density z (d b) / (win j).density z) • ψ z
        let correction := fun z => Cconnection j b z (J k w z) -
          ∑ l : Fin k, ∑ a : Fin 4, GammaChart j z b (w l) a •
            J k (@Function.update (Fin k) (fun _ => Fin 4) (instDecidableEqFin k) w l a) z
        (∫ z, inner ℝ (J (k+1) (Fin.cons b w) z) (ψ z) ∂μw) =
          -(∫ z, inner ℝ (J k w z) (δρ z) ∂μw) +
            ∫ z, inner ℝ (correction z) (ψ z) ∂μw) →
      ∃ app : ∀ k : ℕ, GaugeWord k → ℕ → Lp X 2 μw,
        (∀ n z, z ∈ Ksmall j →
          smoothRetraction (v n z) = patchRetract (v n z) ∧ SU (smoothRetraction (v n z))) ∧
        ∀ k, k ≤ m → ∀ w : GaugeWord k,
          (∀ n, (app k w n : Z → X) =ᵐ[μw] orderedCovariant j hr k (smoothRetraction ∘ v n) w) ∧
          Tendsto (app k w) atTop (𝓝 (J k w)) ∧
          ∀ N n, N ≤ n → ‖app k w n - J k w‖ ≤ C * ε N
  have hPatchBoundEx (j : ℕ) :
      ∃ C : ℝ, 0 < C ∧ ∀ (hr : 0 < radius j),
        PatchProperty j hr C
          (((volume : Measure Z).restrict (Bsmall j)).withDensity
            (fun z => ENNReal.ofReal ((win j).density z))) := by
    by_cases hr : 0 < radius j
    · obtain ⟨C, hCpos, hCspec⟩ := (hPatchChosen j hr).2.2 (receiverBound j) (hReceiverBound j)
      exact ⟨C, hCpos, fun _ => hCspec⟩
    · exact ⟨1, zero_lt_one, fun h => (hr h).elim⟩
  obtain ⟨patchBound, hPatchBoundSpec⟩ := Classical.axiomOfChoice hPatchBoundEx
  have hPatchBound (j : ℕ) : 0 < patchBound j := (hPatchBoundSpec j).1
  have hPatchApply (j : ℕ) (hr : 0 < radius j) := (hPatchBoundSpec j).2 hr
  clear hPatchBoundEx hPatchBoundSpec
  let windowCost (j : ℕ) := 2 * Lphys j * patchBound j * (4 : ℝ)^m
  have hWindowCost (j : ℕ) : 0 ≤ windowCost j := by
    dsimp [windowCost]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hLphys j).le) (hPatchBound j).le) (by positivity)
  obtain ⟨allowance, hAllowance, hAllowanceSum⟩ := summable_window_allowances windowCost hWindowCost
  have hPhysicalSmall (j : ℕ) : (ambientMass j).restrict (Bsmall j) = phys j := rfl
  obtain ⟨select, rawRecipient, limitingOrdinary, B,
      hSelect, hSelectGe, hB, hRawSum, hLimSum, hRawSmooth, hRawApprox,
      hRawUniform, hZeroLimit, hRawWords, hRawProfile, hRawPair⟩ :=
    hDiagonal Bsmall (fun j => base (chartIndex j)) ambientMass hWindowMap m hm
      (fun j => (srcValue j)) hGaugeNorm output limits hOutSmooth hOutZero hOutUniform
      (fun i j w hw =>
        ⟨(hOutMixed i j w hw).1, fun n => ((hOutMixed i j w hw).2.1 n).1,
          (hOutMixed i j w hw).2.2⟩)
      sourceError allowance sourceError_pos sourceError_decreases sourceError_tendsto
      (fun j => (hAllowance j).1) hAllowanceSum
  have hNewError (i n : ℕ) (q : M) (hq : η i q.val ≠ 0) :
      ‖sections i (select i n) q - value u q‖ ≤ sourceError n :=
    (hUnweightedOnGauge i (select i n) q hq).trans (sourceError_decreases (hSelectGe i n))
  obtain ⟨globalP, globalR, smooth, normalizedLift, hGlobalP, hGlobalR,
      hSmooth, hSmoothError, hSmoothRead, hUniformLifts, hLiftedNormalization⟩ :=
    hNormalize u select sourceError
      (fun n => ⟨(sourceError_pos n).le, sourceError_small n⟩)
      sourceError_tendsto hNewError
  clear hDiagonal hNormalize hOutSmooth hOutZero hOutUniform hNewError hUnweightedOnGauge
  have hSameProjector : globalP = projector := by
    ext x
    rw [hGlobalP, hProjector]
  have hSameRetraction : globalR = patchRetract := by
    funext x
    rw [hGlobalR, hRetract, hSameProjector]
  let rawNative (n : ℕ) (q : M) : Y q := ∑ᶠ i, η i q.val • sections i (select i n) q
  let rawLifted (s : Completion.Surface disk) (n : ℕ) (z : Z) : X :=
    ∑ᶠ i, η i (Φ s z) • liftSections s i (select i n) z
  have hUniformB (j n : ℕ) (z : Z) (hz : z ∈ Bsmall j) :
      ‖rawRecipient j n z‖ ≤ receiverBound j := by
    rw [hRawSum]
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hOutBound i j _ z hz)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hUniformWord (j n : ℕ) (w : List (Fin 4)) (hw : w.length ≤ m) :
      eLpNorm (ordinaryDerivatives w (rawRecipient j n)) (mixedExponent m w) (phys j) ≤
        ENNReal.ofReal (receiverBound j) := by
    have hWords : ordinaryDerivatives w (rawRecipient j n) =
        ∑ i ∈ Irec j, ordinaryDerivatives w (output i j (select i n)) := by
      funext z
      rw [Finset.sum_apply]
      exact hRawWords j n w z
    rw [hWords]
    have hSumNonnegative (i : ℕ) : 0 ≤ Cpair i j := zero_le_one.trans (hCpair i j)
    calc
      _ ≤ ∑ i ∈ Irec j, eLpNorm (ordinaryDerivatives w (output i j (select i n)))
          (mixedExponent m w) (phys j) := eLpNorm_sum_le (hPexp w)
      _ ≤ ∑ i ∈ Irec j, ENNReal.ofReal (Cpair i j) :=
        Finset.sum_le_sum fun i _ => ((hOutMixed i j w hw).2.1 _).2
      _ = ENNReal.ofReal (∑ i ∈ Irec j, Cpair i j) :=
        (ENNReal.ofReal_sum_of_nonneg (fun i _ => hSumNonnegative i)).symm
      _ ≤ ENNReal.ofReal (receiverBound j) :=
        ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)

  have hRawGaugeRead (j n : ℕ) (z : Z) (hz : z ∈ Bsmall j)
      (q : M) (hq : q.val = base (chartIndex j) z) :
      rawRecipient j n z = read (chartIndex j) z q hq (rawNative n q) := by
    have hWq : q.val ∈ W j := hq.symm ▸ (hWindowMap j).2.2 hz
    have hFinite : support (fun i => η i q.val • sections i (select i n) q) ⊆ (Irec j : Set ℕ) := by
      intro i hi
      have hη0 : η i q.val ≠ 0 := fun hz => hi (by simp [hz])
      exact (hIrec i j).2 ⟨q.val, subset_tsupport _ hη0, subset_closure hWq⟩
    obtain ⟨L, hL⟩ := hLinearRead (chartIndex j) z q hq
    change rawRecipient j n z =
      read (chartIndex j) z q hq (∑ᶠ i, η i q.val • sections i (select i n) q)
    rw [hRawSum, hL, finsum_eq_sum_of_support_subset _ hFinite, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hOutRead i j (select i n) z hz q hq, hL]
  have hOnShellError (j n : ℕ) (hr : 0 < radius j) :
      ∀ z ∈ Ksmall j, ‖rawRecipient j n z - (srcValue j) z‖ ≤ sourceError n * allowance j :=
    continuous_norm_bound_closed_ball hr (hRawSmooth j n).continuous.continuousOn
      ((hSrcValueCont j).mono (hShellSmallLarge j)) (fun z hz => (hRawApprox j n z hz).1)
  have hOnShellBound (j n : ℕ) (hr : 0 < radius j) :
      ∀ z ∈ Ksmall j, ‖rawRecipient j n z‖ ≤ receiverBound j := by
    simpa only [Pi.zero_apply, sub_zero] using
      continuous_norm_bound_closed_ball (f := rawRecipient j n) (g := fun _ => 0) hr
        (hRawSmooth j n).continuous.continuousOn continuousOn_const (by
          simpa only [sub_zero] using hUniformB j n)
  have hOnShellUniform (j : ℕ) (hr : 0 < radius j) :
      TendstoUniformlyOn (rawRecipient j) (srcValue j) atTop (Ksmall j) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hT : Tendsto (fun n => sourceError n * allowance j) atTop (𝓝 0) := by
      simpa only [zero_mul] using sourceError_tendsto.mul_const (allowance j)
    filter_upwards [hT.eventually_lt_const hε] with n hn z hz
    rw [dist_comm, dist_eq_norm]
    exact (hOnShellError j n hr z hz).trans_lt hn
  let errorAllowance (j N : ℕ) := 2 * sourceError N * allowance j
  have hErrorNonnegative (j N : ℕ) : 0 ≤ errorAllowance j N :=
    mul_nonneg (mul_nonneg (by norm_num) (sourceError_pos N).le) (hAllowance j).1.le
  have hErrorLimit (j : ℕ) : Tendsto (errorAllowance j) atTop (𝓝 0) := by
    simpa only [errorAllowance, mul_zero, zero_mul] using
      (sourceError_tendsto.const_mul (2 : ℝ)).mul_const (allowance j)
  have hUniformPairs (j : ℕ) (hr : 0 < radius j) (N n n' : ℕ)
      (hn : N ≤ n) (hn' : N ≤ n') :
      (∀ z ∈ Ksmall j, ‖rawRecipient j n z - rawRecipient j n' z‖ ≤ errorAllowance j N) ∧
      (∀ w, w.length ≤ m → eLpNorm
        (fun z => ordinaryDerivatives w (rawRecipient j n) z -
          ordinaryDerivatives w (rawRecipient j n') z) (mixedExponent m w) (phys j) ≤
            ENNReal.ofReal (errorAllowance j N)) := by
    refine ⟨continuous_norm_bound_closed_ball hr (hRawSmooth j n).continuous.continuousOn
      (hRawSmooth j n').continuous.continuousOn (hRawPair j N n n' hn hn').1, ?_⟩
    exact (hRawPair j N n n' hn hn').2
  have hLocalPatch (j : ℕ) (hr : 0 < radius j) := by
    have hMass : phys j = ((volume : Measure Z).restrict (Bsmall j)).withDensity
        (fun z => ENNReal.ofReal ((win j).density z)) := windowMeasure_weighted _ _
    have hInstance : PatchProperty j hr (patchBound j) (phys j) :=
      hMass.symm ▸ hPatchApply j hr
    exact hInstance (rawRecipient j) (srcValue j) (errorAllowance j) (weakSlots j)
      (fun n => ⟨hRawSmooth j n, hOnShellBound j n hr, fun w hw =>
        ⟨(hRawProfile j n w hw).2.1, hUniformWord j n w hw⟩⟩)
      (hSrcSU j) (hOnShellUniform j hr)
      (fun n z hz => (hOnShellError j n hr z hz).trans
        ((mul_le_of_le_one_right (sourceError_pos n).le (hAllowance j).2.1).trans
          (sourceError_small n)))
      (hErrorNonnegative j) (hErrorLimit j) (hUniformPairs j hr)
      (hWeakZero j) (hWeakTests j)
  clear hOutMixed hPexp hPatchApply hOnShellBound hOnShellUniform hOnShellError hUniformPairs
    hUniformWord hRawProfile hRawPair hRawApprox hRawUniform hZeroLimit hRawWords hRawSmooth
    hErrorLimit hWeakZero hWeakTests hSrcSU

  have hCanonicalP : globalP = project := by
    ext x
    rw [hGlobalP x, project_formula x]
    rfl
  have hCanonicalR : globalR = retract := by
    funext x
    rw [hGlobalR, hCanonicalP]
    rfl
  let gaugeSection (n : ℕ) : ASDWeightedGauge.EndSection E :=
    value (ASDWeightedGauge.ContinuousGauge.ofSmooth E (smooth n))
  have hFrameRead (a q : M) (hq : q ∈ (endFrame a).baseSet) (b : Y q) :
      (endFrame a ⟨q,b⟩).2 = (endFrame a).continuousLinearEquivAt ℝ q hq b := by
    exact (((endFrame a).continuousLinearMapAt_apply_of_mem ℝ hq b).symm).trans
      (congrFun ((endFrame a).coe_continuousLinearEquivAt_eq (R := ℝ) hq) b).symm
  have hUnitaryRead (a q : M) (hq : q ∈ (endFrame a).baseSet) (b : Y q) :
      (endFrame a).continuousLinearEquivAt ℝ q hq b = frameEnd (H.unitaryFrame a q hq) b := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv V).injective
    change op ((endFrame a).continuousLinearEquivAt ℝ q hq b) =
      (H.unitaryFrame a q hq).conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) b)
    exact H.frame_conjugation a q hq b
  have hTrueSU (a q : M) (hq : q ∈ (endFrame a).baseSet) :
      OriginalSU2 ((endFrame a).continuousLinearEquivAt ℝ q hq (value u q)) := by
    let e := H.unitaryFrame a q hq
    have hu := actual_su_in_unitary_frame e (E.bundle.determinant q.val)
      (E.bundle.determinant_nonzero q.val) (u.map q) (u.hermitian q) (u.determinant q)
    have hEval (v : V) : op ((endFrame a).continuousLinearEquivAt ℝ q hq (value u q)) v =
        e (u.map q (e.symm v)) := by
      rw [hUnitaryRead, frameEnd_value]
      rfl
    refine ⟨?_, ?_⟩
    · intro v w
      rw [hEval v, hEval w]
      exact hu.1 v w
    · intro v w
      change twoDet (op ((endFrame a).continuousLinearEquivAt ℝ q hq (value u q)) v)
        (op ((endFrame a).continuousLinearEquivAt ℝ q hq (value u q)) w) = twoDet v w
      rw [hEval v, hEval w]
      exact hu.2 v w
  have hRealNonzero (n : ℕ) (a q : M) (hq : q ∈ (endFrame a).baseSet) :
      project ((endFrame a).continuousLinearEquivAt ℝ q hq (rawNative n q)) ≠ 0 := by
    have he :
        ‖(endFrame a).continuousLinearEquivAt ℝ q hq (rawNative n q) -
          (endFrame a).continuousLinearEquivAt ℝ q hq (value u q)‖ ≤ (1/4 : ℝ) := by
      rw [hUnitaryRead, hUnitaryRead, ← map_sub, frameEnd_norm]
      exact (hSmoothError n q).trans (sourceError_small n)
    have hl := projected_norm_lower (hTrueSU a q hq) he
    intro h
    rw [h, norm_zero] at hl
    norm_num at hl
  have hGaugeSection (n : ℕ) : ASDWeightedGauge.SmoothEndSection E H (gaugeSection n) := by
    intro q
    let e := endFrame q
    have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt X Y q
    let f (x : M) : X := (e ⟨x, rawNative n x⟩).2
    have hf : ContMDiffAt (𝓡 4) 𝓘(ℝ,X) ∞ f q :=
      (e.contMDiffAt_section_iff hq).mp ((hSmooth n).1 q)
    have hOpen : IsOpen {a : X | project a ≠ 0} :=
      isClosed_singleton.isOpen_compl.preimage project.continuous
    have hn : f q ∈ {a : X | project a ≠ 0} := by
      change project ((e ⟨q,rawNative n q⟩).2) ≠ 0
      rw [hFrameRead q q hq]
      exact hRealNonzero n q q hq
    have hAt := (retract_smooth.contDiffAt (hOpen.mem_nhds hn)).comp_contMDiffAt hf
    apply (e.contMDiffAt_section_iff hq).mpr
    apply hAt.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
    change (e ⟨x,gaugeSection n x⟩).2 = retract ((e ⟨x,rawNative n x⟩).2)
    rw [hFrameRead q x hx, hFrameRead q x hx, ← hCanonicalR]
    exact (hSmoothRead n q x hx).1
  have hGaugeSmooth (n : ℕ) : CovariantSobolev.SmoothTensor X
      (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (smooth n))) := by
    apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H _).mpr
    intro O hO fields hFields
    change ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,X)) ∞
      (fun q => (⟨q,gaugeSection n q⟩ : TotalSpace X Y)) O
    exact (hGaugeSection n).contMDiffOn

  have hRegularGaugeFunctionSmooth (a : M) (n : ℕ) :
      ContDiffOn ℝ ∞ (fun z : Z =>
        let y := extChartAt (𝓡 4) a a + z
        let q := (extChartAt (𝓡 4) a).symm y
        (endFrame a).continuousLinearMapAt ℝ q (gaugeSection n q))
        (domain (.inl (a, oneFrame))) := by
    let e := endFrame a
    let coord : Z → Z := fun z => extChartAt (𝓡 4) a a + z
    let q := fun z : Z => (extChartAt (𝓡 4) a).symm (coord z)
    let Dchart := domain (.inl (a, oneFrame))
    have hQ (z : Z) (hz : z ∈ Dchart) : q z ∈ e.baseSet := by
      change (extChartAt (𝓡 4) a).symm (extChartAt (𝓡 4) a a + z) ∈ e.baseSet
      simpa only [Dchart, domain, regular, ordCoord, oneFrame, ContinuousLinearEquiv.refl_apply,
        Set.mem_preimage] using hz.2
    have hSm : ContMDiffOn (𝓡 4) 𝓘(ℝ,X) ∞ (fun x : M => (e ⟨x, gaugeSection n x⟩).2) e.baseSet := by
      intro x hx
      exact ((e.contMDiffAt_section_iff hx).mp (hGaugeSection n x)).contMDiffWithinAt
    have hU : ContMDiffOn 𝓘(ℝ,Z) (𝓡 4) ∞ q Dchart := by
      apply (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a).comp
        (contDiff_const.add contDiff_id : ContDiff ℝ ∞ coord).contDiffOn.contMDiffOn
      intro z hz
      change extChartAt (𝓡 4) a a + z ∈ (extChartAt (𝓡 4) a).target
      simpa only [Dchart, domain, regular, ordCoord, oneFrame, ContinuousLinearEquiv.refl_apply,
        Set.mem_preimage] using hz.1
    refine (hSm.comp hU hQ).contDiffOn.congr ?_
    intro z hz
    exact e.continuousLinearMapAt_apply_of_mem ℝ (hQ z hz) (gaugeSection n (q z))
  have hLiftRawSection (s : Completion.Surface disk) (n : ℕ)
      (z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart) :
      rawLifted s n z.val = liftRead s z (rawNative n (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) := by
    let q := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z
    let L := frameEnd ((S.atlas.charts s).unitaryFrame z)
    let v (i : ℕ) := η i q.val • sections i (select i n) q
    have hFinite : (support v).Finite := by
      refine (hηLoc.point_finite q.val).subset ?_
      intro i hi
      exact subset_tsupport _ (fun hzero => hi (by simp [v,hzero]))
    calc
      rawLifted s n z.val = ∑ᶠ i, L (v i) := by
        apply finsum_congr
        intro i
        change η i q.val • liftSections s i (select i n) z.val = L (v i)
        have hSection := hLiftSectionRead s i (select i n) z
        change liftSections s i (select i n) z.val = liftRead s z (sections i (select i n) q) at hSection
        have hFrame : L (sections i (select i n) q) = liftRead s z (sections i (select i n) q) :=
          frameEnd_value _ _
        rw [hSection, ← hFrame]
        exact (map_smul L _ _).symm
      _ = L (rawNative n q) := (L.toAddMonoidHom.map_finsum hFinite).symm
      _ = liftRead s z (rawNative n q) := frameEnd_value _ _
  have hActualPatchRead :=
    OriginalASDActualNormalizedPatchHasItsLocalSmoothEndJetRead.the_same_normalized_patch_reads_the_actual_smooth_end_jets_on_its_test_region
      S hν
  have hDerivativeRead (i : ℕ) (hi : W i ≠ ∅) (hr : 0 < radius i) (n : ℕ)
      (k : ℕ) (w : GaugeWord k) (z : Z) (hz : z ∈ testRegion i)
      (hRet : ∀ x ∈ Ksmall i, smoothRetraction (rawRecipient i n x) =
        patchRetract (rawRecipient i n x) ∧ SU (smoothRetraction (rawRecipient i n x))) :
      let a := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (smooth n))
      let B := EndHigherCovariantJets.smoothEndJetTensor E H g A DE a (hGaugeSmooth n) k
      orderedCovariant i hr k (smoothRetraction ∘ rawRecipient i n) w z =
        readTensor i (CovariantSobolev.tensorRank 0 k) B
          (fun j => w (Fin.cast (tensorRank_zero k) j)) z := by
    let a := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (smooth n))
    let B := EndHigherCovariantJets.smoothEndJetTensor E H g A DE a (hGaugeSmooth n) k
    change orderedCovariant i hr k (smoothRetraction ∘ rawRecipient i n) w z =
      readTensor i (CovariantSobolev.tensorRank 0 k) B
        (fun j => w (Fin.cast (tensorRank_zero k) j)) z
    have hD0 := (hPatchChosen i hr).1
    have hDS (k : ℕ) (f : Z → X) (b : Fin 4) (u : GaugeWord k) (x : Z) :
        letI : DecidableEq (Fin k) := instDecidableEqFin k
        orderedCovariant i hr (k+1) f (Fin.cons b u) x =
          fderiv ℝ (orderedCovariant i hr k f u) x (d b) +
            Cconnection i b x (orderedCovariant i hr k f u x) -
            ∑ l : Fin k, ∑ j : Fin 4,
              GammaChart i x b (u l) j • orderedCovariant i hr k f (Function.update u l j) x := by
      rw [add_sub_assoc]
      exact (hPatchChosen i hr).2.1 k f b u x
    have hSmallDom : Bsmall i ⊆ domain (chartIndex i) :=
      (hSmallLeBuffer i).trans (hBufferDom i)
    rcases hChartShape i hi with ⟨p, hc⟩ | ⟨s, hc⟩
    · let coord : Z → Z := fun x => extChartAt (𝓡 4) p p + x
      let q := fun x => (extChartAt (𝓡 4) p).symm (coord x)
      let f := fun x => (endFrame p).continuousLinearMapAt ℝ (q x) (gaugeSection n (q x))
      have hClose (x : Z) (hx : x ∈ testRegion i) :
          (smoothRetraction ∘ rawRecipient i n) x = f x := by
        have hxD : x ∈ domain (.inl (p, oneFrame)) := hc ▸ hSmallDom hx.1
        have hq : q x ∈ (endFrame p).baseSet := by
          change (extChartAt (𝓡 4) p).symm (extChartAt (𝓡 4) p p + x) ∈ (endFrame p).baseSet
          simpa only [domain, ordCoord, regular, oneFrame, ContinuousLinearEquiv.refl_apply,
            Set.mem_preimage] using hxD.2
        have hqBase : (q x).val = base (chartIndex i) x := by
          simp only [hc, base, ordCoord, regular, oneFrame, ContinuousLinearEquiv.refl_apply, q, coord]
        have hRawRead := (hRawGaugeRead i n x hx.1 (q x) hqBase).trans
          (hReadOrd _ (p,oneFrame) hc _ _ hqBase _ hq)
        have hNormRead := (hSmoothRead n p (q x) hq).1
        rw [hSameRetraction] at hNormRead
        let e := (endFrame p).continuousLinearEquivAt ℝ (q x) hq
        calc
          (smoothRetraction ∘ rawRecipient i n) x = patchRetract (rawRecipient i n x) :=
            (hRet x (Metric.ball_subset_closedBall hx.1)).1
          _ = patchRetract (e (rawNative n (q x))) := congrArg patchRetract hRawRead
          _ = e (gaugeSection n (q x)) := hNormRead.symm
          _ = f x := congrFun ((endFrame p).coe_continuousLinearEquivAt_eq (R := ℝ) hq) _
      have hAgree := hActualPatchRead.1 p (Cconnection i) (hRegularCoefficient i p hi hc)
        a (hGaugeSmooth n) f (hRegularGaugeFunctionSmooth p n) (fun _ _ => rfl)
        (smoothRetraction ∘ rawRecipient i n) (testRegion i) (hTestRegionOpen i)
        (fun x hx => by
          have hd := hSmallDom hx.1
          simpa only [hc, domain, ordCoord, regular, oneFrame, ContinuousLinearEquiv.refl_apply] using hd)
        hClose
        (orderedCovariant i hr) hD0 (fun k u b word x => by
          simpa only [hRegularGamma i p hi hc] using hDS k u b word x)
        k w z hz
      rw [hReadTensorOrd i hi p hc]
      exact hAgree
    · obtain ⟨gc, C, hMetric, hC, hCRead, hCeq, hΓeq⟩ := hAxisCoefficient i s hc hi
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart
      let f := fun x : Z => globalR (rawLifted s n (origin s + x))
      have hTest (x : Z) (hx : x ∈ testRegion i) : origin s + x ∈ U₀ := by
        have h := hWinReg i hi
        have ho : x ∈ (win i).regular := hx.2
        rw [h, hc] at ho
        exact ho
      have hClose (x : Z) (hx : x ∈ testRegion i) :
          (smoothRetraction ∘ rawRecipient i n) x = f x := by
        let off : U₀ := ⟨origin s + x, hTest x hx⟩
        let q := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart off
        have hq : q.val = base (chartIndex i) x := by rw [hc]; rfl
        have hRaw := (hRawGaugeRead i n x hx.1 q hq).trans
          (hReadCover _ s hc x (hTest x hx) hq _)
        rw [frameEnd_value] at hRaw
        have hLift := hLiftRawSection s n off
        change rawRecipient i n x = liftRead s off (rawNative n q) at hRaw
        change smoothRetraction (rawRecipient i n x) = globalR (rawLifted s n off.val)
        rw [(hRet x (Metric.ball_subset_closedBall hx.1)).1, hSameRetraction, hRaw, hLift]
      have hAffine : ContDiff ℝ ∞ (fun z : Z => origin s + z) := contDiff_const.add contDiff_id
      have hF : ContDiffOn ℝ ∞ f ((fun z : Z => origin s + z) ⁻¹' U₀) :=
        ((hLiftedNormalization s n).2.1.comp hAffine.contDiffOn (fun x hx => (show _ ∈ U₀ from hx).1))
      have hZero (x : Z) (hx : origin s + x ∈ U₀) :
          f x = liftRead s ⟨origin s + x,hx⟩
            (gaugeSection n (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨origin s + x,hx⟩)) :=
        (hLiftedNormalization s n).2.2.2.2 ⟨origin s + x,hx⟩
      have hAgree := hActualPatchRead.2 s gc hMetric C hC hCRead
        a (hGaugeSmooth n) f hF (fun x hx => by
          have hx' : (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s) + x ∈ U₀ := hx
          dsimp only
          rw [dite_eq_left hx']
          exact hZero x hx')
        (smoothRetraction ∘ rawRecipient i n) (testRegion i) (hTestRegionOpen i)
        (fun x hx => hTest x hx)
        hClose
        (orderedCovariant i hr) hD0 (fun k u b word x => by
          simpa only [hCeq, hΓeq] using hDS k u b word x)
        k w z hz
      rw [hReadTensorAxis i hi s hc]
      simpa only [liftRead, ofOp] using hAgree
  have hSmoothAlignment (i : ℕ) (hr : 0 < radius i) (n : ℕ) (j : Fin m)
      (w : GaugeWord (CovariantSobolev.tensorRank 0 j.succ.val)) (z : Z) (hz : z ∈ testRegion i)
      (hRet : ∀ x ∈ Ksmall i, smoothRetraction (rawRecipient i n x) =
        patchRetract (rawRecipient i n x) ∧ SU (smoothRetraction (rawRecipient i n x))) :
      let k := j.succ.val
      let word : GaugeWord k := fun l => w (Fin.cast (tensorRank_zero k).symm l)
      let a := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (smooth n))
      let B := EndHigherCovariantJets.smoothEndJetTensor E H g A DE a (hGaugeSmooth n) k
      orderedCovariant i hr k (smoothRetraction ∘ rawRecipient i n) word z =
        readTensor i (CovariantSobolev.tensorRank 0 k) B w z := by
    have hNonempty : W i ≠ ∅ := by
      intro hEmpty
      exact (show base (chartIndex i) z ∈ W i from (hWindowMap i).2.2 hz.1)
        |> (fun h => Set.notMem_empty _ (hEmpty ▸ h))
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using
      hDerivativeRead i hNonempty hr n j.succ.val (fun l => w (Fin.cast (tensorRank_zero _).symm l))
        z hz hRet

  let gaugeZero (n : ℕ) := ASDWeightedGauge.gaugeTensor E
    (ASDWeightedGauge.ContinuousGauge.ofSmooth E (smooth n))
  let rank := fun (j : Fin m) => CovariantSobolev.tensorRank 0 j.succ.val
  let smoothTensor (n : ℕ) (j : Fin m) : Tensor (rank j) :=
    EndHigherCovariantJets.smoothEndJetTensor E H g A DE (gaugeZero n) (hGaugeSmooth n) j.succ.val
  let err (n : ℕ) (j : Fin m) : Tensor (rank j) :=
    fun q => smoothTensor n j q - T₀ j.succ q
  let recodeWord (j : Fin m) (w : GaugeWord (rank j)) : GaugeWord j.succ.val :=
    fun t => w (Fin.cast (tensorRank_zero j.succ.val).symm t)
  have hLocalEnergy (n i : ℕ) (j : Fin m) (w : GaugeWord (rank j)) :
      MemLp (readTensor i (rank j) (err n j) w) 2 (phys i) ∧
      eLpNorm (readTensor i (rank j) (err n j) w) 2 (phys i) ≤
        ENNReal.ofReal (patchBound i * errorAllowance i n) := by
    by_cases hi : W i = ∅
    · have hZero : readTensor i (rank j) (err n j) w = fun _ => 0 := by
        funext z
        simp [readTensor, hReadAtEmpty i hi]
      rw [hZero, eLpNorm_fun_zero]
      exact ⟨MemLp.zero, bot_le⟩
    · have hr := hRadiusPos i hi
      obtain ⟨app, hRetractLocal, hApp⟩ := hLocalPatch i hr
      let word := recodeWord j w
      have hk : j.succ.val ≤ m := j.isLt
      obtain ⟨hAppRead, hAppConverges, hAppEstimate⟩ := hApp j.succ.val hk word
      have hSmoothRep : (app j.succ.val word n : Z → X) =ᵐ[phys i]
          readTensor i (rank j) (smoothTensor n j) w := by
        filter_upwards [hAppRead n, (win i).aePoint] with z hz hzin
        rw [hz]
        exact hSmoothAlignment i hr n j w z ⟨hzin.2, hzin.1⟩ (hRetractLocal n)
      have hWeakRep :
          (weakSlots i j.succ.val word : Z → X) =ᵐ[phys i] readTensor i (rank j) (T₀ j.succ) w :=
        hWeakSlotRead i hi j w
      have hCost : ‖app j.succ.val word n - weakSlots i j.succ.val word‖ ≤
          patchBound i * errorAllowance i n :=
        hAppEstimate n n le_rfl
      have hErrEq :
          readTensor i (rank j) (err n j) w = fun z =>
            readTensor i (rank j) (smoothTensor n j) w z -
              readTensor i (rank j) (T₀ j.succ) w z := by
        funext z
        exact map_sub (readAt i (rank j) w z) _ _
      rw [hErrEq]
      exact physical_slot_error (app j.succ.val word n) (weakSlots i j.succ.val word)
        _ _ hSmoothRep hWeakRep (mul_nonneg (hPatchBound i).le (hErrorNonnegative i n)) hCost
  have hAllLocalBudget (n i : ℕ) (j : Fin m) :
      ENNReal.ofReal (Lphys i) *
        (∑ w : GaugeWord (rank j), eLpNorm (readTensor i (rank j) (err n j) w) 2 (phys i)) ≤
          ENNReal.ofReal (sourceError n * windowBudget i) := by
    have hk : rank j ≤ m := by
      change CovariantSobolev.tensorRank 0 j.succ.val ≤ m
      rw [tensorRank_zero]
      exact j.isLt
    let term (w : GaugeWord (rank j)) :=
      eLpNorm (readTensor i (rank j) (err n j) w) 2 (phys i)
    have hBudget (enumeration : Fintype (GaugeWord (rank j))) :
        letI := enumeration
        ENNReal.ofReal (Lphys i) * (∑ w, term w) ≤
          ENNReal.ofReal (sourceError n * windowBudget i) := by
      let standard : Fintype (GaugeWord (rank j)) :=
        @Pi.instFintype (Fin (rank j)) (fun _ => Fin 4) (instDecidableEqFin (rank j))
          (Fin.fintype (rank j)) (fun _ => Fin.fintype 4)
      have he : enumeration = standard := Subsingleton.elim _ _
      subst enumeration
      exact sum_original_word_budgets hk (Lphys i) (patchBound i) (sourceError n)
        (allowance i) (windowBudget i) (hLphys i).le (hPatchBound i).le
        (sourceError_pos n).le (hAllowance i).1.le (hAllowance i).2.2 term
        (fun w => (hLocalEnergy n i j w).2)
    exact hBudget inferInstance
  obtain ⟨core, hCoreValues, hRegional, hStoredTensor⟩ :=
    OriginalASDLocalJetErrorsAdmitTheSameGlobalSmoothGauges.the_same_original_smooth_gauges_enter_the_core_with_their_actual_positive_jet_errors
        S hTan hEnd Ω phys qp hCoversComplement hWinPhys
        readAt Lphys (fun i => hLphys i) hPhysicalCompare u jets T₀ hReal
        smooth (fun n => (hSmooth n).2) hGaugeSmooth
        sourceError windowBudget (fun n => (sourceError_pos n).le)
        (fun i => (windowBudget_pos i).le) windowBudget_summable
        (fun n i j w => (hLocalEnergy n i j w).1) hAllLocalBudget
  let Dtotal : ℝ := ∑' i, windowBudget i
  have hDtotal : 0 ≤ Dtotal := tsum_nonneg (fun i => (windowBudget_pos i).le)
  have hSlotErrors (n : ℕ) (j : Fin m) :=
    (eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) (core_error_has_its_original_tensor_representative
      S u jets T₀ hReal (smooth n) (core n) (hCoreValues n) (hGaugeSmooth n) j)).le.trans
      (hStoredTensor n j).2
  have hCoreRetraction (n : ℕ) (a q : M) (hq : q ∈ (endFrame a).baseSet) :
      let e := (endFrame a).continuousLinearEquivAt ℝ q hq
      let p := globalP (e (rawNative n q))
      e (value (ASDWeightedGauge.ContinuousGauge.ofSmooth E (core n).val) q) = (‖p‖)⁻¹ • p := by
    dsimp only
    rw [hCoreValues n]
    exact (hSmoothRead n a q hq).1.trans (hGlobalR _)
  exact same_core_enters_closed_graph S u jets core rawNative globalP hGlobalP hCoreRetraction
    sourceError Dtotal (fun n => ⟨(sourceError_pos n).le, sourceError_small n⟩)
    sourceError_tendsto hDtotal hSmoothError hSlotErrors

theorem the_original_maximal_weak_gauge_domain_is_exactly_the_closed_native_positive_jet_graph :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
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
  intro Z Tan hν hGeo hTan hEnd
  obtain ⟨one, invert, compose, weak, hWeak, hOperations⟩ :=
    OriginalASDNativeGaugeFirstJetAndOrbit.the_same_original_gauge_has_its_weak_first_leibniz_and_orbit_equivalence
      S hGeo hTan hEnd
  intro u jets
  constructor
  · intro h
    exact ⟨weak ⟨(u, jets), h⟩, hWeak ⟨(u, jets), h⟩⟩
  rintro ⟨T₀, hReal⟩
  clear hOperations hWeak weak invert compose
  by_cases hM : Nonempty M
  · letI : Nonempty M := hM
    let q₀ : M := Classical.choice hM
    letI := Classical.propDecidable
    let Pbase := Completion.Ambient disk
    let inc : M → Pbase := Subtype.val
    let m := S.order
    have hm : 4 ≤ m := hGeo.order_admissible
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference.val.val
    let DE := S.nativeEnd
    let Chart := (M × (Z ≃L[ℝ] Z)) ⊕ Completion.Surface disk
    let origin := fun s : Completion.Surface disk =>
      (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s)
    let regular := fun a : M × (Z ≃L[ℝ] Z) => extChartAt (𝓡 4) a.1
    let ordCoord := fun (a : M × (Z ≃L[ℝ] Z)) (z : Z) => regular a a.1 + a.2 z
    let domain : Chart → Set Z := fun w =>
      match w with
      | Sum.inl a => ordCoord a ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a.1
      | Sum.inr s => (fun z : Z => origin s + z) ⁻¹'
          ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart
    let base : Chart → Z → Completion.Ambient disk := fun w =>
      match w with
      | Sum.inl a => fun z => ((regular a).symm (ordCoord a z)).val
      | Sum.inr s => fun z => ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart (origin s + z)
    let endFrame := fun a : M => trivializationAt X Y a
    let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm
    let read : ∀ (w : Chart) (z : Z) (q : M), q.val = base w z → Y q → X :=
      fun w => match w with
      | Sum.inl a => fun _ q _ T =>
          if hq : q ∈ (endFrame a.1).baseSet then
            (endFrame a.1).continuousLinearEquivAt ℝ q hq T
          else 0
      | Sum.inr s => fun z q hq T =>
          let C := S.atlas.charts s
          if hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart then
            let off : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨origin s + z, hz⟩
            let q' := ASDAdjoint.coverPoint ν C.chart off
            let h : q = q' := Subtype.ext hq
            let T' : Y q' := Eq.mp (congrArg (fun p : M => Y p) h) T
            let F := C.unitaryFrame off
            ofOp (F.toContinuousLinearEquiv.toContinuousLinearMap.comp
              ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q') T').comp
                F.symm.toContinuousLinearEquiv.toContinuousLinearMap))
          else 0
    have hReadOrd (a : Chart) (p : M × (Z ≃L[ℝ] Z)) (ha : a = .inl p)
        (z : Z) (q : M) (hq : q.val = base a z) (T : Y q)
        (h : q ∈ (endFrame p.1).baseSet) :
        read a z q hq T = (endFrame p.1).continuousLinearEquivAt ℝ q h T := by
      subst a
      simp only [read, dite_eq_left h]
    have hReadCover (a : Chart) (s : Completion.Surface disk) (ha : a = .inr s) (z : Z)
        (hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart)
        (hq : (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨origin s + z,hz⟩).val = base a z)
        (T : Y (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨origin s + z,hz⟩)) :
        let off : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart :=
          ⟨origin s + z, hz⟩
        read a z _ hq T = frameEnd ((S.atlas.charts s).unitaryFrame off) T := by
      subst a
      simp only [read, dite_eq_left hz, frameEnd_value]
      rfl
    let op := ASDAdjoint.FrobeniusEnd.toEnd V
    let deck := fun (w : Chart) (f : Z → X) =>
      match w with
      | Sum.inl _ => True
      | Sum.inr s =>
        ∀ (k : ℤ) (z : Z) (v : V),
          let C := S.atlas.charts s
          op (f (ASDAdjoint.deckCoordinates ν k (origin s + z) - origin s)) v =
            ASDAdjoint.deckUnitaryAction ν C.ell k
              (op (f z) (ASDAdjoint.deckUnitaryAction ν C.ell (-k) v))
    let U := fun s => ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart
    let Φ := fun s => ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart
    let liftRead := fun (s : Completion.Surface disk)
        (z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart)
        (P : Y (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) =>
      let C := (S.atlas.charts s).unitaryFrame z
      ofOp (C.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ASDAdjoint.FrobeniusEnd.toEnd _ P).comp C.symm.toContinuousLinearEquiv.toContinuousLinearMap))
    let value := fun (u : ASDWeightedGauge.ContinuousGauge E) (q : M) =>
      (show Y q from (u.map q).toContinuousLinearMap)
    let I : X := ofOp (ContinuousLinearMap.id ℂ V)
    let adj := fun a : X => ofOp (op a).adjoint
    let trace := ASDAdjoint.FrobeniusEnd.trace V
    let skew := fun a : X => (1/2 : ℝ) • (a - adj a)
    let removeTrace := fun a : X => a - (((trace a) / 2 : ℂ) • I)
    let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0
    let SU := fun a : X =>
      (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
      ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w
    let d := ordinaryDirection
    let δ := fun (i : Fin 4) (f : Z → X) (z : Z) => fderiv ℝ f z (d i)
    let D := fun (word : List (Fin 4)) (f : Z → X) => word.foldr δ f
    let Kball := fun r : ℝ => Metric.closedBall (0 : Z) r
    let Ball := fun r : ℝ => Metric.ball (0 : Z) r
    let oneFrame : Z ≃L[ℝ] Z := ContinuousLinearEquiv.refl ℝ Z
    have regularInput := OriginalASDNativeWeakGaugesHaveTheirActualRegularNormalizedCores.the_same_original_maximal_weak_gauge_has_normalized_cores_on_its_actual_regular_charts S hGeo
    have axisInput := OriginalASDMaximalWeakGaugeGivesItsActualAxisNormalizedCores.the_actual_maximal_weak_gauge_has_its_normalized_axis_cores_with_the_same_original_jets S hGeo
    have hRegularRadius (a : M) : ∃ R : ℝ, 0 < R ∧ R < Real.pi ∧
        Kball R ⊆ domain (.inl (a, oneFrame)) ∩
          ordCoord (a, oneFrame) ⁻¹' AdjointTensorChartReadout.chartDomain E S.adjoint a := by
      simpa only [domain, ordCoord, regular, oneFrame, ContinuousLinearEquiv.refl_apply] using
        (regularInput a).1
    have hAxisRadius (s : Completion.Surface disk) : ∃ R : ℝ, 0 < R ∧ R < Real.pi ∧
        Kball R ⊆ domain (.inr s) := by
      obtain ⟨R, hR, hRπ, hShell⟩ := (axisInput s).1
      refine ⟨R, hR, hRπ, fun z hz => hShell ?_⟩
      change dist (origin s + z) (origin s) ≤ R
      rw [dist_eq_norm, add_sub_cancel_left]
      exact dist_zero_right z ▸ hz
    obtain ⟨Rreg, hRregSpec⟩ := Classical.axiomOfChoice hRegularRadius
    have hRreg (a : M) := (hRregSpec a).1
    have hRregπ (a : M) := (hRregSpec a).2.1
    have hRregDom (a : M) := (hRregSpec a).2.2
    obtain ⟨Raxis, hRaxisSpec⟩ := Classical.axiomOfChoice hAxisRadius
    have hRaxis (s : Completion.Surface disk) := (hRaxisSpec s).1
    have hRaxisπ (s : Completion.Surface disk) := (hRaxisSpec s).2.1
    have hRaxisDom (s : Completion.Surface disk) := (hRaxisSpec s).2.2
    clear hRegularRadius hRregSpec regularInput hAxisRadius hRaxisSpec axisInput
    obtain ⟨W, η, hWLoc, hW, hCover, hηLoc, hη, hηPartition, hηGerm,
        Irec, Jsrc, hIrec, hJsrc, hηFinset, hDiagonal⟩ :=
      OriginalASDOrbifoldPartitionHasItsActualDiagonalJetBudgets.the_same_actual_orbifold_partition_has_a_common_chartwise_jet_diagonal
          S hν hGeo (fun _ : M => oneFrame) (fun a => Rreg a / 5) (fun s => Raxis s / 5)
          (fun a => div_pos (hRreg a) (by norm_num))
          (fun s => div_pos (hRaxis s) (by norm_num))
    have originalWindows := OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures.the_same_original_ordinary_and_axis_windows_have_their_nested_physical_measures S hν hGeo
    have hGeomIndex (i : ℕ) : ∃ (a : Chart) (r : ℝ),
        (W i = ∅ ∧ a = .inl (q₀, oneFrame) ∧ r = -1) ∨
        0 < r ∧ W i = base a '' Ball r ∧
          match a with
          | .inl b => b.2 = oneFrame ∧ r < Rreg b.1 / 5
          | .inr s => r < Raxis s / 5 := by
      rcases (hW i).2.2 with hEmpty | hReg | hAxis
      · exact ⟨.inl (q₀, oneFrame), -1, Or.inl ⟨hEmpty, rfl, rfl⟩⟩
      · obtain ⟨a, r, _, hr, hrR, _, hImage, _⟩ := hReg
        refine ⟨.inl (a, oneFrame), r, Or.inr ⟨hr, ?_, rfl, hrR⟩⟩
        simpa only [base, Function.comp_def, Set.image_image] using hImage
      · obtain ⟨s, r, _, hr, hrR, _, _, _, _, hImage, _⟩ := hAxis
        refine ⟨.inr s, r, Or.inr ⟨hr, ?_, hrR⟩⟩
        rw [hImage]
        change Φ s '' Metric.ball (origin s) r = (Φ s ∘ (fun z : Z => origin s + z)) '' Ball r
        calc
          _ = Φ s '' ((fun z : Z => origin s + z) '' Ball r) := by rw [translatedGaugeBall]
          _ = _ := Set.image_image _ _ _
    obtain ⟨chartIndex, hGeom1⟩ := Classical.axiomOfChoice hGeomIndex
    obtain ⟨radius, hIndex⟩ := Classical.axiomOfChoice hGeom1
    clear hGeomIndex hGeom1 hWLoc hJsrc hηFinset

    let nativeDensity : Chart → Z → ℝ := fun a =>
      match a with
      | .inl b => fun z => PhysicalChartL2Comparison.chartDensity G g b.1 (ordCoord b z)
      | .inr s => fun z => OriginalASDDataToCoulombQuotient.originalConeVolumeDensity
          ν (S.metricData.surfaceMetrics s) (origin s + z)
    let nonramified : Chart → Set Z := fun a =>
      match a with
      | .inl _ => domain a
      | .inr s => (fun z : Z => origin s + z) ⁻¹'
          ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart
    let physicalPoint (a : Chart) (qFallback : M) : Z → M :=
      match a with
      | .inl b => fun z => (regular b).symm (ordCoord b z)
      | .inr s => fun z =>
          if hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart then
            ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨origin s + z, hz⟩
          else qFallback
    have hPhysical (i : ℕ) :
        ∃ win : PhysicalWindow μ inc (domain (chartIndex i)) (base (chartIndex i))
          (nativeDensity (chartIndex i)) (W i) (radius i),
          W i = ∅ ∨
            win.regular = nonramified (chartIndex i) ∧
            (∃ qFallback, win.point = physicalPoint (chartIndex i) qFallback) ∧
              match chartIndex i with
              | .inl _ => True
              | .inr s => ∀ k : ℤ, ASDAdjoint.deckCoordinates ν k (origin s) = origin s := by
      rcases hIndex i with ⟨hW0, _, hr0⟩ | ⟨hr, hWImage, hRadius⟩
      · rw [hW0, hr0]
        obtain ⟨win⟩ := physical_empty_window μ inc (domain (chartIndex i))
          (base (chartIndex i)) (nativeDensity (chartIndex i)) q₀
        exact ⟨win, Or.inl rfl⟩
      · generalize he : chartIndex i = a at hRadius hWImage ⊢
        cases a with
        | inl b =>
          obtain ⟨a, L⟩ := b
          change L = oneFrame ∧ radius i < Rreg a / 5 at hRadius
          obtain ⟨hL, hSmall⟩ := hRadius
          subst L
          have hK : Kball (Rreg a) ⊆ domain (.inl (a, oneFrame)) :=
            (hRregDom a).trans Set.inter_subset_left
          have hWin := originalWindows.1 a (Rreg a) (radius i)
            (hRreg a) (hRregπ a)
            (by simpa only [domain, ordCoord, regular, oneFrame, ContinuousLinearEquiv.refl_apply] using hK)
            hr hSmall
          obtain ⟨hOpen, hReg, hRegDom, hBase, _, hPoint, _, _, _, _, _, hShell,
            ρ, hρMeas, hρSmooth, hρValue, hGeom⟩ := hWin
          obtain ⟨win, hP, hRegEq, _⟩ := original_geometry_to_physical_window μ inc
            (physicalPoint (.inl (a, oneFrame)) q₀) hOpen hReg hRegDom
            hBase hPoint hr hShell (by simp) hWImage ρ hρMeas hρSmooth hρValue
            (fun t ht htr => by
              obtain ⟨hOpen, _, _, hSat, _, _, hFin, hMeas, hAe, hPush⟩ := hGeom t ht htr
              exact ⟨hOpen, hSat, hFin, hMeas, hAe, hPush⟩)
          exact ⟨win, Or.inr ⟨hRegEq, ⟨q₀, hP⟩, trivial⟩⟩
        | inr s =>
          obtain ⟨qFallback, _, hFixed, hNull, hWin⟩ :=
            originalWindows.2 s (Raxis s) (radius i)
              (hRaxis s) (hRaxisπ s) (hRaxisDom s) hr hRadius
          obtain ⟨hOpen, hReg, hRegDom, hBase, _, hPoint, _, _, _, _, _, hShell,
            ρ, hρMeas, hρSmooth, hρValue, hGeom⟩ := hWin
          obtain ⟨win, hP, hRegEq, _⟩ := original_geometry_to_physical_window μ inc
            (physicalPoint (.inr s) qFallback) hOpen hReg hRegDom
            hBase hPoint hr hShell hNull hWImage ρ hρMeas hρSmooth hρValue
            (fun t ht htr => by
              obtain ⟨hOpen, _, _, hSat, _, _, hFin, hMeas, hAe, hPush⟩ := hGeom t ht htr
              exact ⟨hOpen, hSat, hFin, hMeas, hAe, hPush⟩)
          exact ⟨win, Or.inr ⟨hRegEq, ⟨qFallback, hP⟩, hFixed⟩⟩
    obtain ⟨win, hWin⟩ := Classical.axiomOfChoice hPhysical
    clear hPhysical originalWindows
    let Bsmall := fun i => Ball (radius i)
    let Ksmall := fun i => Kball (radius i)
    let Qbuffer := fun i => Ball (2 * radius i)
    let Usource := fun i => Ball (4 * radius i)
    let Ws := fun i => base (chartIndex i) '' Usource i
    let phys := fun i => windowMeasure (win i).density (radius i)
    let ambientMass := fun i =>
      (volume : Measure Z).withDensity (fun z => ENNReal.ofReal ((win i).density z))
    let qp := fun i => (win i).point
    let Ω := fun i => inc ⁻¹' W i
    have hCoversComplement : (⋃ i, Ω i) = univ := by
      change (⋃ i, inc ⁻¹' W i) = univ
      rw [← Set.preimage_iUnion, hCover, Set.preimage_univ]
    have hWinPhys (i : ℕ) : IsOpen (Ω i) ∧ AEMeasurable (qp i) (phys i) ∧
        Measure.map (qp i) (phys i) = μ.restrict (Ω i) ∧ phys i univ < ⊤ := by
      refine ⟨(hW i).1.preimage continuous_subtype_val,
        (win i).pointMeasurable, (win i).pointPushforward, (win i).measureAt _ ?_⟩
      rcases hIndex i with ⟨_, _, hr⟩ | ⟨hr, _, _⟩
      · change Ball (radius i) ⊆ Ball (4 * radius i)
        rw [hr, show Ball (-1) = ∅ from Metric.ball_eq_empty.mpr (by norm_num)]
        exact Set.empty_subset _
      · exact Metric.ball_subset_ball (by linarith)
    have hSourceForDescent (i : ℕ) : IsOpen (Usource i) ∧ Usource i ⊆ domain (chartIndex i) ∧
        IsOpen (Ws i) ∧ Ws i = base (chartIndex i) '' Usource i ∧
        ∀ x ∈ domain (chartIndex i), base (chartIndex i) x ∈ Ws i ↔ x ∈ Usource i :=
      ⟨Metric.isOpen_ball, Metric.ball_subset_closedBall.trans (win i).shellSub,
        (win i).sourceImageOpen, rfl, (win i).sourceSaturated⟩

    have hSmallLeBuffer (i : ℕ) : Bsmall i ⊆ Qbuffer i := by
      rcases hIndex i with ⟨_, _, hr0⟩ | ⟨hr, _, _⟩
      · change Ball (radius i) ⊆ Ball (2 * radius i)
        rw [hr0, show Ball (-1) = ∅ from Metric.ball_eq_empty.mpr (by norm_num)]
        exact Set.empty_subset _
      · exact Metric.ball_subset_ball (by linarith)
    have hBufferLeSource (i : ℕ) : Qbuffer i ⊆ Usource i := by
      rcases hIndex i with ⟨_, _, hr0⟩ | ⟨hr, _, _⟩
      · change Ball (2 * radius i) ⊆ Ball (4 * radius i)
        rw [hr0, show Ball (2 * (-1)) = ∅ from Metric.ball_eq_empty.mpr (by norm_num)]
        exact Set.empty_subset _
      · exact Metric.ball_subset_ball (by linarith)
    have hShellSmallBuffer (i : ℕ) : Ksmall i ⊆ Qbuffer i := by
      rcases hIndex i with ⟨_, _, hr0⟩ | ⟨hr, _, _⟩
      · change Kball (radius i) ⊆ Ball (2 * radius i)
        rw [hr0, show Kball (-1) = ∅ from Metric.closedBall_eq_empty.mpr (by norm_num)]
        exact Set.empty_subset _
      · exact Metric.closedBall_subset_ball (by linarith)
    have hShellSmallLarge (i : ℕ) : Ksmall i ⊆ Usource i :=
      (hShellSmallBuffer i).trans (hBufferLeSource i)
    let Tensor := CovariantSobolev.Tensor (n := 4) (V := Y)
    let At (k : ℕ) (q : M) :=
      ContinuousMultilinearMap ℝ (fun _ : Fin k => TangentSpace (𝓡 4) q) (Y q)
    let evaluateAt (q : M) (k : ℕ) (v : Fin k → TangentSpace (𝓡 4) q) :
        At k q →ₗ[ℝ] Y q :=
      { toFun := fun A => A v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let nativeReadAt : ∀ (a : Chart) (qFallback : M) (k : ℕ) (w : GaugeWord k) (z : Z),
        At k (physicalPoint a qFallback z) →ₗ[ℝ] X := fun a =>
      match a with
      | .inl b => fun _ k w z =>
        let q := (regular b).symm (ordCoord b z)
        ((endFrame b.1).continuousLinearMapAt ℝ q).toLinearMap.comp
          (evaluateAt q k (fun j =>
            KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame b.1 (ordCoord b z) (w j)))
      | .inr s => fun qFallback k w z =>
        let U₀ := ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart
        if hz : origin s + z ∈ U₀ then
          let off : U₀ := ⟨origin s + z, hz⟩
          let q := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart off
          let hq : physicalPoint (.inr s) qFallback z = q := by
            change (if h : origin s + z ∈ U₀ then ASDAdjoint.coverPoint ν (S.atlas.charts s).chart
              ⟨origin s + z,h⟩ else qFallback) = q
            rw [dite_eq_left hz]
          movePhysicalRead (At k) hq <|
            (frameEnd ((S.atlas.charts s).unitaryFrame off)).comp
              (evaluateAt q k
                (fun j => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart off (d (w j))))
        else 0
    have hPointExists (i : ℕ) (hi : W i ≠ ∅) : ∃ qFallback, qp i = physicalPoint (chartIndex i) qFallback :=
      ((hWin i).resolve_left hi).2.1
    let readAt (i k : ℕ) (w : GaugeWord k) (z : Z) : At k (qp i z) →ₗ[ℝ] X :=
      if hi : W i = ∅ then 0 else
        let qFallback := Classical.choose (hPointExists i hi)
        let hp := congrFun (Classical.choose_spec (hPointExists i hi)) z
        movePhysicalRead (At k) hp (nativeReadAt (chartIndex i) qFallback k w z)
    let readTensor (i k : ℕ) (T : Tensor k) (w : GaugeWord k) (z : Z) :=
      readAt i k w z (T (qp i z))
    have hNativeReadAsFrame (i : ℕ) (hi : W i ≠ ∅) (k : ℕ) (B : Tensor k) (w : GaugeWord k)
        (z : Z) :
        readTensor i k B w z =
          let qFallback := Classical.choose (hPointExists i hi)
          let q := physicalPoint (chartIndex i) qFallback z
          nativeReadAt (chartIndex i) qFallback k w z (B q) := by
      simp only [readTensor, readAt, dite_eq_right hi]
      exact movePhysicalRead_apply (At k)
        (congrFun (Classical.choose_spec (hPointExists i hi)) z) _ B
    have hAxisRead (s : Completion.Surface disk) (qFallback : M) (k : ℕ) (B : Tensor k)
        (w : GaugeWord k) (z : Z) :
        nativeReadAt (.inr s) qFallback k w z (B (physicalPoint (.inr s) qFallback z)) =
          if hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart then
            let off : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart := ⟨origin s + z,hz⟩
            let q := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart off
            liftRead s off (B q (fun j => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart off
              (d (w j))))
          else 0 := by
      by_cases hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart
      · simp only [nativeReadAt, dite_eq_left hz]
        rw [movePhysicalRead_apply (At k) _ _ B]
        exact frameEnd_value _ _
      · simp only [nativeReadAt, dite_eq_right hz, LinearMap.zero_apply]
    have hReadTensorOrd (i : ℕ) (hi : W i ≠ ∅) (a : M)
        (hc : chartIndex i = .inl (a,oneFrame)) (k : ℕ) (B : Tensor k) (w : GaugeWord k) (z : Z) :
        readTensor i k B w z =
          let x := ordCoord (a,oneFrame) z
          let q := (regular (a,oneFrame)).symm x
          (endFrame a).continuousLinearMapAt ℝ q (B q (fun j => chartFrame a x (w j))) := by
      let fallback := Classical.choose (hPointExists i hi)
      refine (hNativeReadAsFrame i hi k B w z).trans ?_
      exact congrArg (fun a : Chart =>
        nativeReadAt a fallback k w z (B (physicalPoint a fallback z))) hc
    have hReadTensorAxis (i : ℕ) (hi : W i ≠ ∅) (s : Completion.Surface disk)
        (hc : chartIndex i = .inr s) (k : ℕ) (B : Tensor k) (w : GaugeWord k) (z : Z) :
        readTensor i k B w z =
          if hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart then
            let off : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart := ⟨origin s + z,hz⟩
            let q := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart off
            liftRead s off (B q (fun j => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart off
              (d (w j))))
          else 0 := by
      let fallback := Classical.choose (hPointExists i hi)
      refine (hNativeReadAsFrame i hi k B w z).trans ?_
      have hChart := congrArg (fun a : Chart =>
        nativeReadAt a fallback k w z (B (physicalPoint a fallback z))) hc
      exact hChart.trans (hAxisRead s fallback k B w z)
    let weight (k : ℕ) (B : Tensor k) := CovariantWeakSobolev.weightedTensor X g
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1) B
    have hCompareInput := OriginalASDLocalChartJetsControlTheirActualPhysicalPositiveNorm.the_same_regular_and_axis_jet_slots_control_the_original_physical_norm S hν hGeo
    have hCompare (i : ℕ) : ∃ L : ℝ, 0 < L ∧
        ∀ (k : ℕ), 1 ≤ k → k ≤ m → ∀ B : Tensor k, MemLp (weight k B) 2 μ →
          (∀ w, MemLp (readTensor i k B w) 2 (phys i)) →
          eLpNorm (weight k B) 2 (μ.restrict (Ω i)) ≤
            ENNReal.ofReal L * ∑ w : GaugeWord k, eLpNorm (readTensor i k B w) 2 (phys i) := by
      by_cases hi : W i = ∅
      · refine ⟨1, zero_lt_one, ?_⟩
        intro k hk hkm B hMem hR
        simp [Ω, hi]
      · rcases (hIndex i).resolve_left (fun h => hi h.1) with ⟨hr, hImage, hCase⟩
        let qFallback := Classical.choose (hPointExists i hi)
        have hMeasEq : phys i = ((volume : Measure Z).restrict (Bsmall i)).withDensity
            (fun z => ENNReal.ofReal (nativeDensity (chartIndex i) z)) :=
          windowMeasure_original (fun z hz => (win i).densityValue ((hBufferLeSource i) ((hSmallLeBuffer i) hz)))
        have hQDom : Ksmall i ⊆ domain (chartIndex i) :=
          (hShellSmallBuffer i).trans ((hBufferLeSource i).trans (hSourceForDescent i).2.1)
        rcases hc : chartIndex i with a | s
        · rcases a with ⟨a, La⟩
          rw [hc] at hCase
          have hLa : La = oneFrame := (show La = oneFrame ∧ _ from hCase).1
          subst La
          have hOp := hCompareInput.1 a (radius i) hr (by
            simpa only [hc, domain, ordCoord, regular, oneFrame, ContinuousLinearEquiv.refl_apply] using hQDom)
          obtain ⟨_, _, _, L, hL, hBound⟩ := hOp
          refine ⟨L, hL, ?_⟩
          intro k hk hkm B hB hRead
          have hTargetSet : Ω i = physicalPoint (.inl (a, oneFrame)) qFallback '' Bsmall i := by
            simp only [Ω, hImage, hc, base, inc]
            ext x
            constructor
            · rintro ⟨z, hz, he⟩
              exact ⟨z, hz, Subtype.ext he⟩
            · rintro ⟨z, hz, rfl⟩
              exact ⟨z, hz, rfl⟩
          have he (w : GaugeWord k) := funext (hReadTensorOrd i hi a hc k B w)
          have hSmallPhys : phys i = ((volume : Measure Z).restrict (Bsmall i)).withDensity
              (fun z => ENNReal.ofReal (nativeDensity (.inl (a,oneFrame)) z)) := by
            rw [hMeasEq, hc]
          rw [hTargetSet, hSmallPhys]
          rw [hSmallPhys] at hRead
          simp only [he] at hRead ⊢
          exact hBound k hk hkm B hB hRead
        · have hBallImage : W i = Φ s '' Metric.ball (origin s) (radius i) := by
            rw [hImage, hc]
            change (Φ s ∘ (fun z : Z => origin s + z)) '' Bsmall i = _
            calc
              _ = Φ s '' ((fun z : Z => origin s + z) '' Bsmall i) := (Set.image_image _ _ _).symm
              _ = _ := by rw [translatedGaugeBall]
          have hSat : ∀ x ∈ U s, Φ s x ∈ W i ↔ x ∈ Metric.ball (origin s) (radius i) := by
            intro x hx
            have hTrans : origin s + (x - origin s) = x := by abel
            have hd : x - origin s ∈ domain (chartIndex i) := by
              rw [hc]
              simpa only [domain, Set.mem_preimage, hTrans] using hx
            have h := (win i).smallLarge (x - origin s) hd
            simpa only [hc, base, hTrans, Metric.mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using h
          have hShell : Metric.closedBall (origin s) (radius i) ⊆ U s := by
            intro z hz
            have hTrans : origin s + (z-origin s) = z := by abel
            have hZ : z - origin s ∈ Ksmall i := by
              simpa only [Ksmall, Kball, Metric.mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using hz
            have h := hQDom hZ
            rw [hc] at h
            simpa only [domain, Set.mem_preimage, hTrans] using h
          obtain ⟨_, _, _, L, hL, hBound⟩ := hCompareInput.2 s qFallback (radius i)
            hr hShell (W i) (hW i).1 hBallImage hSat
          refine ⟨L, hL, ?_⟩
          intro k hk hkm B hB hRead
          have he (w : GaugeWord k) := funext (hReadTensorAxis i hi s hc k B w)
          have hSmallPhys : phys i = ((volume : Measure Z).restrict (Bsmall i)).withDensity
              (fun z => ENNReal.ofReal (nativeDensity (.inr s) z)) := by
            rw [hMeasEq, hc]
          rw [hSmallPhys] at hRead ⊢
          simp only [he, liftRead, ofOp, d, ← classicalDirection_eq] at hRead ⊢
          exact hBound k hk hkm B hB hRead
    obtain ⟨Lphys, hLphysSpec⟩ := Classical.axiomOfChoice hCompare
    have hLphys (i : ℕ) := (hLphysSpec i).1
    have hPhysicalCompare (i : ℕ) := (hLphysSpec i).2
    clear hCompare hLphysSpec hCompareInput

    let localCoefficients (chart : Chart)
        (C : Fin 4 → Z → X →L[ℝ] X) (Γ : Z → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop :=
      match chart with
      | .inl a =>
        (∀ b z (x : X), C b z x = ∑ out : Fin ASDWeightedGauge.endCoefficientDimension,
          (∑ j : Fin ASDWeightedGauge.endCoefficientDimension,
            CovariantWeakSobolev.connectionCoefficient X DE.val ASDWeightedGauge.endCoefficientBasis
              a.1 b out j (extChartAt (𝓡 4) a.1 a.1 + z) *
                ASDWeightedGauge.endCoefficientBasis.repr x j) • ASDWeightedGauge.endCoefficientBasis out) ∧
        Γ = fun z i j l => CovariantSobolev.christoffel g a.1 (extChartAt (𝓡 4) a.1 a.1 + z) l i j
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
            (origin s+z) (d i) (d j)).ofLp l)

    let Coeff := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension)
    let srcMass := fun i => windowMeasure (win i).density (4 * radius i)
    let weakRead (i k : ℕ) (w : GaugeWord k) : Z → X :=
      if hk : k ≤ m then
        readTensor i (CovariantSobolev.tensorRank 0 k) (T₀ ⟨k, Nat.lt_succ_of_le hk⟩)
          (fun j => w (Fin.cast (tensorRank_zero k) j))
      else fun _ => 0
    have hChartShape (i : ℕ) (hi : W i ≠ ∅) : (∃ a : M, chartIndex i = .inl (a, oneFrame)) ∨
        ∃ s : Completion.Surface disk, chartIndex i = .inr s := by
      have hFrame := ((hIndex i).resolve_left (fun h => hi h.1)).2.2
      rcases hc : chartIndex i with ⟨a, L⟩ | s
      · rw [hc] at hFrame
        have hL : L = oneFrame := (show L = oneFrame ∧ _ from hFrame).1
        exact Or.inl ⟨a, congrArg (fun F => Sum.inl (a,F)) hL⟩
      · exact Or.inr ⟨s, rfl⟩
    let matchedSource (ρ : Z → ℝ) (r : ℝ)
        (given : OriginalASDMaximalWeakGaugeHasItsMatchedNativeChartProfiles.SourceProfiles m ρ r) :
        SourceProfiles m ρ r :=
      ⟨given.approximants, given.value, given.jet, given.globallySmooth, given.compact,
        given.support, given.valueContinuous, given.uniform, given.zeroJet, given.mixed⟩
    let matchedReceiver (i : ℕ) (off : Set Z) (rd : ∀ k, GaugeWord k → Z → X)
        (given : OriginalASDMaximalWeakGaugeHasItsMatchedNativeChartProfiles.SourceProfiles
          m (win i).density (radius i))
        (p : OriginalASDMaximalWeakGaugeHasItsMatchedNativeChartProfiles.RecipientWeakProfile
          m (win i).density (radius i) off given rd)
        (hOff : (win i).regular = off) (hRead : ∀ k w z, rd k w z = weakRead i k w z) :
        RecipientWeakProfile m (win i).density (radius i) (win i).regular
          (matchedSource (win i).density (radius i) given) (weakRead i) :=
      ⟨p.connection, p.gamma, p.connectionSmooth, p.gammaSmooth, p.slots,
        (fun k hk w => (p.readSlots k hk w).trans
          (Filter.Eventually.of_forall (hRead k w))),
        p.zeroSlot,
        fun k hk b w v hv hvC hvS => p.tests k hk b w v hv hvC
          (by simpa only [hOff] using hvS)⟩
    have hMatchedWindow (i : ℕ) (hi : W i ≠ ∅) :
        ∃ (src : SourceProfiles m (win i).density (radius i))
          (recipient : RecipientWeakProfile m (win i).density (radius i)
            (win i).regular src (weakRead i)),
          (∀ n, deck (chartIndex i) (src.approximants n)) ∧
          (∀ z ∈ Ksmall i, SU (src.value z)) ∧
          (∀ z ∈ Qbuffer i, ∀ q : M, ∀ hq : q.val = base (chartIndex i) z,
            src.value z = read (chartIndex i) z q hq (value u q)) ∧
          localCoefficients (chartIndex i) recipient.connection recipient.gamma := by
      have hGeom := (hIndex i).resolve_left (fun he => hi he.1)
      have hρ := (win i).densityOnDomain hGeom.1
      have hOff := ((hWin i).resolve_left hi).1
      have hAxisDeck := ((hWin i).resolve_left hi).2.2
      let solve := OriginalASDMaximalWeakGaugeHasItsMatchedNativeChartProfiles.the_same_actual_maximal_weak_gauge_has_matched_source_and_recipient_profiles S hν hGeo u jets T₀ hReal
      rcases hChartShape i hi with ⟨a, hc⟩ | ⟨s, hc⟩
      · have hSmall := hGeom.2.2
        rw [hc] at hSmall
        have hr4 : 4 * radius i < Real.pi := by
          have hr := (show _ ∧ radius i < Rreg a / 5 from hSmall).2
          linarith [hRregπ a]
        obtain ⟨data, product, _, hSU, hNativeValue, hCΓ⟩ :=
          solve (.inl a) (radius i) (win i).density hGeom.1 hr4
            (by simpa only [hc, domain, ordCoord, oneFrame, ContinuousLinearEquiv.refl_apply]
              using (win i).shellSub)
            (win i).densityMeasurable
            (by simpa only [hc, domain, ordCoord, oneFrame, ContinuousLinearEquiv.refl_apply] using hρ.1)
            (by simpa only [hc, domain, nativeDensity, ordCoord, oneFrame, ContinuousLinearEquiv.refl_apply] using hρ.2)
            (by
              change ∀ᵐ z ∂phys i, _
              filter_upwards [(win i).aePoint] with z hz
              have hReg : z ∈ (win i).regular := hz.1
              rw [hOff, hc] at hReg
              exact ⟨(by simpa only [nonramified, domain, regular, ordCoord, oneFrame,
                ContinuousLinearEquiv.refl_apply] using hReg), hz.2⟩) trivial
        let receiver := matchedReceiver i _ _ data product
          (by simpa only [hc, nonramified, domain, ordCoord, oneFrame, ContinuousLinearEquiv.refl_apply]
            using hOff)
          (by
            intro k w z
            by_cases hk : k ≤ S.order
            · simp only [weakRead, m, dite_eq_left hk, hReadTensorOrd i hi a hc,
                regular, endFrame, ordCoord, oneFrame, ContinuousLinearEquiv.refl_apply]
              rfl
            · simp only [weakRead, m, dite_eq_right hk])
        refine ⟨_, receiver, ?_, hSU, ?_, ?_⟩
        · intro n
          let f := data.approximants n
          exact Eq.mpr (congrArg (fun c => deck c f) hc) trivial
        · intro z hz q hq
          have hBase : q.val = base (.inl (a,oneFrame)) z := by simpa only [hc] using hq
          have hEval := hNativeValue z hz q (by
            simpa only [base, ordCoord, oneFrame, ContinuousLinearEquiv.refl_apply] using hBase)
          by_cases hp : q ∈ (endFrame a).baseSet
          · rw [hReadOrd _ (a,oneFrame) hc _ _ hq _ hp]
            have hp' : q ∈ (trivializationAt X Y a).baseSet := hp
            simpa only [dite_eq_left hp', endFrame, value, matchedSource] using! hEval
          · have hd := (hSourceForDescent i).2.1 (hBufferLeSource i hz)
            rw [hc] at hd
            have hpoint : q = (regular (a,oneFrame)).symm (ordCoord (a,oneFrame) z) := Subtype.ext hBase
            exact (hp (hpoint.symm ▸ hd.2)).elim
        · exact Eq.mpr (congrArg (fun c => localCoefficients c receiver.connection receiver.gamma) hc) hCΓ
      · have hr := hGeom.2.2
        rw [hc] at hr
        have hr4 : 4 * radius i < Real.pi := by linarith [hRaxisπ s]
        obtain ⟨data, product, hDeck, hSU, hNativeValue, hCΓ⟩ :=
          solve (.inr s) (radius i) (win i).density hGeom.1 hr4
            (by simpa only [hc, domain] using (win i).shellSub) (win i).densityMeasurable
            (by simpa only [hc, domain] using hρ.1)
            (by simpa only [hc, domain, nativeDensity] using hρ.2)
            (by
              change ∀ᵐ z ∂phys i, _
              filter_upwards [(win i).aePoint] with z hz
              have hReg : z ∈ (win i).regular := hz.1
              rw [hOff, hc] at hReg
              exact ⟨hReg, hz.2⟩)
            (by simpa only [hc] using hAxisDeck)
        let receiver := matchedReceiver i _ _ data product (by simpa only [hc, nonramified] using hOff)
          (by
            intro k w z
            by_cases hk : k ≤ S.order
            · simp only [weakRead, m, dite_eq_left hk, hReadTensorAxis i hi s hc,
                origin, d, ← classicalDirection_eq, liftRead, ofOp]; rfl
            · simp only [weakRead, m, dite_eq_right hk])
        refine ⟨_, receiver, ?_, hSU, ?_, ?_⟩
        · intro n
          let f := data.approximants n
          exact Eq.mpr (congrArg (fun c => deck c f) hc) (hDeck n)
        · intro z hz q hq
          have hd := (hSourceForDescent i).2.1 (hBufferLeSource i hz)
          rw [hc] at hd
          have hBase : q.val = Φ s (origin s + z) := by simpa only [hc, base] using hq
          have hOffz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart := by
            refine ⟨hd, ?_⟩
            change Φ s (origin s + z) ∉ range (Completion.surfaceMap disk)
            rw [← hBase]
            exact q.property
          let z' : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart :=
            ⟨origin s+z,hOffz⟩
          have hq' : q = ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z' := Subtype.ext hBase
          subst q
          rw [hReadCover _ s hc z hOffz hq, frameEnd_value]
          have hzOrig :
              (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s) + z ∈
                ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart := hOffz
          simpa only [dite_eq_left hzOrig, liftRead, ofOp, origin, value, matchedSource, z'] using!
            hNativeValue z hz _ hBase
        · apply Eq.mpr (congrArg (fun c => localCoefficients c receiver.connection receiver.gamma) hc)
          obtain ⟨gc, BEnd, hMetric, hSmooth, hCorrect, hConnection, hGamma⟩ := hCΓ
          refine ⟨gc, BEnd, hMetric, hSmooth, ?_, ?_, ?_⟩
          · simpa only [U, liftRead, DE, ofOp] using! hCorrect
          · change product.connection = fun i z => BEnd (origin s + z) (ordinaryDirection i)
            exact hConnection.trans (by
              funext i z
              exact congrArg (fun v : Z => BEnd (origin s + z) v) (classicalDirection_eq i))
          · change product.gamma = fun z i j l =>
              (OriginalASDDataToCoulombQuotient.originalCoverChristoffelLinear gc
                (origin s + z) (ordinaryDirection i) (ordinaryDirection j)).ofLp l
            exact hGamma.trans (by
              funext z i j l
              exact congrArg₂ (fun x y : Z =>
                (OriginalASDDataToCoulombQuotient.originalCoverChristoffelLinear gc
                  (origin s + z) x y).ofLp l) (classicalDirection_eq i) (classicalDirection_eq j))
    have hChooseLocal (i : ℕ) :
        ∃ (src : SourceProfiles m (win i).density (radius i))
          (recipient : RecipientWeakProfile m (win i).density (radius i)
            (win i).regular src (weakRead i)),
          (∀ n, deck (chartIndex i) (src.approximants n)) ∧
          (∀ z ∈ Ksmall i, SU (src.value z)) ∧
          (∀ z ∈ Qbuffer i, ∀ q : M, ∀ hq : q.val = base (chartIndex i) z,
            src.value z = read (chartIndex i) z q hq (value u q)) ∧
          (W i ≠ ∅ → localCoefficients (chartIndex i) recipient.connection recipient.gamma) := by
      by_cases hi : W i = ∅
      · rcases ((hIndex i).resolve_right (fun hn => by
          have hImage := hn.2.1
          rw [hi] at hImage
          have hMem : base (chartIndex i) 0 ∈ base (chartIndex i) '' Bsmall i :=
            mem_image_of_mem _ (Metric.mem_ball_self hn.1)
          exact Set.notMem_empty _ (hImage.symm ▸ hMem))) with ⟨_, hc, hr⟩
        have hEmptyData (ρ : Z → ℝ) (off : Set Z) (rd : ∀ k, GaugeWord k → Z → X)
            (r : ℝ) (hr : r = -1) :
            ∃ src : SourceProfiles m ρ r, Nonempty (RecipientWeakProfile m ρ r off src rd) := by
          subst r
          obtain ⟨src⟩ := sourceProfiles_empty m ρ
          exact ⟨src, empty_recipient_weak_profile m ρ off src rd⟩
        obtain ⟨src, ⟨recipient⟩⟩ := hEmptyData (win i).density (win i).regular
          (weakRead i) (radius i) hr
        refine ⟨src, recipient, ?_, ?_, ?_, fun h => (h hi).elim⟩
        · intro n
          rw [show ∀ v : Z → X, deck (chartIndex i) v = True by
            intro v; rw [hc]]
          trivial
        · have he : Ksmall i = ∅ := by
            change Kball (radius i) = ∅
            rw [hr]
            exact Metric.closedBall_eq_empty.mpr (by norm_num)
          rw [he]
          simp
        · have he : Qbuffer i = ∅ := by
            change Ball (2 * radius i) = ∅
            rw [hr]
            exact Metric.ball_eq_empty.mpr (by norm_num)
          rw [he]
          simp
      · obtain ⟨source, receiver, hDeck, hSU, hRead, hCoefficients⟩ := hMatchedWindow i hi
        exact ⟨source, receiver, hDeck, hSU, hRead, fun _ => hCoefficients⟩
    obtain ⟨src, hChooseLocal1⟩ := Classical.axiomOfChoice hChooseLocal
    obtain ⟨recipient, hLocSpec⟩ := Classical.axiomOfChoice hChooseLocal1
    have hSrcDeck (i : ℕ) := (hLocSpec i).1
    have hSrcSU (i : ℕ) := (hLocSpec i).2.1
    have hSrcValueRead (i : ℕ) := (hLocSpec i).2.2.1
    have hCoefficients (i : ℕ) := (hLocSpec i).2.2.2
    clear hChooseLocal hChooseLocal1 hLocSpec hMatchedWindow hRreg hRregπ hRregDom hRaxis hRaxisπ hRaxisDom
    let Cconnection (i : ℕ) := (recipient i).connection
    let GammaChart (i : ℕ) := (recipient i).gamma
    let weakSlots (i : ℕ) := (recipient i).slots
    have hConnSmooth (i : ℕ) := (recipient i).connectionSmooth
    have hGammaSmooth (i : ℕ) := (recipient i).gammaSmooth
    have hWeakZero (i : ℕ) := (recipient i).zeroSlot
    have hWeakTests (i : ℕ) := (recipient i).tests
    have hWeakSlotRead (i : ℕ) (hi : W i ≠ ∅) (j : Fin m)
        (w : GaugeWord (CovariantSobolev.tensorRank 0 j.succ.val)) :
        let word : GaugeWord j.succ.val := fun l => w (Fin.cast (tensorRank_zero j.succ.val).symm l)
        (weakSlots i j.succ.val word : Z → X) =ᵐ[phys i]
          readTensor i (CovariantSobolev.tensorRank 0 j.succ.val) (T₀ j.succ) w := by
      have hJ := (recipient i).readSlots j.succ.val j.isLt
        (fun l => w (Fin.cast (tensorRank_zero j.succ.val).symm l))
      have hk : j.succ.val ≤ m := j.isLt
      simpa only [weakRead, dite_eq_left hk, Fin.cast_cast, Fin.cast_eq_self] using hJ
    have hRegularCoefficient (i : ℕ) (a : M) (hi : W i ≠ ∅)
        (hc : chartIndex i = .inl (a, oneFrame)) := by
      have h := Eq.mp (congrArg (fun a => localCoefficients a
        (recipient i).connection (recipient i).gamma) hc) (hCoefficients i hi)
      exact h.1
    have hRegularGamma (i : ℕ) (a : M) (hi : W i ≠ ∅)
        (hc : chartIndex i = .inl (a, oneFrame)) := by
      have h := Eq.mp (congrArg (fun a => localCoefficients a
        (recipient i).connection (recipient i).gamma) hc) (hCoefficients i hi)
      exact h.2
    have hAxisCoefficient (i : ℕ) (s : Completion.Surface disk) (hc : chartIndex i = .inr s)
        (hi : W i ≠ ∅) := by
      exact Eq.mp (congrArg (fun a => localCoefficients a
        (recipient i).connection (recipient i).gamma) hc) (hCoefficients i hi)

    have hCutoffRawSmooth (i : ℕ) :
        ContDiffOn ℝ ∞ (fun z => η i (base (chartIndex i) z)) (Usource i) := by
      by_cases h : W i = ∅
      · have hh : (fun z => η i (base (chartIndex i) z)) = fun _ : Z => 0 := by
          funext z
          by_contra hn
          have hηP := (hη i).2.2.1 (subset_tsupport _ hn)
          simp only [h, Set.notMem_empty] at hηP
        rw [hh]
        exact contDiffOn_const
      · rcases hc : chartIndex i with a | s
        · have hAffine : ContDiff ℝ ∞ (ordCoord a) :=
            contDiff_const.add a.2.contDiff
          have hSub : Set.MapsTo (ordCoord a) (Usource i) (regular a).target := by
            intro z hz
            have hzD := (hSourceForDescent i).2.1 hz
            rw [hc] at hzD
            exact hzD.1
          have hInv : ContMDiffOn 𝓘(ℝ,Z) (𝓡 4) ∞
              (fun z => (regular a).symm (ordCoord a z)) (Usource i) :=
            (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a.1).comp
              hAffine.contDiffOn.contMDiffOn hSub
          have hInc : ContMDiff (𝓡 4) (𝓡 4) ∞ inc :=
            contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)
          have hTotal := (hη i).1.comp_contMDiffOn
            (hInc.comp_contMDiffOn hInv)
          simpa only [hc, base, Function.comp_def] using hTotal.contDiffOn
        · have hAffine : ContDiff ℝ ∞ (fun z : Z => origin s + z) := contDiff_const.add contDiff_id
          have hSub : MapsTo (fun z : Z => origin s + z) (Usource i) (U s) := by
            intro z hz
            have hzD := (hSourceForDescent i).2.1 hz
            rw [hc] at hzD
            exact hzD
          have hLift := ((hη i).2.2.2.2 s).1
          simpa only [hc, base, Function.comp_def] using hLift.comp hAffine.contDiffOn hSub
    let β (i : ℕ) : Z → ℝ := (Usource i).indicator (fun z => η i (base (chartIndex i) z))
    have hβValue (i : ℕ) (z : Z) (hz : z ∈ Usource i) :
        β i z = η i (base (chartIndex i) z) := indicator_of_mem hz _
    have hβ (i : ℕ) : ContDiff ℝ ∞ (β i) ∧ tsupport (β i) ⊆ Ksmall i ∧
        ∀ z, 0 ≤ β i z ∧ β i z ≤ 1 := by
      have hZ (z : Z) (hz : z ∈ Usource i) (hzK : z ∉ Ksmall i) :
          η i (base (chartIndex i) z) = 0 := by
        by_contra hη0
        have hzW := (hη i).2.2.1 (subset_tsupport _ hη0)
        have hzDom := (hSourceForDescent i).2.1 hz
        exact hzK (Metric.ball_subset_closedBall (((win i).smallLarge z hzDom).1 hzW))
      obtain ⟨hs, hK⟩ := cutoff_zero_extension Metric.isOpen_ball Metric.isClosed_closedBall
        (hShellSmallBuffer i |>.trans (hBufferLeSource i)) (hCutoffRawSmooth i) hZ
      refine ⟨hs, hK, ?_⟩
      intro z
      by_cases hz : z ∈ Usource i
      · rw [hβValue i z hz]
        exact (hη i).2.2.2.1 _
      · simp [β, hz]

    have hSourceMeasures (i : ℕ) :
        srcMass i univ < ⊤ ∧ srcMass i (Usource i)ᶜ = 0 ∧ IsOpen (Usource i) ∧
          IsCompact (Ksmall i) ∧ Ksmall i ⊆ Usource i := by
      refine ⟨(win i).measureAt (4 * radius i) Subset.rfl, ?_, Metric.isOpen_ball,
        isCompact_closedBall _ _, hShellSmallLarge i⟩
      change (ambientMass i).restrict (Usource i) (Usource i)ᶜ = 0
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl,
        Set.compl_inter_self, measure_empty]
    obtain ⟨Nsrc, Csrc, hNsrc, hNsrcGe, hCsrc, hUnweightedError, hCutSmooth, hCutZero, hCutLim, hCutMixed⟩ :=
      OriginalASDOneCutoffPreservesTheSameMixedJetProfiles.the_original_smooth_scalar_cutoff_preserves_mixed_profiles_with_one_countable_uniform_subsequence
          S hm srcMass Usource Ksmall hSourceMeasures β hβ
          (fun i => (src i).approximants) (fun i => (src i).value) (fun i => (src i).jet)
          (fun i => (src i).globallySmooth)
          (fun i => ⟨(src i).valueContinuous, (src i).uniform, (src i).zeroJet⟩)
          (fun i => (src i).mixed)
    let f := fun i n => (src i).approximants (Nsrc i n)
    let cut := fun i n z => β i z • f i n z
    let expand := fun (w : List (Fin 4)) => w.foldr
      (fun i (ws : List (List (Fin 4) × List (Fin 4))) =>
        ws.map (fun v => (i :: v.1, v.2)) ++ ws.map (fun v => (v.1, i :: v.2))) [([], [])]
    let cutTarget := fun i w z =>
      ((expand w).map (fun a => ordinaryDerivatives a.1 (β i) z • (src i).jet a.2 z)).sum
    have hF (i n : ℕ) : ContDiff ℝ ∞ (f i n) ∧ HasCompactSupport (f i n) ∧
        tsupport (f i n) ⊆ Usource i ∧ deck (chartIndex i) (f i n) :=
      ⟨(src i).globallySmooth _, (src i).compact _, (src i).support _, hSrcDeck i _⟩
    have hηNative (i : ℕ) :
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (η i) ∧ HasCompactSupport (η i) ∧
          tsupport (η i) ⊆ Ws i ∧ (∀ x, 0 ≤ η i x) ∧
          ∀ s, ContDiffOn ℝ ∞ (η i ∘ Φ s) (U s) ∧
            ∀ k : ℤ, Set.EqOn ((η i ∘ Φ s) ∘ ASDAdjoint.deckCoordinates ν k) (η i ∘ Φ s) (U s) := by
      obtain ⟨hs, hc, hWη, hPos, hLift⟩ := hη i
      refine ⟨hs, hc, hWη.trans ?_, fun x => (hPos x).1, hLift⟩
      rw [(win i).partitionImage]
      exact image_mono (Metric.ball_subset_closedBall.trans (hShellSmallLarge i))
    obtain ⟨sections, liftSections, hSections, hLiftSections, hNormalize⟩ :=
      OriginalASDOnePartitionGivesTheSameSmoothNormalizedGauges.the_same_original_cutoff_partition_gives_a_single_orbifold_smooth_gauge_sequence
          S hν hGeo chartIndex Usource Ws η hSourceForDescent hηLoc hηNative
          hηPartition hηGerm f hF
    clear hCutoffRawSmooth hSourceMeasures hNsrc hNsrcGe hCsrc hCutZero hF hηNative
    let supportAt (i : ℕ) := tsupport (η i)
    let weightedSection (i n : ℕ) (q : M) : Y q := η i (inc q) • sections i n q
    let weightedLimit (i : ℕ) (q : M) : Y q := η i (inc q) • value u q
    have hWeightedZero (i n : ℕ) (q : M) (hq : inc q ∉ supportAt i) :
        weightedSection i n q = 0 := by
      simp [weightedSection, image_eq_zero_of_notMem_tsupport hq]
    have hWeightedLimitZero (i : ℕ) (q : M) (hq : inc q ∉ supportAt i) :
        weightedLimit i q = 0 := by
      simp [weightedLimit, image_eq_zero_of_notMem_tsupport hq]
    have hUnweightedOnGauge (i n : ℕ) (q : M) (hq : η i (inc q) ≠ 0) :
        ‖sections i n q - value u q‖ ≤ sourceError n := by
      have hqSupp : inc q ∈ supportAt i := subset_tsupport _ hq
      have hqW := (hη i).2.2.1 hqSupp
      rw [(win i).partitionImage] at hqW
      obtain ⟨z, hzSmall, hz⟩ := hqW
      have hzClosed : z ∈ Ksmall i := Metric.ball_subset_closedBall hzSmall
      have hqBase : q.val = base (chartIndex i) z := hz.symm
      have hNorm := ((hSections i n).2.2.2.2 z (hShellSmallLarge i hzClosed) q hqBase).2 (value u q)
      change ‖f i n z - read (chartIndex i) z q hqBase (value u q)‖ =
        ‖sections i n q - value u q‖ at hNorm
      calc
        _ = ‖f i n z - read (chartIndex i) z q hqBase (value u q)‖ := hNorm.symm
        _ = ‖f i n z - (src i).value z‖ :=
          congrArg (fun x : X => ‖f i n z - x‖)
            (hSrcValueRead i z (hSmallLeBuffer i hzSmall) q hqBase).symm
        _ ≤ _ := hUnweightedError i n z hzClosed

    have hLinearRead (a : Chart) (z : Z) (q : M) (hq : q.val = base a z) :
        ∃ L : Y q →ₗ[ℝ] X, ∀ x, read a z q hq x = L x := by
      cases a with
      | inl a =>
        by_cases h : q ∈ (endFrame a.1).baseSet
        · refine ⟨((endFrame a.1).continuousLinearEquivAt ℝ q h).toLinearEquiv.toLinearMap, ?_⟩
          intro x
          simp only [read, dite_eq_left h]
          rfl
        · exact ⟨0, fun x => by simp [read, h]⟩
      | inr s =>
        let U₀ := ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart
        by_cases hz : origin s + z ∈ U₀
        · let x : U₀ := ⟨origin s + z, hz⟩
          let pt := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart x
          have hp : q = pt := Subtype.ext hq
          subst q
          refine ⟨frameEnd ((S.atlas.charts s).unitaryFrame x), ?_⟩
          intro T
          exact hReadCover (.inr s) s rfl z hz hq T
        · exact ⟨0, fun T => by simp [read, U₀, hz]⟩
    have hReadSmul (a : Chart) (z : Z) (q : M) (h : q.val = base a z)
        (c : ℝ) (x : Y q) : read a z q h (c • x) = c • read a z q h x := by
      obtain ⟨L, hL⟩ := hLinearRead a z q h
      simp only [hL, map_smul]
    have hReadZero (a : Chart) (z : Z) (q : M) (h : q.val = base a z) :
        read a z q h (0 : Y q) = 0 := by
      obtain ⟨L, hL⟩ := hLinearRead a z q h
      simp only [hL, map_zero]
    have hCutRead (i n : ℕ) (z : Z) (hz : z ∈ Usource i) (q : M)
        (hq : q.val = base (chartIndex i) z) :
        cut i n z = read (chartIndex i) z q hq (weightedSection i n q) := by
      change β i z • f i n z = read (chartIndex i) z q hq (η i q.val • sections i n q)
      have hf : read (chartIndex i) z q hq (sections i n q) = f i n z :=
        ((hSections i n).2.2.2.2 z hz q hq).1
      rw [hβValue i z hz, hReadSmul, hf, hq]
    have hCutSourceZero (i n : ℕ) (z : Z) (hz : z ∈ Usource i)
        (hNo : base (chartIndex i) z ∉ supportAt i) : cut i n z = 0 := by
      simp only [cut, hβValue i z hz, image_eq_zero_of_notMem_tsupport hNo, zero_smul]
    let cutValue (i j : ℕ) (z : Z) := η i (base (chartIndex j) z) • (src j).value z
    have hSourceCutLimitRead (i : ℕ) (z : Z) (hz : z ∈ Usource i) (q : M)
        (hq : q.val = base (chartIndex i) z) :
        β i z • (src i).value z = read (chartIndex i) z q hq (weightedLimit i q) := by
      change β i z • (src i).value z = read (chartIndex i) z q hq (η i q.val • value u q)
      rw [hβValue i z hz, hReadSmul]
      by_cases hη0 : η i (base (chartIndex i) z) = 0
      · simp [hq, inc, hη0]
      · have hzW : base (chartIndex i) z ∈ W i :=
          (hη i).2.2.1 (subset_tsupport _ hη0)
        have hzShell : z ∈ closedGaugeBall (4 * radius i) := Metric.ball_subset_closedBall hz
        have hzSmall := ((win i).smallLarge z ((win i).shellSub hzShell)).1 hzW
        rw [← hSrcValueRead i z ((hSmallLeBuffer i) hzSmall) q hq, hq]
    have hTargetCutLimitRead (i j : ℕ) (z : Z) (hz : z ∈ Qbuffer j) (q : M)
        (hq : q.val = base (chartIndex j) z) :
        cutValue i j z = read (chartIndex j) z q hq (weightedLimit i q) := by
      change η i (base (chartIndex j) z) • (src j).value z =
        read (chartIndex j) z q hq (η i q.val • value u q)
      rw [hReadSmul, ← hSrcValueRead j z hz q hq, hq]
    have hBufferDom (i : ℕ) : Qbuffer i ⊆ domain (chartIndex i) :=
      ((hBufferLeSource i)).trans (hSourceForDescent i).2.1
    have hCutValueCont (i j : ℕ) : ContinuousOn (cutValue i j) (Qbuffer j) := by
      have hSub := (hBufferLeSource j)
      exact ((hη i).1.continuous.comp_continuousOn ((win j).baseContinuous.mono hSub)).smul
        ((src j).valueContinuous.mono hSub)
    let transferExponent (w : List (Fin 4)) : ℝ≥0∞ :=
      letI := Classical.propDecidable
      if w.length + 4 ≤ m then ∞ else if w.length + 2 ≤ m then 8 else
        if w.length + 1 ≤ m then 4 else 2
    let transferDerivative (w : List (Fin 4)) (f : Z → X) :=
      w.foldr (fun i g y => fderiv ℝ g y (classicalDirection i)) f
    have hTransferExponent (w : List (Fin 4)) :
        transferExponent w = mixedExponent m w := by
      by_cases h4 : w.length + 4 ≤ m
      · simp only [transferExponent, mixedExponent, ite_eq_left h4]
      · by_cases h2 : w.length + 2 ≤ m
        · simp only [transferExponent, mixedExponent, ite_eq_right h4, ite_eq_left h2]
        · by_cases h1 : w.length + 1 ≤ m
          · simp only [transferExponent, mixedExponent, ite_eq_right h4, ite_eq_right h2, ite_eq_left h1]
          · simp only [transferExponent, mixedExponent, ite_eq_right h4, ite_eq_right h2, ite_eq_right h1]
    have hTransferDerivative (w : List (Fin 4)) (f : Z → X) :
        transferDerivative w f = ordinaryDerivatives w f := by
      simp only [transferDerivative, classicalDirection_eq, ordinaryDerivatives]
    have hPair (i j : ℕ) : ∃ (out : ℕ → Z → X) (lim : List (Fin 4) → Z → X) (C : ℝ),
        1 ≤ C ∧ (∀ n, ContDiff ℝ ∞ (out n)) ∧
        (∀ n z, z ∈ Bsmall j → base (chartIndex j) z ∉ supportAt i → out n z = 0) ∧
        (∀ n z, z ∈ Bsmall j → ∀ q : M, ∀ hq : q.val = base (chartIndex j) z,
          out n z = read (chartIndex j) z q hq (weightedSection i n q)) ∧
        (∀ n z, z ∈ Bsmall j → ‖out n z‖ ≤ C) ∧
        TendstoUniformlyOn out (cutValue i j) atTop (Bsmall j) ∧
        (∀ w, w.length ≤ m →
          MemLp (lim w) (mixedExponent m w) (phys j) ∧
          (∀ n, MemLp (ordinaryDerivatives w (out n)) (mixedExponent m w) (phys j) ∧
            eLpNorm (ordinaryDerivatives w (out n)) (mixedExponent m w) (phys j) ≤ ENNReal.ofReal C) ∧
          Tendsto (fun n => eLpNorm (fun z => ordinaryDerivatives w (out n) z - lim w z)
            (mixedExponent m w) (phys j)) atTop (𝓝 0)) := by
      by_cases hOverlap : i ∈ Irec j
      · have hCoverSupp (y : Z) (hy : y ∈ Ksmall j)
            (hF : base (chartIndex j) y ∈ supportAt i) :
            base (chartIndex j) y ∈ base (chartIndex i) '' Usource i := by
          have hWi := (hη i).2.2.1 hF
          rw [(win i).partitionImage] at hWi
          exact image_mono (Metric.ball_subset_closedBall.trans (hShellSmallLarge i)) hWi
        have hρSource : ∀ x ∈ Usource i, 0 < (win i).density x := (win i).densityPositive
        have hρTarget : ∀ x ∈ Qbuffer j, 0 < (win j).density x :=
          fun x hx => (win j).densityPositive x ((hBufferLeSource j) hx)
        have hCutZeroAE : cutTarget i [] =ᵐ[windowMeasure (win i).density (4 * radius i)]
            (fun z => β i z • (src i).value z) := (hCutLim i).2
        obtain ⟨out, lim, C, hC, hOutSmooth, hOutZero, hOutRead, hOutNorm, hUnif, _, hLp, _⟩ :=
          OriginalASDActualRecipientHasTheSameWeightedEndCutoffSequence.the_actual_recipient_reads_the_same_source_cutoff_and_mixed_jet_limits
              S hm (ne_of_gt hν) hGeo (chartIndex i) (chartIndex j)
              (Usource i) (Qbuffer j) (Ksmall j) Metric.isOpen_ball Metric.isOpen_ball
              (hSourceForDescent i).2.1 (hBufferDom j) (isCompact_closedBall _ _)
              (hShellSmallBuffer j) (supportAt i) (isClosed_tsupport _) hCoverSupp
              (win i).density (win j).density (win i).densityMeasurable (win j).densityMeasurable
              (win i).densitySmooth.continuousOn
              ((win j).densitySmooth.continuousOn.mono ((hBufferLeSource j)))
              hρSource hρTarget (weightedSection i) (weightedLimit i) (cut i)
              (fun z => β i z • (src i).value z) (cutValue i j) (cutTarget i)
              (hWeightedZero i) (hWeightedLimitZero i) (fun n => (hCutSmooth i n).1)
              (hCutValueCont i j) (hCutSourceZero i) (hCutRead i) (hSourceCutLimitRead i)
              (hTargetCutLimitRead i j) (hCutLim i).1
              (by rwa [← windowMeasure_weighted])
              (fun w hw => by
                  have h := hCutMixed i w hw
                  rw [← windowMeasure_weighted]
                  change MemLp (cutTarget i w) (transferExponent w) (srcMass i) ∧
                    (∀ n, MemLp (transferDerivative w (cut i n)) (transferExponent w) (srcMass i)) ∧
                    Tendsto (fun n => eLpNorm (fun z =>
                      transferDerivative w (cut i n) z - cutTarget i w z)
                      (transferExponent w) (srcMass i)) atTop (𝓝 0)
                  simp only [hTransferExponent, hTransferDerivative]
                  exact ⟨h.2.2.1, fun n => (h.2.2.2.2.1 n).1, h.2.2.2.2.2⟩)
        let receiverMeasure := ((volume : Measure Z).restrict (Qbuffer j)).withDensity
          (fun z => ENNReal.ofReal ((win j).density z))
        have hSub : phys j ≤ receiverMeasure := by
          dsimp only [receiverMeasure]
          rw [← windowMeasure_weighted]
          exact Measure.restrict_mono ((hSmallLeBuffer j)) le_rfl
        refine ⟨out, lim, C, hC, fun n => (hOutSmooth n).1, ?_, ?_, ?_,
          hUnif.mono Metric.ball_subset_closedBall, ?_⟩
        · exact fun n z hz => hOutZero n z ((hSmallLeBuffer j) hz)
        · exact fun n z hz => hOutRead n z (Metric.ball_subset_closedBall hz)
        · exact fun n z hz => (hOutNorm z (Metric.ball_subset_closedBall hz)).2 n
        · intro w hw
          have hNormalized : MemLp (lim w) (transferExponent w) receiverMeasure ∧
              eLpNorm (lim w) (transferExponent w) receiverMeasure ≤ ENNReal.ofReal C ∧
              (∀ n, MemLp (transferDerivative w (out n)) (transferExponent w) receiverMeasure ∧
                eLpNorm (transferDerivative w (out n)) (transferExponent w) receiverMeasure ≤
                  ENNReal.ofReal C) ∧
              Tendsto (fun n => eLpNorm (fun z => transferDerivative w (out n) z - lim w z)
                (transferExponent w) receiverMeasure) atTop (𝓝 0) :=
            hLp w hw
          simp only [hTransferExponent, hTransferDerivative] at hNormalized
          obtain ⟨hLim, _, hOut, hConverges⟩ := hNormalized
          refine ⟨hLim.mono_measure hSub, ?_, restrict_mixed_convergence hSub hConverges⟩
          intro n
          exact ⟨(hOut n).1.mono_measure hSub,
            (eLpNorm_mono_measure _ hSub).trans (hOut n).2⟩
      · have hMiss (z : Z) (hz : z ∈ Bsmall j) : base (chartIndex j) z ∉ supportAt i := by
          intro hSupp
          have hIn : base (chartIndex j) z ∈ W j := (win j).partitionImage.symm ▸ mem_image_of_mem _ hz
          exact hOverlap ((hIrec i j).2 ⟨_, hSupp, subset_closure hIn⟩)
        have hZero : Set.EqOn (cutValue i j) (fun _ => 0) (Bsmall j) := by
          intro z hz
          simp [cutValue, image_eq_zero_of_notMem_tsupport (hMiss z hz)]
        refine ⟨fun _ _ => 0, fun _ _ => 0, 1, le_rfl, fun _ => contDiff_const,
          fun _ _ _ _ => rfl, ?_, fun _ _ _ => by simp, ?_, ?_⟩
        · intro n z hz q hq
          rw [hWeightedZero i n q (by simpa only [inc, hq] using hMiss z hz),
            hReadZero]
        · exact ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : X)) atTop (𝓝 0)).tendstoUniformlyOn_const _).congr_right hZero.symm
        · intro w _
          have hZeroDerivative : ordinaryDerivatives w (fun _ : Z => (0 : X)) = 0 :=
            ordinaryDerivatives_zero w
          simp only [hZeroDerivative, Pi.zero_apply, sub_zero, eLpNorm_fun_zero]
          exact ⟨MemLp.zero, fun _ => ⟨MemLp.zero, by rw [eLpNorm_zero]; exact bot_le⟩,
            tendsto_const_nhds⟩
    obtain ⟨output, hPair1⟩ :=
      Classical.axiomOfChoice (fun i => Classical.axiomOfChoice (hPair i))
    obtain ⟨limits, hPair2⟩ :=
      Classical.axiomOfChoice (fun i => Classical.axiomOfChoice (fun j => hPair1 i j))
    obtain ⟨Cpair, hPairSpec⟩ :=
      Classical.axiomOfChoice (fun i => Classical.axiomOfChoice (fun j => hPair2 i j))
    have hCpair (i j : ℕ) := (hPairSpec i j).1
    have hOutSmooth (i j : ℕ) := (hPairSpec i j).2.1
    have hOutZero (i j : ℕ) := (hPairSpec i j).2.2.1
    have hOutRead (i j : ℕ) := (hPairSpec i j).2.2.2.1
    have hOutBound (i j : ℕ) := (hPairSpec i j).2.2.2.2.1
    have hOutUniform (i j : ℕ) := (hPairSpec i j).2.2.2.2.2.1
    have hOutMixed (i j : ℕ) := (hPairSpec i j).2.2.2.2.2.2
    clear hPair hPair1 hPair2 hPairSpec hCutSmooth hCutLim hCutMixed hCutRead hCutSourceZero
      hSourceCutLimitRead hTargetCutLimitRead hCutValueCont hTransferExponent hTransferDerivative
      hWeightedZero hWeightedLimitZero hReadZero hβ hβValue

    exact finish_from_transfer_bundle S hν hGeo hTan hEnd u jets T₀ hReal
      W η hηLoc Irec hIrec hDiagonal
      chartIndex radius (fun i hi => ((hIndex i).resolve_left (fun h => hi h.1)).1)
      win (fun i hi => ((hWin i).resolve_left hi).1)
      hCoversComplement hWinPhys hSmallLeBuffer hBufferLeSource hShellSmallLarge hBufferDom
      readAt (fun i hi k w z => by simp only [readAt, dite_eq_left hi])
      hReadTensorOrd hReadTensorAxis
      Lphys hLphys hPhysicalCompare hChartShape
      (fun i => (src i).value) (fun i => (src i).valueContinuous) hSrcSU
      Cconnection GammaChart weakSlots hConnSmooth hGammaSmooth hWeakZero hWeakTests hWeakSlotRead
      hRegularCoefficient hRegularGamma hAxisCoefficient
      sections liftSections (fun s i n z => (hLiftSections s i n).2.1 z) hNormalize hUnweightedOnGauge
      output limits Cpair hCpair hOutSmooth hOutZero hOutRead hOutBound hOutUniform hOutMixed
      hReadOrd hReadCover hLinearRead
  · exact closedGraph_of_empty_complement S one (not_nonempty_iff.mp hM) u jets

end KnotHolonomy.ProofExecution20261113.OriginalASDWeakGaugeDomainIsExactlyItsClosedNativeGraph
