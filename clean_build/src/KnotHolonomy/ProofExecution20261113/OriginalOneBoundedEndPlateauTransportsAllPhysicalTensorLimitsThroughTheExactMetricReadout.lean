import KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalTailsMoveByLiteralIsometricTimeTranslationWithTheRestrictedMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalZeroReadIsInvariantUnderItsActualGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureTransformsUnderItsActualGauge
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open KnotHolonomy.Dots.Development.GaugeGeometry
open CovariantSobolev
open OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private measured_tensor_readout_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open OriginalBothPhysicalTailsMoveByLiteralIsometricTimeTranslationWithTheRestrictedMeasure
open private physical_tensor_readout_norm_eq_of_isometry from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
open private smooth_sub pullback_sub from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue
set_option maxHeartbeats 620000000
set_option maxRecDepth 151000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBoundedEndPlateauTransportsAllPhysicalTensorLimitsThroughTheExactMetricReadout

universe u

private theorem restricted_bound
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {U V : Set X} (hU : MeasurableSet U)
    {push : X → X} (hp : MeasurePreserving push (μ.restrict U) (μ.restrict V))
    {x y : X → F} (hx : AEStronglyMeasurable x μ)
    (hy : AEStronglyMeasurable y μ)
    (hoff : ∀ q ∉ U, y q = 0)
    (hon : ∀ q ∈ U, ‖y q‖ ≤ ‖x (push q)‖) :
    eLpNorm y 2 μ ≤ eLpNorm x 2 μ := by
  have hs : Function.support y ⊆ U := by
    intro q hq
    exact Classical.byContradiction fun hn => hq (hoff q hn)
  have hxV : AEStronglyMeasurable x (μ.restrict V) := hx.restrict
  calc
    eLpNorm y 2 μ = eLpNorm y 2 (μ.restrict U) :=
      (eLpNorm_restrict_eq_of_support_subset hy hs).symm
    _ ≤ eLpNorm (x ∘ push) 2 (μ.restrict U) := by
      apply eLpNorm_mono_ae hy.restrict
      filter_upwards [ae_restrict_mem hU] with q hq
      exact hon q hq
    _ = eLpNorm x 2 (μ.restrict V) :=
      eLpNorm_comp_measurePreserving hxV hp
    _ ≤ _ := eLpNorm_mono_measure x Measure.restrict_le_self

private theorem transport_readings
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {U V : Set X} (hU : MeasurableSet U)
    {push : X → X} (hp : MeasurePreserving push (μ.restrict U) (μ.restrict V))
    (x y : ℕ → X → F) (x₀ y₀ : X → F)
    (hy : ∀ n, AEStronglyMeasurable (y n) μ)
    (hoff : ∀ q ∉ U, (∀ n, y n q = 0) ∧ y₀ q = 0)
    (hon : ∀ q ∈ U, ∀ n, ‖y n q‖ ≤ ‖x n (push q)‖)
    (hd : ∀ q ∈ U, ∀ n k, ‖y n q - y k q‖ ≤ ‖x n (push q) - x k (push q)‖)
    (hl : ∀ q ∈ U, ∀ n, ‖y n q - y₀ q‖ ≤ ‖x n (push q) - x₀ (push q)‖)
    (v : ℕ → Lp F 2 μ) (hv : CauchySeq v)
    (hrepr : ∀ n, ⇑(v n) =ᵐ[μ] x n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ha : ∀ᵐ q ∂μ, Tendsto (fun i => x (φ i) q) atTop (𝓝 (x₀ q))) :
    ∃ w : ℕ → Lp F 2 μ,
      CauchySeq w ∧ (∀ n, (fun q => w n q) =ᵐ[μ] y n) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ᵐ q ∂μ, Tendsto (fun i => y (ψ i) q) atTop (𝓝 (y₀ q)) := by
  have hx (n : ℕ) : MemLp (x n) 2 μ :=
    (Lp.memLp (v n)).ae_eq (hrepr n)
  have hm (n : ℕ) : MemLp (y n) 2 μ := by
    rw [memLp_iff]
    refine lt_of_le_of_lt ?_ (hx n).eLpNorm_lt_top
    exact restricted_bound hU hp (hx n).aestronglyMeasurable (hy n)
      (fun q hq => (hoff q hq).1 n) (fun q hq => hon q hq n)
  let w : ℕ → Lp F 2 μ := fun n => (hm n).toLp (y n)
  have hw (n : ℕ) : ⇑(w n) =ᵐ[μ] y n := (hm n).coeFn_toLp
  have hdist (n k : ℕ) : edist (w n) (w k) ≤ edist (v n) (v k) := by
    rw [Lp.edist_def, Lp.edist_def]
    have hwsub : (⇑(w n) - ⇑(w k)) =ᵐ[μ] y n - y k :=
      (hw n).sub (hw k)
    have hvsub : (⇑(v n) - ⇑(v k)) =ᵐ[μ] x n - x k :=
      (hrepr n).sub (hrepr k)
    rw [eLpNorm_congr_ae hwsub, eLpNorm_congr_ae hvsub]
    apply restricted_bound hU hp ((hx n).aestronglyMeasurable.sub (hx k).aestronglyMeasurable) ((hy n).sub (hy k))
    · intro q hq
      rw [Pi.sub_apply, (hoff q hq).1 n, (hoff q hq).1 k, sub_zero]
    · exact fun q hq => hd q hq n k
  have hc : CauchySeq w := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hv ε hε
    exact ⟨N, fun n hn k hk => lt_of_le_of_lt (hdist n k) (hN n hn k hk)⟩
  refine ⟨w, hc, hw, φ, hφ, ?_⟩
  have hpull : ∀ᵐ q ∂μ.restrict U,
      Tendsto (fun i => x (φ i) (push q)) atTop (𝓝 (x₀ (push q))) :=
    hp.quasiMeasurePreserving.ae (ae_restrict_of_ae ha)
  filter_upwards [(ae_restrict_iff' hU).mp hpull] with q hq
  by_cases h : q ∈ U
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hq h) ε hε] with i hi
    rw [dist_eq_norm] at hi ⊢
    exact lt_of_le_of_lt (hl q h (φ i)) hi
  · obtain ⟨hseq, hlim⟩ := hoff q h
    simp only [hseq, hlim]
    exact tendsto_const_nhds

private theorem plateau_bound (x : ℝ) : |2 * x / (1 + x * x)| ≤ 1 := by
  have hd : 0 < 1 + x * x := by nlinarith [sq_nonneg x]
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [sq_nonneg (x + 1)]
  · apply (div_le_iff₀ hd).mpr
    nlinarith [sq_nonneg (x - 1)]

theorem one_true_bounded_plateau_transfers_strong_metric_readings_and_the_same_pointwise_limit_in_every_rank :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let r := ASDDomains.coefficientDimension
    let T := ASDAdjoint.CovariantTensor E
    let read := fun (m : ℕ) (A : T m) => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) A
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let CloseRead := fun (m : ℕ) (A : ℕ → T m) (A₀ : T m) =>
      ∃ v : ℕ → Lp (JetValue (n := 4) (r := r) m 0) 2 μ,
        CauchySeq v ∧ (∀ n, (fun p => v n p) =ᵐ[μ] read m (A n)) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ᵐ p ∂μ, Tendsto (fun i => read m (A (φ i)) p) atTop (𝓝 (read m A₀ p))
    S.GeometryConditions → Measured S →
    ∀ e : Bool, ∃ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧
      tsupport χ ⊆ U e ∧ (∀ p ∈ W e 3 1, χ p = 1) ∧ (∀ p, |χ p| ≤ 1) ∧
      ∀ f : OpenPartialHomeomorph P P,
        f.source = U e → MapsTo f (U e) (U e) →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
        (∀ p ∈ U e, ∀ (x y : TangentSpace (𝓡 4) p),
          g.tensor p x y = g.tensor (f p)
            (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p x)
            (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p y)) →
        let push : P → P := by classical exact (U e).piecewise f id
        MeasurePreserving push (μ.restrict (U e)) (μ.restrict f.target) →
        ∀ (m : ℕ) (A : ℕ → T m) (A₀ : T m),
          let shifted := fun (C : T m) (q : P) => χ q • originalActualAdjointTensorPullback E J e f C q
          (∀ n, SmoothTensor ad (A n)) → CloseRead m A A₀ →
          (∀ n, SmoothTensor ad (shifted (A n))) ∧
            CloseRead m (fun n => shifted (A n)) (shifted A₀) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g ad b r T read h Emap W U CloseRead hG hM e
  obtain ⟨hEnds, hCut⟩ :=
    the_same_open_end_translates_onto_its_actual_tail_and_preserves_the_measure_of_each_moving_strip
      S hG
  obtain ⟨hU, hRegion, _, _⟩ := hEnds e
  obtain ⟨v, hv, hs, hone, _⟩ := hCut e
  let χ : P → ℝ := fun q => 2 * v q / (1 + v q * v q)
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ := by
    have h₂ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun _ : P => (2 : ℝ)) := contMDiff_const
    have h₁ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun _ : P => (1 : ℝ)) := contMDiff_const
    have hd (q : P) : 1 + v q * v q ≠ 0 := by
      exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg _))
    exact (h₂.mul hv).div₀ (h₁.add (hv.mul hv)) hd
  have hSupp : tsupport χ ⊆ U e := by
    have hsub : Function.support χ ⊆ Function.support v := by
      intro q hq hz
      apply hq
      change v q = 0 at hz
      simp only [χ, hz, mul_zero, zero_div]
    exact (closure_mono hsub).trans hs
  have hOne (q : P) (hq : q ∈ W e 3 1) : χ q = 1 := by
    unfold χ
    rw [hone q hq]
    norm_num
  have hBound (q : P) : |χ q| ≤ 1 := plateau_bound (v q)
  refine ⟨χ, hχ, hSupp, hOne, hBound, ?_⟩
  intro f hSource hMap hf hInv hMetric push hPush m A A₀ shifted hA hClose
  have hSmooth (n : ℕ) : SmoothTensor ad (shifted (A n)) :=
    original_actual_cutoff_tensor_pullback_is_globally_smooth E J
      e (U e) hU hRegion f hSource hMap hf hInv χ hχ hSupp (A n) (hA n)
  refine ⟨hSmooth, ?_⟩
  obtain ⟨w, hw, hwread, φ, hφ, ha⟩ := hClose
  let F := JetValue (n := 4) (r := r) m 0
  have hMeas (n : ℕ) : AEStronglyMeasurable (read m (shifted (A n))) μ := by
    let _ : MeasurableSpace F := borel F
    let _ : BorelSpace F := ⟨rfl⟩
    let Y := shifted (A n)
    let W : P → F :=
      weightedJet ad g S.nativeAdjoint.val b (fun _ => 1) Y 0
    have hReadZero : read m Y = W := by
      funext q
      apply WithLp.ofLp_injective 2
      funext i
      have he := AdjointHigherCovariantJets.smoothJetTensor_full_value
        E J g S.reference.val.val S.nativeAdjoint Y (hSmooth n) 0 q
      exact congrArg (fun x : ASDAdjoint.Fiber E q =>
        (1 : ℝ) * metricFiberCoefficient ad b q x i.2)
          (congrFun he (fun l => metricFrame g q (i.1 l)))
    have hBorel : @Measurable P F (borel P) (borel F) W :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S (fun q => (hM.1 q).1) (fun q => (hM.1 q).2.2.2)
          m (shifted (A n)) (hSmooth n) (fun _ => 1) measurable_const 0
    change AEStronglyMeasurable (read m Y) μ
    rw [hReadZero]
    exact hBorel.aestronglyMeasurable
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let pull (C : T m) := originalActualAdjointTensorPullback E J e f C
  let R (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := m) ad g q b
  have hRead (C : T m) (q : P) : read m C q = R q (C q) :=
    unweighted_tensor_readout b g C q
  have hCoeff (q : P) (hq : q ∈ U e) :
      ∀ x : ASDAdjoint.Fiber E q, ‖originalActualAdjointEndCoefficient E e q x‖ = ‖x‖ := by
    obtain ⟨z, hz, _, rfl⟩ := (hRegion q).mp hq
    exact fun x => original_actual_adjoint_end_coefficient_norm E e z hz x
  have hPull (C : T m) (p : P) (hp : p ∈ U e) :
      ‖read m (pull C) p‖ = ‖read m C (f p)‖ := by
    obtain ⟨z, hz, _, rfl⟩ := (hRegion p).mp hp
    let q := ASDGeometry.endPoint G e z hz
    let L := mfderiv (𝓡 4) (𝓡 4) (f : P → P) q
    have hi := original_actual_adjoint_end_coefficient_linear_isInvertible E e z hz
    have heval (u : Fin m → TangentSpace (𝓡 4) q) :
        ‖pull C q u‖ = ‖C (f q) (fun i => L (u i))‖ := by
      have htr := (original_actual_tensor_pullback_coefficient_at_vectors
        E J e f (pull C) C q hi rfl u (fun i => L (u i)) (fun _ => rfl)).symm
      calc
        ‖pull C q u‖ = ‖originalActualAdjointEndCoefficient E e q (pull C q u)‖ :=
          (hCoeff q hp _).symm
        _ = ‖originalActualAdjointEndCoefficient E e (f q)
              (C (f q) (fun i => L (u i)))‖ := congrArg norm htr
        _ = _ := hCoeff (f q) (hMap hp) _
    have hiso := physical_tensor_readout_norm_eq_of_isometry S m q (f q)
      L (hMetric q hp) (pull C q) (C (f q)) heval
    exact (congrArg norm (hRead (pull C) q)).trans
      (hiso.trans (congrArg norm (hRead C (f q))).symm)
  have hScaled (C : T m) (q : P) :
      read m (shifted C) q = χ q • read m (pull C) q := by
    rw [hRead, hRead]
    exact map_smul (R q) (χ q) (pull C q)
  have hZero (C : T m) (q : P) (hq : q ∉ U e) :
      read m (shifted C) q = 0 := by
    have hz : χ q = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs' => hq (hSupp hs'))
    rw [hScaled, hz, zero_smul]
  have hNorm (C : T m) (q : P) (hq : q ∈ U e) :
      ‖read m (shifted C) q‖ = |χ q| * ‖read m C (push q)‖ := by
    have he : push q = f q := by simp only [push, Set.piecewise, ite_eq_left hq]
    rw [hScaled, norm_smul, Real.norm_eq_abs, hPull C q hq, he]
  have hSub (C D : T m) (q : P) :
      read m (C - D) q = read m C q - read m D q := by
    rw [hRead, hRead, hRead]
    exact map_sub (R q) (C q) (D q)
  have hShiftSub (C D : T m) : shifted (C - D) = shifted C - shifted D := by
    funext q
    change χ q • originalActualAdjointTensorPullback E J e f (C - D) q =
      χ q • originalActualAdjointTensorPullback E J e f C q -
      χ q • originalActualAdjointTensorPullback E J e f D q
    rw [pullback_sub E J e f C D, Pi.sub_apply]
    exact smul_sub (χ q) (pull C q) (pull D q)
  have hDiff (C D : T m) (q : P) (hq : q ∈ U e) :
      ‖read m (shifted C) q - read m (shifted D) q‖ =
        |χ q| * ‖read m C (push q) - read m D (push q)‖ := by
    rw [← hSub, ← hShiftSub, hNorm _ q hq, hSub]
  have hContract (q : P) (z : F) : |χ q| * ‖z‖ ≤ ‖z‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (hBound q)
  refine transport_readings hU.measurableSet hPush
    (fun n => read m (A n)) (fun n => read m (shifted (A n)))
    (read m A₀) (read m (shifted A₀)) hMeas ?_ ?_ ?_ ?_ w hw hwread φ hφ ha
  · exact fun q hq => ⟨fun n => hZero (A n) q hq, hZero A₀ q hq⟩
  · intro q hq n
    exact (hNorm (A n) q hq).le.trans (hContract q _)
  · intro q hq n k
    exact (hDiff (A n) (A k) q hq).le.trans (hContract q _)
  · intro q hq n
    exact (hDiff (A n) A₀ q hq).le.trans (hContract q _)

end KnotHolonomy.ProofExecution20261113.OriginalOneBoundedEndPlateauTransportsAllPhysicalTensorLimitsThroughTheExactMetricReadout
