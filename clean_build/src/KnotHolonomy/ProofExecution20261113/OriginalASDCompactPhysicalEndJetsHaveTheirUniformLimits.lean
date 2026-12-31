import KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicOrderedJetsHaveTheirActualUniformRepresentatives

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalEndJetsHaveTheirUniformLimits

private def OriginalCompactUniformContract : Prop :=
∀ (r : ℕ) (radius : ℝ), 0 < radius →
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin r);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (i : Fin 4) (v : E → A) x => fderiv ℝ v x (dir i);
  let δword := fun (word : List (Fin 4)) (v : E → A) => word.foldr δ v;
  let B := Metric.ball (0 : E) radius;
  let closedB := Metric.closedBall (0 : E) radius;
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  closedB ⊆ openBox →
  ∀ (ρ : E → ℝ), Measurable ρ → ContinuousOn ρ closedB → (∀ x ∈ closedB, 0 < ρ x) →
  let phys := ((volume : Measure E).restrict B).withDensity (fun x => ENNReal.ofReal (ρ x));
  let W := Σ k : Fin 5, Fin k.val → Fin 4;
  let sobFour := fun (v : E → A) => ∑ a : W, (eLpNorm (δword (List.ofFn a.2) v) 2 phys).toReal;
  ∃ C > (0 : ℝ),
    (∀ (v : E → A), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B →
      ∀ x, ‖v x‖ ≤ C * sobFour v) ∧
    ∀ (m : ℕ) (K : Set E), IsCompact K → K ⊆ B →
    ∀ (v : ℕ → E → A) (jets : List (Fin 4) → Lp A 2 phys) (approx : List (Fin 4) → ℕ → Lp A 2 phys),
      (∀ n, ContDiff ℝ ∞ (v n) ∧ tsupport (v n) ⊆ K) →
      (∀ word, word.length ≤ m →
        (∀ n, (fun x => approx word n x) =ᵐ[phys] δword word (v n)) ∧
        Tendsto (approx word) atTop (nhds (jets word))) →
      ∃ U : List (Fin 4) → E → A,
        (∀ word, word.length + 4 ≤ m →
          Continuous (U word) ∧ tsupport (U word) ⊆ K ∧
          ((fun x => U word x) =ᵐ[phys] fun x => jets word x) ∧
          TendstoUniformly (fun n => δword word (v n)) (U word) atTop ∧
          ∀ x, ‖U word x‖ ≤ C * ∑ a : W, ‖jets (List.ofFn a.2 ++ word)‖) ∧
        ∀ word, word.length + 5 ≤ m → ∀ i : Fin 4, δ i (U word) = U (i :: word)

open private Coord Haar Torus haarBox boxRead toTorus mass toTorus_boxRead
  measurable_toTorus coordinate lp_energy
  from KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
open private derivDir wordDeriv continuous_physical_memLp uniform_directions_give_fderiv
  from KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicOrderedJetsHaveTheirActualUniformRepresentatives

local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Fiber (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Axis := Fin 4
private abbrev Word := List Axis
private abbrev FourWords := Σ k : Fin 5, Fin k.val → Axis
private abbrev flat (B : Set Coord) := (volume : Measure Coord).restrict B
private abbrev physical (B : Set Coord) (ρ : Coord → ℝ) :=
  (flat B).withDensity (fun x => ENNReal.ofReal (ρ x))

private abbrev measuredShortNorm {r : ℕ} (μ : Measure Coord) (f : Coord → Fiber r) :=
  ∑ a : FourWords, (eLpNorm (wordDeriv (List.ofFn a.2) f) 2 μ).toReal

private theorem fixed_mass_pos : 0 < mass := by
  exact inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)

private theorem boxRead_measure :
    MeasurePreserving boxRead Haar (ENNReal.ofReal mass • flat haarBox) :=
  FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.1

private theorem boxRead_left_inverse (x : Coord) (hx : x ∈ haarBox) :
    boxRead (toTorus x) = x := by
  exact (FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.2.2.1 x hx)

private theorem toTorus_on_same_ball {B : Set Coord} (hB : B ⊆ haarBox) :
    Measure.QuasiMeasurePreserving toTorus (flat B) Haar := by
  let κ := ENNReal.ofReal mass
  let σ := κ • flat haarBox
  have hκ0 : κ ≠ 0 := (ENNReal.ofReal_pos.mpr fixed_mass_pos).ne'
  have ht : MeasurePreserving toTorus σ Haar := by
    refine ⟨measurable_toTorus, ?_⟩
    change Measure.map toTorus (ENNReal.ofReal mass • flat haarBox) = Haar
    rw [← boxRead_measure.map_eq, Measure.map_map measurable_toTorus boxRead_measure.measurable,
      show toTorus ∘ boxRead = id from funext toTorus_boxRead, Measure.map_id]
  have hLe : flat B ≤ κ⁻¹ • σ := by
    change flat B ≤ κ⁻¹ • κ • flat haarBox
    rw [smul_smul, ENNReal.inv_mul_cancel hκ0 ENNReal.ofReal_ne_top, one_smul]
    exact Measure.restrict_mono hB le_rfl
  exact ht.quasiMeasurePreserving.mono_left (Measure.absolutelyContinuous_of_le_smul hLe)

private theorem haar_integral_on_supported_ball {B : Set Coord} (hB : B ⊆ haarBox)
    (f : Coord → ℝ) (hf : Continuous f) (hz : ∀ x ∉ B, f x = 0) :
    (∫ z : Torus, f (boxRead z) ∂Haar) = mass * ∫ x : Coord, f x ∂(flat B) := by
  have hBox : (∫ x : Coord, f x ∂(flat haarBox)) = ∫ x : Coord, f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hz x (fun hu => hx (hB hu))
  have hBall : (∫ x : Coord, f x ∂(flat B)) = ∫ x : Coord, f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hz
  calc
    _ = ∫ x : Coord, f x ∂(ENNReal.ofReal mass • flat haarBox) := by
      rw [← integral_map boxRead_measure.measurable.aemeasurable hf.aestronglyMeasurable,
        boxRead_measure.map_eq]
    _ = _ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal fixed_mass_pos.le, hBox, hBall]
      rfl

/-- The finite physical measure and its positive lower bound are on the original ball. -/
private theorem positive_density_on_closed_ball (R : ℝ) (hR : 0 < R)
    (ρ : Coord → ℝ) (hρ : ContinuousOn ρ (Metric.closedBall 0 R))
    (hPos : ∀ x ∈ Metric.closedBall (0 : Coord) R, 0 < ρ x) :
    ∃ lower > (0 : ℝ),
      IsFiniteMeasure (physical (Metric.ball 0 R) ρ) ∧
      ENNReal.ofReal lower • flat (Metric.ball 0 R) ≤ physical (Metric.ball 0 R) ρ := by
  let B := Metric.ball (0 : Coord) R
  let KB := Metric.closedBall (0 : Coord) R
  have hne : KB.Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  have hc : IsCompact KB := isCompact_closedBall _ _
  obtain ⟨a, ha, hA⟩ := hc.exists_isMinOn hne hρ
  obtain ⟨b, hb, hB⟩ := hc.exists_isMaxOn hne hρ
  have hmin : ∀ᵐ x ∂(flat B), ENNReal.ofReal (ρ a) ≤ ENNReal.ofReal (ρ x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Coord)) Metric.isOpen_ball.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hA (Metric.ball_subset_closedBall hx))
  have hmax : ∀ᵐ x ∂(flat B), ENNReal.ofReal (ρ x) ≤ ENNReal.ofReal (ρ b) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Coord)) Metric.isOpen_ball.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hB (Metric.ball_subset_closedBall hx))
  have hLe : physical B ρ ≤ ENNReal.ofReal (ρ b) • flat B := by
    rw [← withDensity_const]
    exact withDensity_mono hmax
  refine ⟨ρ a, hPos a ha, ?_, ?_⟩
  · refine ⟨(Measure.le_iff.mp hLe _ MeasurableSet.univ).trans_lt ?_⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono Metric.ball_subset_closedBall).trans_lt hc.measure_lt_top)
  · rw [← withDensity_const]
    exact withDensity_mono hmin

private theorem wordDeriv_append {r : ℕ} (w v : Word) (f : Coord → Fiber r) :
    wordDeriv (w ++ v) f = wordDeriv w (wordDeriv v f) :=
  List.foldr_append

private theorem smooth_word_support {r : ℕ} (f : Coord → Fiber r)
    (hf : ContDiff ℝ ∞ f) (w : Word) :
    ContDiff ℝ ∞ (wordDeriv w f) ∧ tsupport (wordDeriv w f) ⊆ tsupport f := by
  induction w with
  | nil => exact ⟨hf, subset_rfl⟩
  | cons i w ih =>
    refine ⟨?_, (tsupport_fderiv_apply_subset (f := wordDeriv w f) ℝ (coordinate i)).trans ih.2⟩
    apply contDiffOn_univ.mp
    exact (ih.1.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)).clm_apply contDiffOn_const

private theorem wordDeriv_sub {r : ℕ} (f g : Coord → Fiber r)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : Word) :
    wordDeriv w (fun x => f x - g x) = fun x => wordDeriv w f x - wordDeriv w g x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change derivDir i (wordDeriv w (fun x => f x - g x)) = _
    rw [ih]
    funext x
    have h₁ := (smooth_word_support f hf w).1.differentiable (by simp) x
    have h₂ := (smooth_word_support g hg w).1.differentiable (by simp) x
    change fderiv ℝ (wordDeriv w f - wordDeriv w g) x (coordinate i) = _
    rw [fderiv_sub h₁ h₂]
    rfl

private def readInHaar {r : ℕ} (f : Coord → Fiber r) (hf : Continuous f) : Lp (Fiber r) 2 Haar :=
  (continuous_physical_memLp f hf).toLp (fun z => f (boxRead z))

private theorem readInHaar_value {r : ℕ} (f : Coord → Fiber r) (hf : Continuous f) :
    (fun z : Torus => readInHaar f hf z) =ᵐ[Haar] fun z => f (boxRead z) :=
  (continuous_physical_memLp f hf).coeFn_toLp

private theorem same_haar_norm_le_physical {r : ℕ} {B : Set Coord} (hB : B ⊆ haarBox)
    (μ : Measure Coord) [IsFiniteMeasure μ] (c : ℝ) (hc : 0 < c)
    (hLower : ENNReal.ofReal c • flat B ≤ μ)
    (f : Coord → Fiber r) (hf : Continuous f) (hfC : HasCompactSupport f) (hfB : tsupport f ⊆ B) :
    ‖readInHaar f hf‖ ≤ Real.sqrt (mass / c) * (eLpNorm f 2 μ).toReal := by
  have hMem : MemLp f 2 μ := hf.memLp_of_hasCompactSupport hfC
  let P := hMem.toLp f
  have hNorm : ‖P‖ ^ 2 = ∫ x : Coord, ‖f x‖ ^ 2 ∂μ := by
    rw [lp_energy]
    exact integral_congr_ae ((hMem.coeFn_toLp).mono fun x hx => congrArg (fun t : Fiber r => ‖t‖ ^ 2) hx)
  have hHaar : ‖readInHaar f hf‖ ^ 2 = mass * ∫ x : Coord, ‖f x‖ ^ 2 ∂(flat B) := by
    rw [lp_energy]
    calc
      _ = ∫ z : Torus, ‖f (boxRead z)‖ ^ 2 ∂Haar :=
        integral_congr_ae ((readInHaar_value f hf).mono fun z hz =>
          congrArg (fun t : Fiber r => ‖t‖ ^ 2) hz)
      _ = _ := haar_integral_on_supported_ball hB _ (hf.norm.pow 2) (fun x hx => by
        change ‖f x‖ ^ 2 = 0
        rw [image_eq_zero_of_notMem_tsupport (fun hu => hx (hfB hu)), norm_zero, zero_pow (by decide)])
  have hSq : Integrable (fun x : Coord => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hMem
  have hMono := integral_mono_measure hLower
    (Eventually.of_forall fun x : Coord => sq_nonneg ‖f x‖) hSq
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, ← hNorm] at hMono
  have hdiv : (∫ x : Coord, ‖f x‖ ^ 2 ∂(flat B)) ≤ ‖P‖ ^ 2 / c := by
    apply (le_div_iff₀ hc).mpr
    simpa only [smul_eq_mul, mul_comm] using hMono
  rw [← Lp.norm_toLp f hMem]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [hHaar, mul_pow, Real.sq_sqrt (div_nonneg fixed_mass_pos.le hc.le)]
  exact (mul_le_mul_of_nonneg_left hdiv fixed_mass_pos.le).trans_eq (by ring)

/-- Support in the first factor suffices for integrability against a smooth test. -/
private theorem compact_pair_integrable {r : ℕ} {f g : Coord → Fiber r}
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport f) :
    Integrable (fun x => inner ℝ (f x) (g x)) (volume : Measure Coord) := by
  apply (hf.inner hg).integrable_of_hasCompactSupport
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra h
  exact hx (show inner ℝ (f x) (g x) = 0 by
    rw [image_eq_zero_of_notMem_tsupport h, inner_zero_left])

private theorem flat_compact_integration_by_parts {r : ℕ} {B : Set Coord}
    {f g : Coord → Fiber r} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfC : HasCompactSupport f) (hfB : tsupport f ⊆ B) (i : Axis) :
    (∫ x : Coord, inner ℝ (derivDir i f x) (g x) ∂(flat B)) =
      -(∫ x : Coord, inner ℝ (f x) (derivDir i g x) ∂(flat B)) := by
  have hi : tsupport (derivDir i f) ⊆ tsupport f :=
    tsupport_fderiv_apply_subset (f := f) ℝ (coordinate i)
  have hContF : Continuous (derivDir i f) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hContG : Continuous (derivDir i g) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hIBP := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Coord)) (v := coordinate i) (B := innerSL ℝ)
    (compact_pair_integrable hContF hg.continuous (hfC.fderiv_apply ℝ (coordinate i)))
    (compact_pair_integrable hf.continuous hContG hfC)
    (compact_pair_integrable hf.continuous hg.continuous hfC)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)
  have hLeft : (∫ x : Coord, inner ℝ (derivDir i f x) (g x) ∂(flat B)) =
    ∫ x : Coord, inner ℝ (derivDir i f x) (g x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hfB (hi h))), inner_zero_left]
  have hRight : (∫ x : Coord, inner ℝ (f x) (derivDir i g x) ∂(flat B)) =
    ∫ x : Coord, inner ℝ (f x) (derivDir i g x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hfB h)), inner_zero_left]
  rw [hLeft, hRight, ← neg_neg (∫ x : Coord, inner ℝ (derivDir i f x) (g x))]
  exact congrArg Neg.neg hIBP.symm

private theorem haar_pair_on_supported_ball {r : ℕ} {B : Set Coord} (hBox : B ⊆ haarBox)
    (f g : Coord → Fiber r) (hf : Continuous f) (hg : Continuous g) (hB : tsupport f ⊆ B) :
    (∫ z : Torus, inner ℝ (readInHaar f hf z) (g (boxRead z)) ∂Haar) =
      mass * ∫ x : Coord, inner ℝ (f x) (g x) ∂(flat B) := by
  calc
    _ = ∫ z : Torus, inner ℝ (f (boxRead z)) (g (boxRead z)) ∂Haar := by
      apply integral_congr_ae
      filter_upwards [readInHaar_value f hf] with z hz
      rw [hz]
    _ = _ := haar_integral_on_supported_ball hBox _ (hf.inner hg) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hB h)), inner_zero_left])

private abbrev compactHaarSlots {r : ℕ} (f : Coord → Fiber r) (hf : ContDiff ℝ ∞ f) :
    Word → Lp (Fiber r) 2 Haar :=
  fun w => readInHaar (wordDeriv w f) (smooth_word_support f hf w).1.continuous

open private WeakSteps from
  KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicOrderedJetsHaveTheirActualUniformRepresentatives

private theorem compact_haar_weak_steps {r : ℕ} {B : Set Coord} (hBox : B ⊆ haarBox)
    (f : Coord → Fiber r) (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    (hfB : tsupport f ⊆ B) (m : ℕ) : WeakSteps m (compactHaarSlots f hf) := by
  intro w i _ g hg _
  have hw := smooth_word_support f hf w
  have hwi := smooth_word_support f hf (i :: w)
  have hGC : Continuous (derivDir i g) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  change (∫ z : Torus, inner ℝ (compactHaarSlots f hf (i :: w) z) (g (boxRead z)) ∂Haar) =
    -(∫ z : Torus, inner ℝ (compactHaarSlots f hf w z) (derivDir i g (boxRead z)) ∂Haar)
  rw [compactHaarSlots, compactHaarSlots,
    haar_pair_on_supported_ball hBox _ _ _ hg.continuous (hwi.2.trans hfB),
    haar_pair_on_supported_ball hBox _ _ _ hGC (hw.2.trans hfB)]
  change mass * (∫ x : Coord, inner ℝ (derivDir i (wordDeriv w f) x) (g x) ∂(flat B)) =
    -(mass * ∫ x : Coord, inner ℝ (wordDeriv w f x) (derivDir i g x) ∂(flat B))
  rw [flat_compact_integration_by_parts hw.1 hg
    (hfC.of_isClosed_subset (isClosed_tsupport _) hw.2) (hw.2.trans hfB) i, mul_neg]

/-- Apply the periodic estimate to the actual compact jets read through the Haar chart. -/
private theorem smooth_compact_estimate (r : ℕ) {B : Set Coord} (hOpen : IsOpen B)
    (hBox : B ⊆ haarBox) (μ : Measure Coord) [IsFiniteMeasure μ] (c : ℝ) (hc : 0 < c)
    (hLower : ENNReal.ofReal c • flat B ≤ μ) :
    ∃ C > (0 : ℝ), ∀ f : Coord → Fiber r, ContDiff ℝ ∞ f →
      HasCompactSupport f → tsupport f ⊆ B → ∀ x, ‖f x‖ ≤ C * measuredShortNorm μ f := by
  obtain ⟨C₀, hC₀, _, hUniform⟩ :=
    OriginalASDPeriodicOrderedJetsHaveTheirActualUniformRepresentatives.the_same_original_periodic_ordered_jets_have_uniform_continuous_representatives r
  refine ⟨C₀ * Real.sqrt (mass / c), mul_pos hC₀ (Real.sqrt_pos.2 (div_pos fixed_mass_pos hc)), ?_⟩
  intro f hf hfC hfB x
  let slots := compactHaarSlots f hf
  obtain ⟨_, _, _, _, _, _, U, hU, _⟩ :=
    hUniform 4 slots (compact_haar_weak_steps hBox f hf hfC hfB 4)
  obtain ⟨hUC, _, hUAE, _, hUB⟩ := hU [] (by decide)
  have hOnHaar : (fun z : Torus => U [] (boxRead z)) =ᵐ[Haar] fun z => f (boxRead z) :=
    hUAE.trans (readInHaar_value f hf.continuous)
  have hOnBall : (U []) =ᵐ[flat B] f := by
    filter_upwards [(toTorus_on_same_ball hBox).ae hOnHaar,
      ae_restrict_mem (μ := (volume : Measure Coord)) hOpen.measurableSet] with y hy hyB
    change U [] (boxRead (toTorus y)) = f (boxRead (toTorus y)) at hy
    simpa only [boxRead_left_inverse y (hBox hyB)] using hy
  have hPointwise : EqOn (U []) f B :=
    Measure.eqOn_of_ae_eq hOnBall hUC.continuousOn hf.continuous.continuousOn
      (by rw [hOpen.interior_eq]; exact subset_closure)
  by_cases hx : x ∈ B
  · rw [← hPointwise hx]
    refine (hUB x).trans ?_
    have hSum : (∑ a : FourWords, ‖slots (List.ofFn a.2 ++ [])‖) ≤
        Real.sqrt (mass / c) * measuredShortNorm μ f := by
      simp only [measuredShortNorm, Finset.mul_sum, List.append_nil]
      refine Finset.sum_le_sum fun a _ => ?_
      have h := smooth_word_support f hf (List.ofFn a.2)
      exact same_haar_norm_le_physical hBox μ c hc hLower _ h.1.continuous
        (hfC.of_isClosed_subset (isClosed_tsupport _) h.2) (h.2.trans hfB)
    exact (mul_le_mul_of_nonneg_left hSum hC₀.le).trans_eq (by ring)
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hfB h)), norm_zero]
    exact mul_nonneg (mul_nonneg hC₀.le (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)


private abbrev StoredSlots (r : ℕ) (μ : Measure Coord) := Word → Lp (Fiber r) 2 μ

private abbrev StrongPhysicalJets {r : ℕ} (μ : Measure Coord) (m : ℕ)
    (v : ℕ → Coord → Fiber r) (jets : StoredSlots r μ) (approx : Word → ℕ → Lp (Fiber r) 2 μ) :=
  ∀ w : Word, w.length ≤ m →
    (∀ n, (fun x => approx w n x) =ᵐ[μ] wordDeriv w (v n)) ∧
    Tendsto (approx w) atTop (nhds (jets w))

private theorem eligible_prefix_length {m : ℕ} {w : Word} (hw : w.length + 4 ≤ m)
    (a : FourWords) : (List.ofFn a.2 ++ w).length ≤ m := by
  have ha := a.1.isLt
  rw [List.length_append, List.length_ofFn]
  omega

private theorem norm_of_same_slot {r : ℕ} {μ : Measure Coord} (J : Lp (Fiber r) 2 μ)
    (f : Coord → Fiber r) (h : (fun x => J x) =ᵐ[μ] f) :
    (eLpNorm f 2 μ).toReal = ‖J‖ := by
  rw [eLpNorm_congr_ae h.symm, Lp.norm_def]

private theorem slot_dist_bound {r : ℕ} {B K : Set Coord} (hK : IsCompact K) (hKB : K ⊆ B)
    {μ : Measure Coord} {C : ℝ}
    (hBound : ∀ f : Coord → Fiber r, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ B → ∀ x, ‖f x‖ ≤ C * measuredShortNorm μ f)
    {m : ℕ} {v : ℕ → Coord → Fiber r} {jets : StoredSlots r μ}
    {approx : Word → ℕ → Lp (Fiber r) 2 μ}
    (hv : ∀ n, ContDiff ℝ ∞ (v n) ∧ tsupport (v n) ⊆ K)
    (hStrong : StrongPhysicalJets μ m v jets approx)
    (w : Word) (hw : w.length + 4 ≤ m) (n l : ℕ) (x : Coord) :
    dist (wordDeriv w (v n) x) (wordDeriv w (v l) x) ≤
      C * ∑ a : FourWords, ‖approx (List.ofFn a.2 ++ w) n - approx (List.ofFn a.2 ++ w) l‖ := by
  let f := wordDeriv w (v n)
  let g := wordDeriv w (v l)
  have hf := smooth_word_support (v n) (hv n).1 w
  have hg := smooth_word_support (v l) (hv l).1 w
  have hS : tsupport (fun y => f y - g y) ⊆ K :=
    (tsupport_sub f g).trans (union_subset (hf.2.trans (hv n).2) (hg.2.trans (hv l).2))
  have he := hBound (fun y => f y - g y) (hf.1.sub hg.1)
    (hK.of_isClosed_subset (isClosed_tsupport _) hS) (hS.trans hKB) x
  have hNorm :
      measuredShortNorm μ (fun y => f y - g y) =
        ∑ a : FourWords, ‖approx (List.ofFn a.2 ++ w) n - approx (List.ofFn a.2 ++ w) l‖ := by
    refine Finset.sum_congr rfl fun a _ => ?_
    let w' := List.ofFn a.2 ++ w
    have ha := (hStrong w' (eligible_prefix_length hw a)).1
    rw [wordDeriv_sub f g hf.1 hg.1, show wordDeriv (List.ofFn a.2) f = wordDeriv w' (v n)
      from (wordDeriv_append _ _ _).symm, show wordDeriv (List.ofFn a.2) g = wordDeriv w' (v l)
      from (wordDeriv_append _ _ _).symm]
    apply norm_of_same_slot
    filter_upwards [Lp.coeFn_sub (approx w' n) (approx w' l), ha n, ha l] with y hs hn hl
    change (approx w' n - approx w' l) y = approx w' n y - approx w' l y at hs
    rw [hs, hn, hl]
  rw [hNorm] at he
  simpa only [dist_eq_norm] using he

private theorem sum_slot_errors_tendsto_zero {r : ℕ} {μ : Measure Coord}
    {m : ℕ} {v : ℕ → Coord → Fiber r} {jets : StoredSlots r μ}
    {approx : Word → ℕ → Lp (Fiber r) 2 μ}
    (hStrong : StrongPhysicalJets μ m v jets approx) (w : Word) (hw : w.length + 4 ≤ m) (C : ℝ) :
    Tendsto (fun n => C * ∑ a : FourWords, ‖approx (List.ofFn a.2 ++ w) n -
      jets (List.ofFn a.2 ++ w)‖) atTop (nhds 0) := by
  have h (a : FourWords) : Tendsto (fun n => ‖approx (List.ofFn a.2 ++ w) n -
      jets (List.ofFn a.2 ++ w)‖) atTop (nhds 0) := by
    simpa only [sub_self, norm_zero] using
      (((hStrong _ (eligible_prefix_length hw a)).2.sub
        (tendsto_const_nhds (x := jets (List.ofFn a.2 ++ w)))).norm)
  simpa only [Finset.sum_const_zero, mul_zero] using
    (tendsto_finsetSum Finset.univ (fun a _ => h a)).const_mul C

/-- Differences along the original approximating sequence are uniformly small. -/
private theorem each_eligible_slot_converges_uniformly {r : ℕ} {B K : Set Coord}
    (hK : IsCompact K) (hKB : K ⊆ B) {μ : Measure Coord} {C : ℝ} (hC : 0 < C)
    (hBound : ∀ f : Coord → Fiber r, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ B → ∀ x, ‖f x‖ ≤ C * measuredShortNorm μ f)
    {m : ℕ} {v : ℕ → Coord → Fiber r} {jets : StoredSlots r μ}
    {approx : Word → ℕ → Lp (Fiber r) 2 μ}
    (hv : ∀ n, ContDiff ℝ ∞ (v n) ∧ tsupport (v n) ⊆ K)
    (hStrong : StrongPhysicalJets μ m v jets approx) (w : Word) (hw : w.length + 4 ≤ m) :
    ∃ U : Coord → Fiber r, TendstoUniformly (fun n => wordDeriv w (v n)) U atTop := by
  let err (n : ℕ) := C * ∑ a : FourWords, ‖approx (List.ofFn a.2 ++ w) n -
    jets (List.ofFn a.2 ++ w)‖
  have hErr : Tendsto err atTop (nhds 0) := sum_slot_errors_tendsto_zero hStrong w hw C
  have hCauchy : UniformCauchySeqOn (fun n => wordDeriv w (v n)) atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hErr.eventually_lt_const (show 0 < ε/2 by positivity))
    refine ⟨N, fun n hn l hl x _ => ?_⟩
    have hTriangle :
        C * ∑ a : FourWords, ‖approx (List.ofFn a.2 ++ w) n - approx (List.ofFn a.2 ++ w) l‖ ≤
          err n + err l := by
      dsimp only [err]
      rw [← mul_add, ← Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ hC.le
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_sub_rev (approx (List.ofFn a.2 ++ w) l) (jets (List.ofFn a.2 ++ w)),
        ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact dist_triangle _ _ _
    exact (slot_dist_bound hK hKB hBound hv hStrong w hw n l x).trans_lt
      (hTriangle.trans_lt (by linarith [hN n hn, hN l hl]))
  have hPoint (x : Coord) :
      ∃ y : Fiber r, Tendsto (fun n => wordDeriv w (v n) x) atTop (nhds y) :=
    cauchySeq_tendsto_of_complete (hCauchy.cauchy_map (mem_univ x))
  choose U hU using hPoint
  exact ⟨U, tendstoUniformlyOn_univ.mp (hCauchy.tendstoUniformlyOn_of_tendsto (fun x _ => hU x))⟩

private theorem uniform_limit_keeps_slots {r : ℕ} {μ : Measure Coord} [IsFiniteMeasure μ]
    {K : Set Coord} (hK : IsClosed K) {f : ℕ → Coord → Fiber r} {U : Coord → Fiber r}
    (hf : ∀ n, Continuous (f n) ∧ tsupport (f n) ⊆ K) (hU : TendstoUniformly f U atTop)
    {j : Lp (Fiber r) 2 μ} {ap : ℕ → Lp (Fiber r) 2 μ}
    (hApp : ∀ n, (fun x => ap n x) =ᵐ[μ] f n)
    (hJ : Tendsto ap atTop (nhds j)) :
    Continuous U ∧ tsupport U ⊆ K ∧ (U =ᵐ[μ] fun x => j x) := by
  refine ⟨hU.continuous (Frequently.of_forall fun n => (hf n).1), ?_, ?_⟩
  · apply closure_minimal _ hK
    intro x hx
    by_contra h
    exact hx (tendsto_nhds_unique (hU.tendsto_at x)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
        (image_eq_zero_of_notMem_tsupport (fun hmem => h ((hf n).2 hmem))).symm)))
  · obtain ⟨s, hs, hsae⟩ := (tendstoInMeasure_of_tendsto_Lp hJ).exists_seq_tendsto_ae
    have hRead : ∀ᵐ x ∂μ, ∀ n, ap n x = f n x := ae_all_iff.mpr hApp
    filter_upwards [hsae, hRead] with x hx hr
    exact tendsto_nhds_unique ((hU.tendsto_at x).comp hs.tendsto_atTop)
      (hx.congr' (Eventually.of_forall fun n => hr (s n)))

private theorem uniform_limit_bound {r : ℕ} {μ : Measure Coord} {B K : Set Coord}
    (hK : IsCompact K) (hKB : K ⊆ B) {C : ℝ}
    (hBound : ∀ f : Coord → Fiber r, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ B → ∀ x, ‖f x‖ ≤ C * measuredShortNorm μ f)
    {m : ℕ} {v : ℕ → Coord → Fiber r} {jets : StoredSlots r μ}
    {approx : Word → ℕ → Lp (Fiber r) 2 μ}
    (hv : ∀ n, ContDiff ℝ ∞ (v n) ∧ tsupport (v n) ⊆ K)
    (hStrong : StrongPhysicalJets μ m v jets approx) (w : Word) (hw : w.length + 4 ≤ m)
    {U : Coord → Fiber r} (hU : TendstoUniformly (fun n => wordDeriv w (v n)) U atTop)
    (x : Coord) : ‖U x‖ ≤ C * ∑ a : FourWords, ‖jets (List.ofFn a.2 ++ w)‖ := by
  have hR : Tendsto (fun n => C * ∑ a : FourWords, ‖approx (List.ofFn a.2 ++ w) n‖)
      atTop (nhds (C * ∑ a : FourWords, ‖jets (List.ofFn a.2 ++ w)‖)) :=
    (tendsto_finsetSum Finset.univ (fun a _ => ((hStrong _ (eligible_prefix_length hw a)).2.norm))).const_mul C
  refine le_of_tendsto_of_tendsto (hU.tendsto_at x).norm hR (Eventually.of_forall fun n => ?_)
  have hn := smooth_word_support (v n) (hv n).1 w
  have hS := hn.2.trans (hv n).2
  have h := hBound (wordDeriv w (v n)) hn.1
    (hK.of_isClosed_subset (isClosed_tsupport _) hS) (hS.trans hKB) x
  have hNorm : measuredShortNorm μ (wordDeriv w (v n)) =
      ∑ a : FourWords, ‖approx (List.ofFn a.2 ++ w) n‖ := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← wordDeriv_append]
    exact norm_of_same_slot _ _ ((hStrong _ (eligible_prefix_length hw a)).1 n)
  rwa [hNorm] at h

theorem the_same_physical_end_jet_approximants_converge_uniformly_to_their_stored_values :
    OriginalCompactUniformContract := by
  intro r radius hRadius
  dsimp only
  intro hBox ρ _ hρ hPos
  let B := Metric.ball (0 : Coord) radius
  let μ := physical B ρ
  have hBB : B ⊆ haarBox := by
    intro x hx i
    exact Ioo_subset_Ioc_self (hBox (Metric.ball_subset_closedBall hx) i)
  obtain ⟨c, hc, hFinite, hLower⟩ := positive_density_on_closed_ball radius hRadius ρ hρ hPos
  let : IsFiniteMeasure μ := hFinite
  obtain ⟨C, hC, hBound⟩ := smooth_compact_estimate r Metric.isOpen_ball hBB μ c hc hLower
  refine ⟨C, hC, hBound, ?_⟩
  intro m K hK hKB v jets approx hv hStrong
  have hLimit (w : Word) : ∃ U : Coord → Fiber r, w.length + 4 ≤ m →
      TendstoUniformly (fun n => wordDeriv w (v n)) U atTop := by
    by_cases hw : w.length + 4 ≤ m
    · obtain ⟨U, hU⟩ := each_eligible_slot_converges_uniformly hK hKB hC hBound hv hStrong w hw
      exact ⟨U, fun _ => hU⟩
    · exact ⟨0, fun h => (hw h).elim⟩
  choose U hU using hLimit
  refine ⟨U, ?_, ?_⟩
  · intro w hw
    have hn (n : ℕ) : Continuous (wordDeriv w (v n)) ∧ tsupport (wordDeriv w (v n)) ⊆ K := by
      have h := smooth_word_support (v n) (hv n).1 w
      exact ⟨h.1.continuous, h.2.trans (hv n).2⟩
    obtain ⟨hCont, hS, hAE⟩ :=
      uniform_limit_keeps_slots hK.isClosed hn (hU w hw)
        (hStrong w (by omega)).1 (hStrong w (by omega)).2
    exact ⟨hCont, hS, hAE, hU w hw,
      uniform_limit_bound hK hKB hBound hv hStrong w hw (hU w hw)⟩
  · intro w hw
    exact uniform_directions_give_fderiv (fun n => wordDeriv w (v n)) (U w) (fun i => U (i :: w))
      (fun n => (smooth_word_support (v n) (hv n).1 w).1.differentiable (by simp))
      (hU w (by omega)) (fun i => hU (i :: w) (by simp only [List.length_cons]; omega))

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalEndJetsHaveTheirUniformLimits
