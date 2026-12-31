import KnotHolonomy.ProofExecution20261113.OriginalUnitBallScalarWeakCoreHasItsCompleteMeanZeroH1
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseHasActualGeneralW2pEstimate

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombDomainIsItsActualCompleteWeakJetGraph

private def recordBoundary (name : String) : Lean.Elab.Command.CommandElabM Unit := do
  let out ← IO.getStdout
  out.putStrLn ("B1096_BOUNDARY " ++ name)
  out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E := S4StereographicMetric.E4
private abbrev C := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev ball : Set E := Metric.ball 0 1
private abbrev μ : Measure E := (volume : Measure E).restrict ball
private abbrev b := S4StereographicMetric.basis
private abbrev V : ℝ := (μ univ).toReal
private abbrev L (ep : ℝ≥0∞) := Lp C ep μ
private abbrev Jet (ep : ℝ≥0∞) := L ep × ((Fin 4 → L ep) × (Fin 4 → Fin 4 → L ep))
private abbrev dir {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : E → D) (i : Fin 4) (x : E) := fderiv ℝ f x (b i)
private abbrev Test (ψ : E → ℝ) :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ ball
private abbrev Weak {ep : ℝ≥0∞} (u g : L ep) (i : Fin 4) :=
  ∀ ψ, Test ψ → (∫ x : E, ψ x • g x ∂μ) = -(∫ x : E, dir ψ i x • u x ∂μ)

private theorem ball_mass : 0 < V ∧ μ univ < (∞ : ℝ≥0∞) :=
  ⟨OriginalUnitBallScalarWeakCoreHasItsCompleteMeanZeroH1.the_original_unit_ball_smooth_core_has_its_complete_mean_zero_H1.1,
    OriginalUnitBallScalarWeakCoreHasItsCompleteMeanZeroH1.the_original_unit_ball_smooth_core_has_its_complete_mean_zero_H1.2.1⟩

local instance ball_finite : IsFiniteMeasure μ := ⟨ball_mass.2⟩

private theorem memLp_of_continuous {D : Type*} [NormedAddCommGroup D]
    {f : E → D} (hf : Continuous f) (q : ℝ≥0∞) : MemLp f q μ := by
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    ⟨0, by simp⟩ hf.norm.continuousOn
  apply (memLp_const (‖f z‖)).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hz (Metric.ball_subset_closedBall hx)

private theorem dir_smooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : E → D} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (dir f i) :=
  (hf.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiff_const

private abbrev testExponent (ep : ℝ≥0∞) := ENNReal.conjExponent ep

local instance test_conjugate (ep : ℝ≥0∞) [Fact (1 ≤ ep)] :
    ENNReal.HolderConjugate (testExponent ep) ep :=
  (ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ ep)).symm

local instance test_exponent_ge_one (ep : ℝ≥0∞) [Fact (1 ≤ ep)] :
    Fact (1 ≤ testExponent ep) :=
  ⟨ENNReal.HolderConjugate.one_le (testExponent ep) ep⟩

private def pairing (ep : ℝ≥0∞) [Fact (1 ≤ ep)] (φ : E → ℝ) (hφ : Continuous φ) :
    L ep →L[ℝ] C :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] C →L[ℝ] C).lpPairing
    μ (testExponent ep) ep ((memLp_of_continuous hφ (testExponent ep)).toLp φ)

private theorem pairing_read (ep : ℝ≥0∞) [Fact (1 ≤ ep)]
    (φ : E → ℝ) (hφ : Continuous φ) (u : L ep) :
    pairing ep φ hφ u = ∫ x : E, φ x • u x ∂μ := by
  unfold pairing
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous hφ (testExponent ep))] with x hx
  change ((memLp_of_continuous hφ (testExponent ep)).toLp φ) x • u x = φ x • u x
  rw [hx]

private def valueProjection (ep : ℝ≥0∞) [Fact (1 ≤ ep)] : Jet ep →L[ℝ] L ep :=
  ContinuousLinearMap.fst ℝ _ _

private def gradientProjection (ep : ℝ≥0∞) [Fact (1 ≤ ep)] (i : Fin 4) : Jet ep →L[ℝ] L ep :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private def hessianProjection (ep : ℝ≥0∞) [Fact (1 ≤ ep)] (i j : Fin 4) :
    Jet ep →L[ℝ] L ep :=
  let H : Jet ep →L[ℝ] (Fin 4 → Fin 4 → L ep) :=
    (ContinuousLinearMap.snd ℝ (Fin 4 → L ep) (Fin 4 → Fin 4 → L ep)).comp
      (ContinuousLinearMap.snd ℝ (L ep) ((Fin 4 → L ep) × (Fin 4 → Fin 4 → L ep)))
  let row : (Fin 4 → Fin 4 → L ep) →L[ℝ] (Fin 4 → L ep) := ContinuousLinearMap.proj i
  let col : (Fin 4 → L ep) →L[ℝ] L ep := ContinuousLinearMap.proj j
  col.comp (row.comp H)

private theorem valueProjection_read (ep : ℝ≥0∞) [Fact (1 ≤ ep)] (a : Jet ep) :
    valueProjection ep a = a.1 := rfl

private theorem gradientProjection_read (ep : ℝ≥0∞) [Fact (1 ≤ ep)] (i : Fin 4) (a : Jet ep) :
    gradientProjection ep i a = a.2.1 i := rfl

private theorem hessianProjection_read (ep : ℝ≥0∞) [Fact (1 ≤ ep)] (i j : Fin 4) (a : Jet ep) :
    hessianProjection ep i j a = a.2.2 i j := rfl

private def equation (ep : ℝ≥0∞) [Fact (1 ≤ ep)]
    (u g : Jet ep →L[ℝ] L ep) (i : Fin 4) (φ : {ψ : E → ℝ // Test ψ}) :
    Jet ep →L[ℝ] C :=
  (pairing ep φ.val φ.property.1.continuous).comp g +
    (pairing ep (dir φ.val i) (dir_smooth φ.property.1 i).continuous).comp u

private theorem equation_read (ep : ℝ≥0∞) [Fact (1 ≤ ep)]
    (u g : Jet ep →L[ℝ] L ep) (i : Fin 4) (φ : {ψ : E → ℝ // Test ψ}) (a : Jet ep) :
    equation ep u g i φ a = (∫ x : E, φ.val x • g a x ∂μ) +
      ∫ x : E, dir φ.val i x • u a x ∂μ := by
  simp only [equation, add_apply, ContinuousLinearMap.comp_apply, pairing_read]

private theorem equation_iff_weak (ep : ℝ≥0∞) [Fact (1 ≤ ep)]
    (u g : Jet ep →L[ℝ] L ep) (i : Fin 4) (a : Jet ep) :
    (∀ φ : {ψ : E → ℝ // Test ψ}, equation ep u g i φ a = 0) ↔ Weak (u a) (g a) i := by
  constructor
  · intro h ψ hψ
    exact eq_neg_of_add_eq_zero_left (by simpa only [equation_read] using h ⟨ψ, hψ⟩)
  · intro h φ
    rw [equation_read, h φ.val φ.property, neg_add_cancel]

private def closedKernel (ep : ℝ≥0∞) [Fact (1 ≤ ep)] (G : Jet ep →L[ℝ] C) :
    ClosedSubmodule ℝ (Jet ep) :=
  ⟨LinearMap.ker G.toLinearMap, G.isClosed_ker⟩

private def weakGraph (ep : ℝ≥0∞) [Fact (1 ≤ ep)] : ClosedSubmodule ℝ (Jet ep) :=
  (⨅ i : Fin 4, ⨅ φ : {ψ : E → ℝ // Test ψ},
    closedKernel ep (equation ep (valueProjection ep) (gradientProjection ep i) i φ)) ⊓
  (⨅ i : Fin 4, ⨅ j : Fin 4, ⨅ φ : {ψ : E → ℝ // Test ψ},
    closedKernel ep (equation ep (gradientProjection ep i) (hessianProjection ep i j) j φ))

private theorem weakGraph_read (ep : ℝ≥0∞) [Fact (1 ≤ ep)] (a : Jet ep) :
    a ∈ (weakGraph ep).toSubmodule ↔
      (∀ i : Fin 4, Weak a.1 (a.2.1 i) i) ∧ (∀ i j : Fin 4, Weak (a.2.1 i) (a.2.2 i j) j) := by
  change a ∈ weakGraph ep ↔ _
  simp only [weakGraph, ClosedSubmodule.mem_inf, ClosedSubmodule.mem_iInf]
  change
    ((∀ i, ∀ φ, equation ep (valueProjection ep) (gradientProjection ep i) i φ a = 0) ∧
      (∀ i j, ∀ φ, equation ep (gradientProjection ep i) (hessianProjection ep i j) j φ a = 0)) ↔ _
  simp only [equation_iff_weak, valueProjection_read, gradientProjection_read,
    hessianProjection_read]

run_cmd recordBoundary "ACTUAL_TEST_KERNELS_AND_CLOSED_GRAPH"

private theorem weak_output_unique (ep : ℝ≥0∞) [Fact (1 ≤ ep)]
    {u g h : L ep} {i : Fin 4} (hg : Weak u g i) (hh : Weak u h i) : g = h := by
  let w := g - h
  have hInt : Integrable (fun x : E => w x) μ :=
    (Lp.memLp w).integrable (Fact.out : 1 ≤ ep)
  have hZero (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφs : tsupport φ ⊆ ball) :
      (∫ x : E, φ x • w x ∂μ) = 0 := by
    have hTest : Test φ := ⟨hφ, hφc, hφs⟩
    calc
      _ = pairing ep φ hφ.continuous w := (pairing_read ep φ hφ.continuous w).symm
      _ = pairing ep φ hφ.continuous g - pairing ep φ hφ.continuous h :=
        map_sub _ _ _
      _ = 0 := by simp only [pairing_read, hg φ hTest, hh φ hTest, sub_self]
  have hAe := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hInt.integrableOn.locallyIntegrableOn hZero
  have hw : w = 0 := by
    apply Lp.ext
    filter_upwards [hAe, ae_restrict_mem Metric.isOpen_ball.measurableSet,
      Lp.coeFn_zero C ep μ] with x hx hb hz
    exact (hx hb).trans hz.symm
  exact sub_eq_zero.mp hw

private theorem weakGraph_value_injective (ep : ℝ≥0∞) [Fact (1 ≤ ep)] :
    Function.Injective (fun a : (weakGraph ep).toSubmodule => a.val.1) := by
  intro a a' he
  change a.val.1 = a'.val.1 at he
  have hA := (weakGraph_read ep a.val).mp a.property
  have hA' := (weakGraph_read ep a'.val).mp a'.property
  have hFirst (i : Fin 4) : a.val.2.1 i = a'.val.2.1 i := by
    have h := hA.1 i
    rw [he] at h
    exact weak_output_unique ep h (hA'.1 i)
  have hSecond (i j : Fin 4) : a.val.2.2 i j = a'.val.2.2 i j := by
    have h := hA.2 i j
    rw [hFirst i] at h
    exact weak_output_unique ep h (hA'.2 i j)
  exact Subtype.ext (Prod.ext he (Prod.ext (funext hFirst) (funext fun i => funext (hSecond i))))

private theorem jet_norm {D : Type*} [NormedAddCommGroup D]
    (a : D × ((Fin 4 → D) × (Fin 4 → Fin 4 → D))) :
    let N := ‖a.1‖ + (∑ i : Fin 4, ‖a.2.1 i‖) + ∑ i : Fin 4, ∑ j : Fin 4, ‖a.2.2 i j‖
    ‖a‖ ≤ N ∧ N ≤ 21 * ‖a‖ := by
  intro N
  have hFirst (i : Fin 4) : ‖a.2.1 i‖ ≤ ‖a‖ :=
    (norm_le_pi_norm a.2.1 i).trans ((norm_fst_le a.2).trans (norm_snd_le a))
  have hSecond (i j : Fin 4) : ‖a.2.2 i j‖ ≤ ‖a‖ :=
    (norm_le_pi_norm (a.2.2 i) j).trans ((norm_le_pi_norm a.2.2 i).trans
      ((norm_snd_le a.2).trans (norm_snd_le a)))
  have hN₁ : 0 ≤ (∑ i : Fin 4, ‖a.2.1 i‖) :=
    Finset.sum_nonneg (fun i _ => norm_nonneg (a.2.1 i))
  have hN₂ : 0 ≤ (∑ i : Fin 4, ∑ j : Fin 4, ‖a.2.2 i j‖) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => norm_nonneg (a.2.2 i j)))
  have hN : 0 ≤ N := add_nonneg (add_nonneg (norm_nonneg _) hN₁) hN₂
  have hValueN : ‖a.1‖ ≤ N :=
    (le_add_of_nonneg_right hN₁).trans (le_add_of_nonneg_right hN₂)
  have hFirstN : (∑ i : Fin 4, ‖a.2.1 i‖) ≤ N :=
    (le_add_of_nonneg_left (norm_nonneg a.1)).trans (le_add_of_nonneg_right hN₂)
  have hSecondN : (∑ i : Fin 4, ∑ j : Fin 4, ‖a.2.2 i j‖) ≤ N :=
    le_add_of_nonneg_left (add_nonneg (norm_nonneg _) hN₁)
  constructor
  · change max ‖a.1‖ (max ‖a.2.1‖ ‖a.2.2‖) ≤ N
    refine max_le hValueN (max_le ?_ ?_)
    · apply (pi_norm_le_iff_of_nonneg hN).mpr
      intro i
      calc
        ‖a.2.1 i‖ ≤ ∑ k : Fin 4, ‖a.2.1 k‖ :=
          Finset.single_le_sum (fun k _ => norm_nonneg (a.2.1 k)) (Finset.mem_univ i)
        _ ≤ N := hFirstN
    · apply (pi_norm_le_iff_of_nonneg hN).mpr
      intro i
      apply (pi_norm_le_iff_of_nonneg hN).mpr
      intro j
      calc
        ‖a.2.2 i j‖ ≤ ∑ l : Fin 4, ‖a.2.2 i l‖ :=
          Finset.single_le_sum (fun l _ => norm_nonneg (a.2.2 i l)) (Finset.mem_univ j)
        _ ≤ ∑ k : Fin 4, ∑ l : Fin 4, ‖a.2.2 k l‖ :=
          Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => norm_nonneg (a.2.2 k l)))
            (Finset.mem_univ i)
        _ ≤ N := hSecondN
  · have four (t : ℝ) : (∑ _ : Fin 4, t) = 4 * t := by simp [nsmul_eq_mul]
    have hSum₁ : (∑ i : Fin 4, ‖a.2.1 i‖) ≤ 4 * ‖a‖ := by
      calc
        _ ≤ ∑ _ : Fin 4, ‖a‖ := Finset.sum_le_sum (fun i _ => hFirst i)
        _ = _ := four _
    have hSum₂ : (∑ i : Fin 4, ∑ j : Fin 4, ‖a.2.2 i j‖) ≤ 16 * ‖a‖ := by
      calc
        _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, ‖a‖ :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hSecond i j))
        _ = _ := by simp only [four]; ring
    calc
      N ≤ ‖a‖ + 4 * ‖a‖ + 16 * ‖a‖ :=
        add_le_add (add_le_add (norm_fst_le a) hSum₁) hSum₂
      _ = 21 * ‖a‖ := by ring

run_cmd recordBoundary "ACTUAL_JET_NORM_AND_VALUE_INJECTIVITY"

private theorem smooth_integration_by_parts (f : E → C) (hf : ContDiff ℝ ∞ f)
    (ψ : E → ℝ) (hψ : Test ψ) (i : Fin 4) :
    (∫ x : E, ψ x • dir f i x ∂μ) = -(∫ x : E, dir ψ i x • f x ∂μ) := by
  have hDψ : ContDiff ℝ ∞ (dir ψ i) := dir_smooth hψ.1 i
  have hDf : ContDiff ℝ ∞ (dir f i) := dir_smooth hf i
  have hDc : HasCompactSupport (dir ψ i) := hψ.2.1.fderiv_apply ℝ (b i)
  have hDsupport : tsupport (dir ψ i) ⊆ ball :=
    (tsupport_fderiv_apply_subset ℝ (b i)).trans hψ.2.2
  have hA : Integrable (fun x : E => dir ψ i x • f x) (volume : Measure E) :=
    (hDψ.continuous.smul hf.continuous).integrable_of_hasCompactSupport hDc.smul_right
  have hB : Integrable (fun x : E => ψ x • dir f i x) (volume : Measure E) :=
    (hψ.1.continuous.smul hDf.continuous).integrable_of_hasCompactSupport hψ.2.1.smul_right
  have hC : Integrable (fun x : E => ψ x • f x) (volume : Measure E) :=
    (hψ.1.continuous.smul hf.continuous).integrable_of_hasCompactSupport hψ.2.1.smul_right
  have hParts : (∫ x : E, ψ x • dir f i x ∂(volume : Measure E)) =
      -(∫ x : E, dir ψ i x • f x ∂(volume : Measure E)) :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (𝕜 := ℝ) (E := E) (G := C) (μ := (volume : Measure E)) (f := ψ) (g := f) (v := b i)
      hA hB hC (fun x _ => hψ.1.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)
  have hL : (∫ x : E, ψ x • dir f i x ∂μ) =
      ∫ x : E, ψ x • dir f i x ∂(volume : Measure E) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hψ.2.2 hs)), zero_smul]
  have hR : (∫ x : E, dir ψ i x • f x ∂μ) =
      ∫ x : E, dir ψ i x • f x ∂(volume : Measure E) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hDsupport hs)), zero_smul]
  rw [hL, hR]
  exact hParts

private theorem weak_of_smooth_read (ep : ℝ≥0∞) [Fact (1 ≤ ep)]
    (f : E → C) (hf : ContDiff ℝ ∞ f) (i : Fin 4) (u g : L ep)
    (hu : (fun x : E => u x) =ᵐ[μ] f) (hg : (fun x : E => g x) =ᵐ[μ] dir f i) :
    Weak u g i := by
  intro ψ hψ
  have hL : (∫ x : E, ψ x • g x ∂μ) = ∫ x : E, ψ x • dir f i x ∂μ :=
    integral_congr_ae (hg.mono fun x hx => congrArg (ψ x • ·) hx)
  have hR : (∫ x : E, dir ψ i x • u x ∂μ) = ∫ x : E, dir ψ i x • f x ∂μ :=
    integral_congr_ae (hu.mono fun x hx => congrArg (dir ψ i x • ·) hx)
  rw [hL, hR]
  exact smooth_integration_by_parts f hf ψ hψ i

private theorem smooth_jet_mem (ep : ℝ≥0∞) [Fact (1 ≤ ep)] (f : E → C)
    (hf : ContDiff ℝ ∞ f) :
    ∃ a : (weakGraph ep).toSubmodule,
      (fun x : E => a.val.1 x) =ᵐ[μ] f ∧
      (∀ i : Fin 4, (fun x : E => a.val.2.1 i x) =ᵐ[μ] dir f i) ∧
      (∀ i j : Fin 4, (fun x : E => a.val.2.2 i j x) =ᵐ[μ] dir (dir f i) j) := by
  let h₀ := memLp_of_continuous hf.continuous ep
  let h₁ (i : Fin 4) := memLp_of_continuous (dir_smooth hf i).continuous ep
  let h₂ (i j : Fin 4) := memLp_of_continuous (dir_smooth (dir_smooth hf i) j).continuous ep
  let a : Jet ep := (h₀.toLp f, (fun i => (h₁ i).toLp (dir f i),
    fun i j => (h₂ i j).toLp (dir (dir f i) j)))
  have hRead₀ : (fun x : E => a.1 x) =ᵐ[μ] f := MemLp.coeFn_toLp h₀
  have hRead₁ (i : Fin 4) : (fun x : E => a.2.1 i x) =ᵐ[μ] dir f i :=
    MemLp.coeFn_toLp (h₁ i)
  have hRead₂ (i j : Fin 4) : (fun x : E => a.2.2 i j x) =ᵐ[μ] dir (dir f i) j :=
    MemLp.coeFn_toLp (h₂ i j)
  have ha : a ∈ (weakGraph ep).toSubmodule := (weakGraph_read ep a).mpr
    ⟨fun i => weak_of_smooth_read ep f hf i _ _ hRead₀ (hRead₁ i),
      fun i j => weak_of_smooth_read ep _ (dir_smooth hf i) j _ _ (hRead₁ i) (hRead₂ i j)⟩
  exact ⟨⟨a, ha⟩, hRead₀, hRead₁, hRead₂⟩

run_cmd recordBoundary "EXACT_SMOOTH_FIRST_AND_SECOND_JETS"

set_option linter.style.haveILetI false in
private theorem original_average_and_laplacian (ep : ℝ≥0∞) [Fact (1 ≤ ep)] :
    let W := (weakGraph ep).toSubmodule
    ∃ (avg : W →L[ℝ] C) (lap : W →L[ℝ] L ep),
      (∀ a : W, avg a = V⁻¹ • (∫ x : E, a.val.1 x ∂μ)) ∧
      (∀ a : W, lap a = ∑ i : Fin 4, a.val.2.2 i i) ∧
      let W₀ := LinearMap.ker avg.toLinearMap
      IsClosed (W₀ : Set W) ∧ CompleteSpace W₀ ∧
      (∀ a : W, a ∈ W₀ ↔ (∫ x : E, a.val.1 x ∂μ) = 0) := by
  intro W
  have hW : IsClosed (W : Set (Jet ep)) := (weakGraph ep).isClosed
  letI : CompleteSpace W := hW.isComplete.completeSpace_coe
  let avg : W →L[ℝ] C := V⁻¹ •
    ((pairing ep (fun _ : E => 1) continuous_const).comp (valueProjection ep)).comp W.subtypeL
  let lap : W →L[ℝ] L ep := ∑ i : Fin 4, (hessianProjection ep i i).comp W.subtypeL
  have hAvg (a : W) : avg a = V⁻¹ • (∫ x : E, a.val.1 x ∂μ) := by
    change V⁻¹ • pairing ep (fun _ : E => 1) continuous_const a.val.1 = _
    rw [pairing_read]
    simp only [one_smul]
  have hLap (a : W) : lap a = ∑ i : Fin 4, a.val.2.2 i i := by
    simp only [lap, sum_apply, ContinuousLinearMap.comp_apply,
      hessianProjection_read, Submodule.subtypeL_apply]
  refine ⟨avg, lap, hAvg, hLap, ?_⟩
  intro W₀
  have hClosed : IsClosed (W₀ : Set W) := avg.isClosed_ker
  refine ⟨hClosed, hClosed.isComplete.completeSpace_coe, ?_⟩
  intro a
  change avg a = 0 ↔ _
  rw [hAvg]
  constructor
  · intro ha
    exact (smul_eq_zero.mp ha).resolve_left (inv_ne_zero ball_mass.1.ne')
  · intro ha
    rw [ha, smul_zero]

run_cmd recordBoundary "ACTUAL_VOLUME_NORMALIZED_AVERAGE_AND_LAPLACIAN"

set_option linter.style.haveILetI false in
theorem same_original_mean_zero_adjoint_W2p_is_the_complete_weak_jet_domain :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let b := S4StereographicMetric.basis;
  let C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let V := (μ Set.univ).toReal;
  ∀ (p : ℝ) (hp₂ : 2 < p),
    let ep := ENNReal.ofReal p;
    letI : Fact (1 ≤ ep) := ⟨by
      have h : (1 : ℝ) ≤ p := by linarith
      simpa [ep] using ENNReal.ofReal_le_ofReal h⟩;
    let U := Lp C₀ ep μ;
    let A := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U));
    let Test := fun ψ : E4 → ℝ => ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ B;
    let Weak := fun (f g : U) (i : Fin 4) => ∀ ψ, Test ψ →
      (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ);
    let N := fun a : A => ‖a.1‖ + (∑ i : Fin 4, ‖a.2.1 i‖) +
      ∑ i : Fin 4, ∑ j : Fin 4, ‖a.2.2 i j‖;
    0 < V ∧
    ∃ W : Submodule ℝ A,
      (W : Set A) = {a | (∀ i : Fin 4, Weak a.1 (a.2.1 i) i) ∧
        (∀ i j : Fin 4, Weak (a.2.1 i) (a.2.2 i j) j)} ∧
      IsClosed (W : Set A) ∧ CompleteSpace W ∧
      Function.Injective (fun a : W => a.val.1) ∧
      (∀ a : W, ‖a‖ ≤ N a.val ∧ N a.val ≤ 21 * ‖a‖) ∧
      (∀ f : E4 → C₀, ContDiff ℝ ∞ f →
        ∃ a : W,
          (fun x : E4 => a.val.1 x) =ᵐ[μ] f ∧
          (∀ i : Fin 4, (fun x : E4 => a.val.2.1 i x) =ᵐ[μ]
            (fun x => fderiv ℝ f x (b i))) ∧
          (∀ i j : Fin 4, (fun x : E4 => a.val.2.2 i j x) =ᵐ[μ]
            (fun x => fderiv ℝ (fun q => fderiv ℝ f q (b i)) x (b j)))) ∧
      ∃ (avg : W →L[ℝ] C₀) (lap : W →L[ℝ] U),
        (∀ a : W, avg a = V⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) ∧
        (∀ a : W, lap a = ∑ i : Fin 4, a.val.2.2 i i) ∧
        let W₀ := LinearMap.ker avg.toLinearMap;
        IsClosed (W₀ : Set W) ∧ CompleteSpace W₀ ∧
        (∀ a : W, a ∈ W₀ ↔ (∫ x : E4, a.val.1 x ∂μ) = 0)
:= by
  intro E4 B μ b C₀ d V p hp₂
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    have h : (1 : ℝ) ≤ p := by linarith
    simpa using ENNReal.ofReal_le_ofReal h⟩
  intro ep U A Test Weak N
  let W := (weakGraph ep).toSubmodule
  have hClosed : IsClosed (W : Set A) := (weakGraph ep).isClosed
  refine ⟨ball_mass.1, W, ?_, hClosed, hClosed.isComplete.completeSpace_coe,
    weakGraph_value_injective ep, ?_, smooth_jet_mem ep, original_average_and_laplacian ep⟩
  · ext a
    exact weakGraph_read ep a
  · intro a
    exact jet_norm a.val

run_cmd recordBoundary "EXACT_ORIGINAL_ADJOINT_WEAK_DOMAIN_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombDomainIsItsActualCompleteWeakJetGraph
