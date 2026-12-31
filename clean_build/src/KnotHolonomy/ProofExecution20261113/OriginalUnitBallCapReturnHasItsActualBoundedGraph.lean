import KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapReturnCarriesItsActualLpValues
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapReturnsItsActualCovariantSlots

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapReturnHasItsActualBoundedGraph

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 V)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (Cap)
open OriginalUnitBallCapHasItsActualPaddedReturn (physicalCap)
open OriginalUnitBallCapReturnCarriesItsActualLpValues (actualCapVolume flatInnerVolume)
open OriginalUnitBallCapReturnsItsActualCovariantSlots
  (outwardCoeff ballDirection returnValue returnJet)

def ballVolume : Measure E4 := (volume : Measure E4).restrict (Metric.ball (0 : E4) 1)

def ExpectedActualReturnCoefficientsBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (cap : Cap) (x : E4), x ∈ physicalCap cap →
    ∀ i m k : Fin 4, |outwardCoeff cap i m x| ≤ C ∧
      |fderiv ℝ (outwardCoeff cap i m) x (ballDirection k)| ≤ C

def ExpectedActualBoundedReturnGraph : Prop :=
  ∀ (cap : Cap) (p : ℝ≥0∞) [Fact (1 ≤ p)], (p = 2 ∨ p = 3) →
    let A := Lp V p (volume : Measure E)
    let U := Lp V p ballVolume
    let G := (Fin 4 → A) × (Fin 4 → Fin 4 → A)
    let H := (Fin 4 → U) × (Fin 4 → Fin 4 → U)
    ∃ P : G →L[ℝ] H,
      (∀ (z : G) (a : Fin 4 → E → V) (J : Fin 4 → Fin 4 → E → V),
        (∀ i, (fun x : E => z.1 i x) =ᵐ[flatInnerVolume] a i) →
        (∀ j i, (fun x : E => z.2 j i x) =ᵐ[flatInnerVolume] J j i) →
        (∀ i, (fun x : E4 => (P z).1 i x) =ᵐ[ballVolume] returnValue cap a i) ∧
        (∀ k i, (fun x : E4 => (P z).2 k i x) =ᵐ[ballVolume] returnJet cap a J k i)) ∧
      ∀ (z : G) (zₙ : ℕ → G), Tendsto zₙ atTop (𝓝 z) →
        Tendsto (fun n => P (zₙ n)) atTop (𝓝 (P z))

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E3)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (radial)
open OriginalUnitBallCapHasItsActualPaddedReturn (uncollar)
open OriginalUnitBallCapReturnsItsActualCovariantSlots (flatComponent)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

private def flatRead (m : Fin 4) : E →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ E3)
    (fun k : Fin 3 => (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) k).comp
      (ContinuousLinearMap.snd ℝ ℝ E3)) m

private theorem flat_read_apply (m : Fin 4) (v : E) : flatRead m v = flatComponent m v := by
  refine Fin.cases ?_ (fun _ => ?_) m <;> rfl

private abbrev punctured : Set E4 := ({0} : Set E4)ᶜ

private theorem punctured_open : IsOpen punctured := isClosed_singleton.isOpen_compl

private theorem uncollar_smooth (i : Fin 4) : ContDiffOn ℝ ∞ (uncollar i) punctured := by
  intro x hx
  have h₀ : x ≠ 0 := hx
  have hNorm : ContDiffAt ℝ ∞ (fun x : E4 => ‖x‖) x := contDiffAt_norm ℝ h₀
  have hRadial : ContDiffAt ℝ ∞ radial x :=
    (hNorm.inv (norm_ne_zero_iff.mpr h₀)).smul contDiffAt_id
  have hProj : ContDiff ℝ ∞
      (fun v : E4 => (WithLp.toLp 2 (fun k : Fin 3 => v (i.succAbove k)) : E3)) := by
    apply contDiff_piLp'
    intro k
    exact contDiff_piLp_apply 2
  exact ((contDiffAt_const.sub hNorm).prodMk
    (hProj.contDiffAt.comp x hRadial)).contDiffWithinAt

private theorem coeff_smooth (cap : Cap) (i m : Fin 4) :
    ContDiffOn ℝ ∞ (outwardCoeff cap i m) punctured := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (uncollar cap.1)) punctured :=
    (uncollar_smooth cap.1).fderiv_of_isOpen punctured_open (by simp)
  have hEval : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (uncollar cap.1) x (ballDirection i)) punctured :=
    hD.clm_apply contDiffOn_const
  have h := (flatRead m).contDiff.comp_contDiffOn hEval
  unfold outwardCoeff
  simpa only [Function.comp_def, flat_read_apply] using h

private theorem deriv_coeff_smooth (cap : Cap) (k i m : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ (outwardCoeff cap i m) x (ballDirection k)) punctured :=
  ((coeff_smooth cap i m).fderiv_of_isOpen punctured_open (by simp)).clm_apply contDiffOn_const

private def shell : Set E4 := {x : E4 | ‖x‖ ∈ Icc (1 / 2 : ℝ) (3 / 2)}

private theorem shell_compact : IsCompact shell := by
  have hClosed : IsClosed shell := isClosed_Icc.preimage continuous_norm
  refine (isCompact_closedBall (0 : E4) (3 / 2)).of_isClosed_subset hClosed ?_
  intro x hx
  simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2

private theorem shell_punctured : shell ⊆ punctured := by
  intro x hx
  change x ≠ 0
  intro hh
  have h := hx.1
  rw [hh, norm_zero] at h
  norm_num at h

private theorem physical_shell (cap : Cap) : physicalCap cap ⊆ shell := by
  intro x hx
  have h := abs_lt.mp hx.1
  exact ⟨by linarith only [h.2], by linarith only [h.1]⟩

theorem the_actual_cap_return_coefficients_have_one_common_bound :
    ExpectedActualReturnCoefficientsBound := by
  let reads : E4 → (Cap × Fin 4 × Fin 4 × Fin 4) → ℝ × ℝ := fun x a =>
    (outwardCoeff a.1 a.2.1 a.2.2.1 x,
      fderiv ℝ (outwardCoeff a.1 a.2.1 a.2.2.1) x (ballDirection a.2.2.2))
  have hCont : ContinuousOn reads shell := by
    apply continuousOn_pi.2
    intro a
    exact ((coeff_smooth a.1 a.2.1 a.2.2.1).continuousOn.mono shell_punctured).prodMk
      ((deriv_coeff_smooth a.1 a.2.2.2 a.2.1 a.2.2.1).continuousOn.mono shell_punctured)
  obtain ⟨B, hB⟩ := shell_compact.exists_bound_of_continuousOn hCont
  let C := max B 0 + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (le_max_right B 0) zero_lt_one
  have hBC : B ≤ C := (le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, hC, ?_⟩
  intro cap x hx i m k
  have h := (norm_le_pi_norm (reads x) (cap, i, m, k)).trans (hB x (physical_shell cap hx))
  change ‖(outwardCoeff cap i m x, fderiv ℝ (outwardCoeff cap i m) x (ballDirection k))‖ ≤ B at h
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at h
  exact ⟨h.1.trans hBC, h.2.trans hBC⟩

private theorem mul_lp {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}
    (c : X → ℝ) (C : ℝ) (hm : AEStronglyMeasurable c μ) (hb : ∀ᵐ x ∂μ, ‖c x‖ ≤ C) :
    ∃ M : Lp Y p μ →L[ℝ] Lp Y p μ,
      ∀ f, (fun x : X => M f x) =ᵐ[μ] fun x => c x • f x := by
  let oneTop : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  let cInfty : MemLp c (⊤ : ℝ≥0∞) μ := memLp_top_of_bound hm C hb
  let B : ℝ →L[ℝ] Y →L[ℝ] Y := ContinuousLinearMap.lsmul ℝ ℝ
  let M := (B.holderL μ (⊤ : ℝ≥0∞) p p) (cInfty.toLp c)
  refine ⟨M, ?_⟩
  intro f
  have hLp : (fun x : X => M f x) =ᵐ[μ]
      fun x => B (cInfty.toLp c x) (f x) := B.coeFn_holder (cInfty.toLp c) f
  exact hLp.trans <| cInfty.coeFn_toLp.mono fun x hx => congrArg (fun r : ℝ => r • f x) hx

private theorem indicator_read_congr {X Y : Type*} [MeasurableSpace X]
    [Zero Y] {ν : Measure X} {s : Set X} (hs : MeasurableSet s)
    {f g : X → Y} (h : f =ᵐ[ν.restrict s] g) : s.indicator f =ᵐ[ν] s.indicator g := by
  have hr : ∀ᵐ x ∂ν, x ∈ s → f x = g x := (ae_restrict_iff' hs).mp h
  filter_upwards [hr] with x hx
  by_cases hx' : x ∈ s
  · simpa only [indicator_of_mem hx'] using hx hx'
  · simp only [indicator_of_notMem hx']

private theorem exists_zero_extension {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure X}
    {s : Set X} (hs : MeasurableSet s) :
    ∃ Z : Lp Y p (ν.restrict s) →L[ℝ] Lp Y p ν,
      (∀ f, ‖Z f‖ = ‖f‖) ∧ ∀ f, (fun x : X => Z f x) =ᵐ[ν] s.indicator (fun x => f x) := by
  let M (f : Lp Y p (ν.restrict s)) : MemLp (s.indicator (fun x => f x)) p ν :=
    (memLp_indicator_iff_restrict hs).2 (Lp.memLp f)
  let extend := fun f : Lp Y p (ν.restrict s) => (M f).toLp _
  have hRead (f : Lp Y p (ν.restrict s)) :
      (fun x : X => extend f x) =ᵐ[ν] s.indicator (fun x => f x) := (M f).coeFn_toLp
  let L : Lp Y p (ν.restrict s) →ₗ[ℝ] Lp Y p ν := {
    toFun := extend
    map_add' := by
      intro f g
      apply Lp.ext
      have hInner : ∀ᵐ x ∂ν, x ∈ s → (f + g) x = f x + g x :=
        (ae_restrict_iff' hs).mp (Lp.coeFn_add f g)
      filter_upwards [hRead (f + g), Lp.coeFn_add (extend f) (extend g),
        hRead f, hRead g, hInner] with x hfg hout hf hg hx
      by_cases hx' : x ∈ s
      · simp only [hfg, hout, Pi.add_apply, hf, hg, indicator_of_mem hx', hx hx']
      · simp only [hfg, hout, Pi.add_apply, hf, hg, indicator_of_notMem hx', add_zero]
    map_smul' := by
      intro r f
      apply Lp.ext
      have hInner : ∀ᵐ x ∂ν, x ∈ s → (r • f) x = r • f x :=
        (ae_restrict_iff' hs).mp (Lp.coeFn_smul r f)
      filter_upwards [hRead (r • f), Lp.coeFn_smul r (extend f), hRead f, hInner]
        with x hrf hout hf hx
      change extend (r • f) x = (r • extend f) x
      by_cases hx' : x ∈ s
      · simp only [hrf, hout, Pi.smul_apply, hf, indicator_of_mem hx', hx hx']
      · simp only [hrf, hout, Pi.smul_apply, hf, indicator_of_notMem hx', smul_zero] }
  have hNorm (f : Lp Y p (ν.restrict s)) : ‖L f‖ = ‖f‖ := by
    change ‖(M f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg ENNReal.toReal
      (eLpNorm_indicator_eq_eLpNorm_restrict (p := p) (μ := ν) (f := fun x : X => f x) hs)
  exact ⟨L.mkContinuous 1 (fun f => by rw [hNorm, one_mul]), hNorm, hRead⟩

private theorem sum_read {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}
    (J : Fin 4 → Lp Y p μ) (f : Fin 4 → X → Y)
    (h : ∀ i, (fun x : X => J i x) =ᵐ[μ] f i) :
    (fun x : X => (∑ i : Fin 4, J i) x) =ᵐ[μ] fun x => ∑ i : Fin 4, f i x := by
  apply (Lp.coeFn_fun_finsetSum Finset.univ J).trans
  exact (ae_all_iff.mpr h).mono fun x hx => Finset.sum_congr rfl (fun i _ => hx i)

private theorem add_read {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}
    {f g : Lp Y p μ} {a b : X → Y} (hf : (fun x : X => f x) =ᵐ[μ] a)
    (hg : (fun x : X => g x) =ᵐ[μ] b) :
    (fun x : X => (f + g) x) =ᵐ[μ] fun x => a x + b x := by
  filter_upwards [Lp.coeFn_add f g, hf, hg] with x hx hfa hgb
  exact hx.trans (congrArg₂ (· + ·) hfa hgb)

private theorem smul_read {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}
    {M : Lp Y p μ →L[ℝ] Lp Y p μ} {c : X → ℝ}
    (hc : ∀ f, (fun x : X => M f x) =ᵐ[μ] fun x => c x • f x)
    {f : Lp Y p μ} {g : X → Y} (h : (fun x : X => f x) =ᵐ[μ] g) :
    (fun x : X => M f x) =ᵐ[μ] fun x => c x • g x :=
  (hc f).trans (h.mono fun x hx => congrArg (fun v : Y => c x • v) hx)

theorem the_same_cap_return_is_bounded_on_the_actual_whole_ball_graph :
    ExpectedActualBoundedReturnGraph := by
  classical
  intro cap p _ hp
  dsimp only
  let μ := ballVolume.restrict (physicalCap cap)
  let A := Lp V p (volume : Measure E)
  let U := Lp V p ballVolume
  let W := Lp V p μ
  let G := (Fin 4 → A) × (Fin 4 → Fin 4 → A)
  let H := (Fin 4 → U) × (Fin 4 → Fin 4 → U)
  have hS : MeasurableSet (physicalCap cap) :=
    (OriginalUnitBallCapHasItsActualPaddedReturn.the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction cap).1.measurableSet
  have hμ : μ = actualCapVolume cap := by
    unfold μ ballVolume actualCapVolume
    rw [Measure.restrict_restrict hS]
  let Pull (ν : Measure E4) : Prop :=
    (∀ {f g : E → V}, f =ᵐ[flatInnerVolume] g →
      (fun x => f (uncollar cap.1 x)) =ᵐ[ν] fun x => g (uncollar cap.1 x)) ∧
    ∃ T : A →L[ℝ] Lp V p ν,
      ∀ f, (fun x : E4 => T f x) =ᵐ[ν] fun x => f (uncollar cap.1 x)
  have hPull : Pull (actualCapVolume cap) := by
    obtain ⟨hAE, T, hT, _, _⟩ :=
      OriginalUnitBallCapReturnCarriesItsActualLpValues.the_same_cap_return_carries_its_actual_lp_values cap p hp
    exact ⟨hAE, T, hT⟩
  have hSup : Pull μ := (congrArg Pull hμ).mpr hPull
  obtain ⟨hAE, T, hT⟩ := hSup
  obtain ⟨Z, _hZNorm, hZ⟩ := exists_zero_extension (Y := V) (p := p) (ν := ballVolume) hS
  obtain ⟨C, _, hC⟩ := the_actual_cap_return_coefficients_have_one_common_bound
  have hFull : ∀ᵐ x ∂μ, x ∈ physicalCap cap := self_mem_ae_restrict hS
  have hSP : physicalCap cap ⊆ punctured := (physical_shell cap).trans shell_punctured
  have hMul (i m : Fin 4) : ∃ M : W →L[ℝ] W,
      ∀ f, (fun x : E4 => M f x) =ᵐ[μ] fun x => outwardCoeff cap i m x • f x := by
    refine mul_lp _ C (((coeff_smooth cap i m).continuousOn.mono hSP).aestronglyMeasurable hS) ?_
    filter_upwards [hFull] with x hx
    rw [Real.norm_eq_abs]
    exact (hC cap x hx i m 0).1
  have hDer (k i m : Fin 4) : ∃ N : W →L[ℝ] W,
      ∀ f, (fun x : E4 => N f x) =ᵐ[μ]
        fun x => fderiv ℝ (outwardCoeff cap i m) x (ballDirection k) • f x := by
    refine mul_lp _ C (((deriv_coeff_smooth cap k i m).continuousOn.mono hSP).aestronglyMeasurable hS) ?_
    filter_upwards [hFull] with x hx
    rw [Real.norm_eq_abs]
    exact (hC cap x hx i m k).2
  choose M hM using hMul
  choose N hN using hDer
  let valueProj (m : Fin 4) : G →L[ℝ] A :=
    (ContinuousLinearMap.proj m : (Fin 4 → A) →L[ℝ] A).comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → A) (Fin 4 → Fin 4 → A))
  let jetProj (l m : Fin 4) : G →L[ℝ] A :=
    (ContinuousLinearMap.proj m : (Fin 4 → A) →L[ℝ] A).comp
      ((ContinuousLinearMap.proj l : (Fin 4 → Fin 4 → A) →L[ℝ] (Fin 4 → A)).comp
        (ContinuousLinearMap.snd ℝ (Fin 4 → A) (Fin 4 → Fin 4 → A)))
  let value (i : Fin 4) : G →L[ℝ] W :=
    ∑ m : Fin 4, (M i m).comp (T.comp (valueProj m))
  let jet (k i : Fin 4) : G →L[ℝ] W :=
    ∑ m : Fin 4, ((N k i m).comp (T.comp (valueProj m)) +
      (M i m).comp (∑ l : Fin 4, (M k l).comp (T.comp (jetProj l m))))
  let P : G →L[ℝ] H :=
    (ContinuousLinearMap.pi fun i => Z.comp (value i)).prod
      (ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun i => Z.comp (jet k i))
  refine ⟨P, ?_, fun z zₙ hz => (P.continuous.tendsto z).comp hz⟩
  intro z a J ha hJ
  have hValueProj (m : Fin 4) : valueProj m z = z.1 m := rfl
  have hJetProj (l m : Fin 4) : jetProj l m z = z.2 l m := rfl
  let R := uncollar cap.1
  have hTa (m : Fin 4) : (fun x : E4 => T (z.1 m) x) =ᵐ[μ] fun x => a m (R x) :=
    (hT (z.1 m)).trans (hAE (ha m))
  have hTJ (l m : Fin 4) : (fun x : E4 => T (z.2 l m) x) =ᵐ[μ] fun x => J l m (R x) :=
    (hT (z.2 l m)).trans (hAE (hJ l m))
  have hValues (i : Fin 4) : (fun x : E4 => value i z x) =ᵐ[μ]
      fun x => ∑ m : Fin 4, outwardCoeff cap i m x • a m (R x) := by
    have h := sum_read (fun m => M i m (T (z.1 m)))
      (fun m x => outwardCoeff cap i m x • a m (R x))
      (fun m => smul_read (hM i m) (hTa m))
    have hEval : value i z = ∑ m : Fin 4, M i m (T (z.1 m)) := by
      simp only [value, sum_apply, ContinuousLinearMap.comp_apply]
      exact Finset.sum_congr rfl (fun m _ => congrArg (fun u : A => M i m (T u)) (hValueProj m))
    rw [hEval]
    exact h
  have hJets (k i : Fin 4) : (fun x : E4 => jet k i z x) =ᵐ[μ] fun x => ∑ m : Fin 4,
      (fderiv ℝ (outwardCoeff cap i m) x (ballDirection k) • a m (R x) +
        outwardCoeff cap i m x • (∑ l : Fin 4, outwardCoeff cap k l x • J l m (R x))) := by
    have hInner (m : Fin 4) := sum_read (fun l => M k l (T (z.2 l m)))
      (fun l x => outwardCoeff cap k l x • J l m (R x))
      (fun l => smul_read (hM k l) (hTJ l m))
    have h := sum_read
      (fun m => N k i m (T (z.1 m)) + M i m (∑ l, M k l (T (z.2 l m))))
      (fun m x => fderiv ℝ (outwardCoeff cap i m) x (ballDirection k) • a m (R x) +
        outwardCoeff cap i m x • (∑ l : Fin 4, outwardCoeff cap k l x • J l m (R x)))
      (fun m => add_read (smul_read (hN k i m) (hTa m)) (smul_read (hM i m) (hInner m)))
    have hEval : jet k i z = ∑ m : Fin 4,
        (N k i m (T (z.1 m)) + M i m (∑ l, M k l (T (z.2 l m)))) := by
      simp only [jet, sum_apply, add_apply, ContinuousLinearMap.comp_apply]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      apply congrArg₂ (· + ·)
      · exact congrArg (fun u : A => N k i m (T u)) (hValueProj m)
      · apply congrArg (M i m)
        exact Finset.sum_congr rfl (fun l _ => congrArg (fun u : A => M k l (T u)) (hJetProj l m))
    rw [hEval]
    exact h
  constructor
  · intro i
    change (fun x : E4 => Z (value i z) x) =ᵐ[ballVolume] returnValue cap a i
    refine (hZ (value i z)).trans ((indicator_read_congr hS (hValues i)).trans ?_)
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ physicalCap cap
      · simp only [indicator_of_mem hx, returnValue, ite_eq_left hx, R]
      · simp only [indicator_of_notMem hx, returnValue, ite_eq_right hx]
  · intro k i
    change (fun x : E4 => Z (jet k i z) x) =ᵐ[ballVolume] returnJet cap a J k i
    refine (hZ (jet k i z)).trans ((indicator_read_congr hS (hJets k i)).trans ?_)
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ physicalCap cap
      · simp only [indicator_of_mem hx, returnJet, ite_eq_left hx, R]
      · simp only [indicator_of_notMem hx, returnJet, ite_eq_right hx]

#print axioms the_actual_cap_return_coefficients_have_one_common_bound
#print axioms the_same_cap_return_is_bounded_on_the_actual_whole_ball_graph

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapReturnHasItsActualBoundedGraph
