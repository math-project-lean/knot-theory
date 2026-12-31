import KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmAtlasFoundation

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1167:{stage}:NOT_PASS {← IO.monoMsNow}"
  out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

section Transfer

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable {C : Type u} [NormedAddCommGroup C]

private theorem norm_smul_measure (f : B → C) (ν : Measure B) {mass : ℝ} (hm : 0 < mass) :
    (eLpNorm f 2 (ENNReal.ofReal mass • ν)).toReal =
      Real.sqrt mass * (eLpNorm f 2 ν).toReal := by
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hm).ne', smul_eq_mul,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hm.le, Real.sqrt_eq_rpow]
  norm_num

private theorem memLp_smul_measure_iff (f : B → C) (ν : Measure B) {mass : ℝ} (hm : 0 < mass) :
    MemLp f 2 (ENNReal.ofReal mass • ν) ↔ MemLp f 2 ν := by
  have hne : ENNReal.ofReal mass ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  constructor
  · intro hf
    simpa only [smul_smul, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_smul] using
      hf.smul_measure (ENNReal.inv_ne_top.mpr hne)
  · intro hf
    exact hf.smul_measure ENNReal.ofReal_ne_top

variable [NormedSpace ℝ C]

private theorem chart_l2 (μ : Measure A) (ν : Measure B) (p : A → B) (q : B → A)
    (U : Set A) (hU : MeasurableSet U) (hp : MeasurableEmbedding p) {mass : ℝ} (hm : 0 < mass)
    (hmap : MeasurePreserving p (μ.restrict U) (ENNReal.ofReal mass • ν))
    (hLeft : LeftInverse q p) (hRight : ∀ᵐ x ∂ν, p (q x) = x ∧ q x ∈ U) :
    ∃ (read : Lp C 2 μ →L[ℝ] Lp C 2 ν) (ret : Lp C 2 ν →L[ℝ] Lp C 2 μ),
      (∀ f : Lp C 2 μ, (fun x : B => read f x) =ᵐ[ν] fun x => f (q x)) ∧
      (∀ g : Lp C 2 ν, (fun z : A => ret g z) =ᵐ[μ] U.indicator (fun z => g (p z))) ∧
      (∀ g : Lp C 2 ν, ‖ret g‖ = Real.sqrt mass * ‖g‖) ∧
      (∀ f : Lp C 2 μ, ‖read f‖ ≤ (Real.sqrt mass)⁻¹ * ‖f‖) ∧
      read.comp ret = ContinuousLinearMap.id ℝ (Lp C 2 ν) ∧
      (∀ f : Lp C 2 μ, (fun z : A => ret (read f) z) =ᵐ[μ] U.indicator (fun z => f z)) := by
  classical
  have hn : ENNReal.ofReal mass ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hback {P : A → Prop} (h : ∀ᵐ z ∂μ, P z) : ∀ᵐ x ∂ν, P (q x) := by
    have h' : ∀ᵐ z ∂μ.restrict U, P (q (p z)) :=
      (ae_restrict_of_ae (s := U) h).mono fun z hz => (hLeft z).symm ▸ hz
    have h'' : ∀ᵐ x ∂Measure.map p (μ.restrict U), P (q x) := hp.ae_map_iff.mpr h'
    rwa [hmap.map_eq, Measure.ae_ennreal_smul_measure_eq hn] at h''
  have hforward {P : B → Prop} (h : ∀ᵐ x ∂ν, P x) : ∀ᵐ z ∂μ.restrict U, P (p z) := by
    apply hp.ae_map_iff.mp
    rwa [hmap.map_eq, Measure.ae_ennreal_smul_measure_eq hn]
  have hMem (f : B → C) : MemLp f 2 ν ↔ MemLp (f ∘ p) 2 (μ.restrict U) := by
    rw [← memLp_smul_measure_iff f ν hm, ← hmap.map_eq]
    exact hp.memLp_map_measure_iff
  have hNorm (f : B → C) : (eLpNorm (f ∘ p) 2 (μ.restrict U)).toReal =
      Real.sqrt mass * (eLpNorm f 2 ν).toReal := by
    rw [← hp.eLpNorm_map_measure, hmap.map_eq, norm_smul_measure f ν hm]
  have hcomp (f : A → C) : (f ∘ q) ∘ p = f := by
    funext z
    exact congrArg f (hLeft z)
  have hFR (f : Lp C 2 μ) : MemLp (f ∘ q) 2 ν := by
    apply (hMem _).2
    rw [hcomp]
    exact (Lp.memLp f).restrict U
  have hFT (g : Lp C 2 ν) : MemLp (U.indicator (g ∘ p)) 2 μ :=
    (memLp_indicator_iff_restrict hU).2 ((hMem _).1 (Lp.memLp g))
  let R (f : Lp C 2 μ) : Lp C 2 ν := (hFR f).toLp (f ∘ q)
  let T (g : Lp C 2 ν) : Lp C 2 μ := (hFT g).toLp (U.indicator (g ∘ p))
  have hR (f : Lp C 2 μ) : (fun x : B => R f x) =ᵐ[ν] fun x => f (q x) := (hFR f).coeFn_toLp
  have hT (g : Lp C 2 ν) : (fun z : A => T g z) =ᵐ[μ] U.indicator (fun z => g (p z)) := (hFT g).coeFn_toLp
  let readL : Lp C 2 μ →ₗ[ℝ] Lp C 2 ν :=
    { toFun := R
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hR (f + g), hR f, hR g,
          hback (Lp.coeFn_add f g), Lp.coeFn_add (R f) (R g)] with x hx hf hg ha ht
        change (f + g) (q x) = f (q x) + g (q x) at ha
        change (R f + R g) x = R f x + R g x at ht
        exact hx.trans (ha.trans ((congrArg₂ (· + ·) hf hg).symm.trans ht.symm))
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hR (c • f), hR f,
          hback (Lp.coeFn_smul c f), Lp.coeFn_smul c (R f)] with x hx hf ha ht
        change (c • f) (q x) = c • f (q x) at ha
        change (c • R f) x = c • R f x at ht
        exact hx.trans (ha.trans ((congrArg (c • ·) hf).symm.trans ht.symm)) }
  have hrestrict {P : A → Prop} (h : ∀ᵐ z ∂μ.restrict U, P z) : ∀ᵐ z ∂μ, z ∈ U → P z :=
    (ae_restrict_iff' hU).mp h
  let retL : Lp C 2 ν →ₗ[ℝ] Lp C 2 μ :=
    { toFun := T
      map_add' := by
        intro g k
        apply Lp.ext
        filter_upwards [hT (g + k), hT g, hT k,
          hrestrict (hforward (Lp.coeFn_add g k)), Lp.coeFn_add (T g) (T k)] with z hz hg hk ha ht
        change (T g + T k) z = T g z + T k z at ht
        by_cases h : z ∈ U
        · rw [indicator_of_mem h] at hz hg hk
          exact hz.trans ((ha h).trans ((congrArg₂ (· + ·) hg hk).symm.trans ht.symm))
        · rw [indicator_of_notMem h] at hz hg hk
          rw [hz, ht, hg, hk, add_zero]
      map_smul' := by
        intro c g
        apply Lp.ext
        filter_upwards [hT (c • g), hT g,
          hrestrict (hforward (Lp.coeFn_smul c g)), Lp.coeFn_smul c (T g)] with z hz hg ha ht
        change (c • T g) z = c • T g z at ht
        change T (c • g) z = (c • T g) z
        by_cases h : z ∈ U
        · rw [indicator_of_mem h] at hz hg
          exact hz.trans ((ha h).trans ((congrArg (c • ·) hg).symm.trans ht.symm))
        · rw [indicator_of_notMem h] at hz hg
          rw [hz, ht, hg, smul_zero] }
  have hTnorm (g : Lp C 2 ν) : ‖T g‖ = Real.sqrt mass * ‖g‖ := by
    change ‖(hFT g).toLp (U.indicator (g ∘ p))‖ = _
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hU, hNorm, Lp.norm_def]
  have hRnorm (f : Lp C 2 μ) : ‖R f‖ ≤ (Real.sqrt mass)⁻¹ * ‖f‖ := by
    have hS : 0 < Real.sqrt mass := Real.sqrt_pos.2 hm
    rw [← div_eq_inv_mul, le_div_iff₀ hS, mul_comm]
    change Real.sqrt mass * ‖(hFR f).toLp (f ∘ q)‖ ≤ _
    rw [Lp.norm_toLp, ← hNorm, hcomp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  let read := readL.mkContinuous (Real.sqrt mass)⁻¹ hRnorm
  let ret := retL.mkContinuous (Real.sqrt mass) (fun g => (hTnorm g).le)
  refine ⟨read, ret, hR, hT, hTnorm, hRnorm, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro g
    apply Lp.ext
    change (fun x : B => R (T g) x) =ᵐ[ν] fun x => g x
    filter_upwards [hR (T g), hback (hT g), hRight] with x hr ht hx
    rw [hr, ht, indicator_of_mem hx.2, hx.1]
  · intro f
    change (fun z : A => T (R f) z) =ᵐ[μ] U.indicator (fun z => f z)
    filter_upwards [hT (R f), hrestrict (hforward (hR f))] with z ht hr
    by_cases h : z ∈ U
    · rw [ht, indicator_of_mem h, indicator_of_mem h, hr h, hLeft z]
    · rw [ht, indicator_of_notMem h, indicator_of_notMem h]

end Transfer

run_cmd recordBoundary "EXACT_MEASURED_READ_RETURN_AND_NORMS"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
theorem the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return :
∀ (C : Type u) [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C],
  let E := EuclideanSpace ℝ (Fin 4);
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let A := UnitAddTorus (Fin 4);
  let mu := (volume : Measure A);
  let physRead := fun z : A => (WithLp.toLp 2
    ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let box : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi};
  let tor := fun (x : E) (i : Fin 4) => ((x.ofLp i / (2 * Real.pi) : ℝ) : UnitAddCircle);
  ∀ (x0 : E) (L : E ≃L[ℝ] E),
    let coord := fun x : E => x0 + L x;
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
    0 < jac →
    Measure.map coord (volume : Measure E) = ENNReal.ofReal (jac⁻¹) • volume →
    let chart := coord ∘ physRead;
    let chartInv := fun x : E => tor (L.symm (x - x0));
    let mass := ((2 * Real.pi)^4)⁻¹ * jac⁻¹;
    ∀ Q : Set E, IsCompact Q → Q ⊆ coord '' box →
      let U := chart ⁻¹' Q;
      let muQ := (volume : Measure E).restrict Q;
      let H := Lp C 2 mu;
      let K := Lp C 2 muQ;
      MeasurableEmbedding chart ∧
      MeasurePreserving chart (mu.restrict U) (ENNReal.ofReal mass • muQ) ∧
      (∀ z : A, chartInv (chart z) = z) ∧ (∀ x ∈ Q, chart (chartInv x) = x) ∧
      ∃ (read : H →L[ℝ] K) (ret : K →L[ℝ] H),
        (∀ f : H, (fun x : E => read f x) =ᵐ[muQ] fun x => f (chartInv x)) ∧
        (∀ g : K, (fun z : A => ret g z) =ᵐ[mu] U.indicator (fun z => g (chart z))) ∧
        (∀ g : K, ‖ret g‖ = Real.sqrt mass * ‖g‖) ∧
        (∀ f : H, ‖read f‖ ≤ (Real.sqrt mass)⁻¹ * ‖f‖) ∧
        read.comp ret = ContinuousLinearMap.id ℝ K ∧
        (∀ f : H, (fun z : A => ret (read f) z) =ᵐ[mu] U.indicator (fun z => f z)) := by
  classical
  intro C iC nC cC E A mu physRead box tor x0 L coord jac hjac hvol chart chartInv mass Q hQ hQbox U muQ H K
  have hBase := FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure
  obtain ⟨hPhysEmb, hPhysMap, hPhysLeft, hPhysRight, _, _⟩ := hBase
  let e : E ≃ₜ E := L.toHomeomorph.trans (Homeomorph.addLeft x0)
  have hCoord : MeasurableEmbedding coord := e.toMeasurableEquiv.measurableEmbedding
  have hChart : MeasurableEmbedding chart := hCoord.comp hPhysEmb
  have hQm : MeasurableSet Q := hQ.isClosed.measurableSet
  have hU : MeasurableSet U := hChart.measurable hQm
  have hpre : coord ⁻¹' Q ⊆ box := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hQbox hx
    rwa [← hCoord.injective heq]
  let m0 : ℝ := ((2 * Real.pi)^4)⁻¹
  have hm0 : 0 < m0 := inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)
  have hm : 0 < mass := mul_pos hm0 (inv_pos.mpr hjac)
  have hCoordRestrict : (Measure.map coord ((volume : Measure E).restrict box)).restrict Q =
      ENNReal.ofReal (jac⁻¹) • muQ := by
    rw [hCoord.restrict_map, Measure.restrict_restrict_of_subset hpre, ← hCoord.restrict_map,
      hvol, Measure.restrict_smul]
  have hChartMap : MeasurePreserving chart (mu.restrict U) (ENNReal.ofReal mass • muQ) := by
    refine ⟨hChart.measurable, ?_⟩
    have he : Measure.map physRead mu = ENNReal.ofReal m0 • (volume : Measure E).restrict box :=
      hPhysMap.map_eq
    calc
      Measure.map chart (mu.restrict U) = (Measure.map chart mu).restrict Q :=
        (hChart.restrict_map mu Q).symm
      _ = (Measure.map coord (Measure.map physRead mu)).restrict Q := by
        rw [Measure.map_map hCoord.measurable hPhysEmb.measurable]
      _ = ENNReal.ofReal m0 • (Measure.map coord ((volume : Measure E).restrict box)).restrict Q := by
        rw [he, Measure.map_smul _ hCoord.measurable.aemeasurable, Measure.restrict_smul]
      _ = _ := by
        rw [hCoordRestrict, smul_smul]
        exact congrArg (· • muQ) (ENNReal.ofReal_mul hm0.le).symm
  have hLeft (z : A) : chartInv (chart z) = z := by
    change tor (L.symm ((x0 + L (physRead z)) - x0)) = z
    rw [add_sub_cancel_left, L.symm_apply_apply]
    exact (hPhysLeft z).2
  have hInvCoord (x : E) : coord (L.symm (x - x0)) = x := by
    change x0 + L (L.symm (x - x0)) = x
    rw [L.apply_symm_apply, add_comm, sub_add_cancel]
  have hRight (x : E) (hx : x ∈ Q) : chart (chartInv x) = x := by
    have hxb : L.symm (x - x0) ∈ box := by
      apply hpre
      change coord (L.symm (x - x0)) ∈ Q
      rwa [hInvCoord]
    have hPhys : physRead (tor (L.symm (x - x0))) = L.symm (x - x0) := hPhysRight _ hxb
    exact (congrArg coord hPhys).trans (hInvCoord x)
  have hRightAE : ∀ᵐ x ∂muQ, chart (chartInv x) = x ∧ chartInv x ∈ U := by
    filter_upwards [ae_restrict_mem hQm (μ := (volume : Measure E))] with x hx
    refine ⟨hRight x hx, ?_⟩
    change chart (chartInv x) ∈ Q
    rwa [hRight x hx]
  run_tac liftM (recordBoundary "SAME_PHYSICAL_HAAR_RESTRICTION_AND_INVERSE")
  exact ⟨hChart, hChartMap, hLeft, hRight, chart_l2 (C := C) mu muQ chart chartInv U hU hChart
    hm hChartMap hLeft hRightAE⟩

run_cmd recordBoundary "SAME_AFFINE_HAAR_CHART_READS_AND_RETURNS"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2
