import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention KnotHolonomy.Dots.Development SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection FlatCorrespondence SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge FixedConeFamilyBridge KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113 ChernSimonsFunctional SourceMarkedFamilyAlignment SourceGenericRealTimeInverse Task0606TimeConvolution ContinuousLinearMap
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace ENNReal BigOperators Topology Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTwoActualEndsHaveTheirRightCompactCutoffGraphDefects
universe v

private theorem bounded_scalar_multiplier_lp
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (φ : ℝ → ℝ) (hφ : Measurable φ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ t, |φ t| ≤ M) :
    ∃ R : Lp E 2 μ →L[ℝ] Lp E 2 μ, ‖R‖ ≤ M ∧
      ∀ u : Lp E 2 μ, (fun t : ℝ => R u t) =ᵐ[μ] fun t => φ t • u t := by
  have hm (u : Lp E 2 μ) : MemLp (fun t => φ t • u t) 2 μ :=
    (Lp.memLp u).of_le_mul
      (hφ.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
      (Eventually.of_forall fun t => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))
  let m : Lp E 2 μ → Lp E 2 μ := fun u => (hm u).toLp _
  have hv (u : Lp E 2 μ) : (fun t => m u t) =ᵐ[μ] fun t => φ t • u t := (hm u).coeFn_toLp
  let q : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ := {
    toFun := m
    map_add' := by
      intro u w
      apply Lp.ext
      filter_upwards [hv (u + w), hv u, hv w, Lp.coeFn_add u w,
        Lp.coeFn_add (m u) (m w)] with t h1 h2 h3 h4 h5
      change m (u + w) t = (m u + m w) t
      simp only [Pi.add_apply] at h4 h5
      rw [h1, h5, h4, smul_add, h2, h3]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [hv (c • u), hv u, Lp.coeFn_smul c u,
        Lp.coeFn_smul c (m u)] with t h1 h2 h3 h4
      change m (c • u) t = (c • m u) t
      simp only [Pi.smul_apply] at h3 h4
      rw [h1, h4, h3, h2, smul_smul, smul_smul, mul_comm (φ t) c] }
  have hnorm (u : Lp E 2 μ) : ‖q u‖ ≤ M * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv u] with t ht
    rw [show q u t = m u t from rfl, ht, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)
  exact ⟨q.mkContinuous M hnorm, q.mkContinuous_norm_le hM hnorm, hv⟩

private theorem half_cylinder_restriction_and_zero_extension
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ (res : TimeL2 E →L[ℝ] Lp E 2 ((volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ))))
      (ext : Lp E 2 ((volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ))) →L[ℝ] TimeL2 E),
      (∀ u : TimeL2 E, (fun t : ℝ => res u t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ))]
        fun t => u t) ∧
      (∀ u : Lp E 2 ((volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ))),
        (fun t : ℝ => ext u t) =ᵐ[volume] (Set.Ioi (1 : ℝ)).indicator (fun t => u t)) ∧
      res.comp ext = ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ)))) := by
  let S : Set ℝ := Set.Ioi (1 : ℝ)
  have hs : MeasurableSet S := isOpen_Ioi.measurableSet
  let μHalf := (volume : Measure ℝ).restrict S
  let L := TimeL2 E
  let Half := Lp E 2 μHalf
  have hr (u : L) : MemLp (fun t => u t) 2 μHalf :=
    (Lp.memLp u).mono_measure Measure.restrict_le_self
  let rmap : L → Half := fun u => (hr u).toLp _
  have hrv (u : L) : (fun t => rmap u t) =ᵐ[μHalf] fun t => u t := (hr u).coeFn_toLp
  let rq : L →ₗ[ℝ] Half := {
    toFun := rmap
    map_add' := by
      intro u w
      apply Lp.ext
      filter_upwards [hrv (u + w), hrv u, hrv w, (Lp.coeFn_add u w).restrict,
        Lp.coeFn_add (rmap u) (rmap w)] with t h1 h2 h3 h4 h5
      change rmap (u + w) t = (rmap u + rmap w) t
      exact h1.trans (h4.trans ((congrArg₂ (· + ·) h2 h3).symm.trans h5.symm))
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [hrv (c • u), hrv u, (Lp.coeFn_smul c u).restrict,
        Lp.coeFn_smul c (rmap u)] with t h1 h2 h3 h4
      change rmap (c • u) t = (c • rmap u) t
      exact h1.trans (h3.trans ((congrArg (c • ·) h2).symm.trans h4.symm)) }
  have hrn (u : L) : ‖rq u‖ ≤ 1 * ‖u‖ := by
    change ‖(hr u).toLp _‖ ≤ 1 * ‖u‖
    rw [Lp.norm_toLp, one_mul, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  let res : L →L[ℝ] Half := rq.mkContinuous 1 hrn
  have hz (u : Half) : MemLp (S.indicator (fun t => u t)) 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict hs).mpr (Lp.memLp u)
  let zmap : Half → L := fun u => (hz u).toLp _
  have hzv (u : Half) : (fun t => zmap u t) =ᵐ[volume] S.indicator (fun t => u t) :=
    (hz u).coeFn_toLp
  let zq : Half →ₗ[ℝ] L := {
    toFun := zmap
    map_add' := by
      intro u w
      apply Lp.ext
      have ha := (ae_restrict_iff' hs).mp (Lp.coeFn_add u w)
      filter_upwards [hzv (u + w), hzv u, hzv w, ha,
        Lp.coeFn_add (zmap u) (zmap w)] with t h1 h2 h3 h4 h5
      change zmap (u + w) t = (zmap u + zmap w) t
      rw [h1, h5]
      change S.indicator (fun t => (u + w) t) t = zmap u t + zmap w t
      rw [h2, h3]
      by_cases hh : t ∈ S
      · simpa only [Set.indicator_of_mem hh, Pi.add_apply] using h4 hh
      · simp only [Set.indicator_of_notMem hh, add_zero]
    map_smul' := by
      intro c u
      apply Lp.ext
      have ha := (ae_restrict_iff' hs).mp (Lp.coeFn_smul c u)
      filter_upwards [hzv (c • u), hzv u, ha,
        Lp.coeFn_smul c (zmap u)] with t h1 h2 h3 h4
      change zmap (c • u) t = (c • zmap u) t
      rw [h1, h4]
      change S.indicator (fun t => (c • u) t) t = c • zmap u t
      rw [h2]
      by_cases hh : t ∈ S
      · simpa only [Set.indicator_of_mem hh, Pi.smul_apply] using h3 hh
      · simp only [Set.indicator_of_notMem hh, smul_zero] }
  have hzn (u : Half) : ‖zq u‖ ≤ 1 * ‖u‖ := by
    change ‖(hz u).toLp _‖ ≤ 1 * ‖u‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs, one_mul]
    exact le_rfl
  let ext : Half →L[ℝ] L := zq.mkContinuous 1 hzn
  refine ⟨res, ext, hrv, hzv, ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [hrv (ext u), ae_restrict_of_ae (hzv u), ae_restrict_mem hs] with t hr' hz' ht
  change rmap (ext u) t = u t
  rw [hr']
  change zmap u t = u t
  rw [hz', Set.indicator_of_mem ht]

private theorem right_cutoff_defects_from_cylinder_slot
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sig : ℝ)
    (X : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E × TimeL2 E))
    (P : X →L[ℝ] TimeL2 E) (R : TimeL2 E →L[ℝ] X)
    (hPR : P.comp R = ContinuousLinearMap.id ℝ (TimeL2 E))
    (hcut : ∀ (χ₀ : ℝ → ℝ), ContDiff ℝ ∞ χ₀ → (∀ r, |χ₀ r| ≤ 1) →
      HasCompactSupport (deriv χ₀) →
      ∃ (Xχ₀ : X →L[ℝ] X) (Mχ₀ : TimeL2 E →L[ℝ] TimeL2 E) (Cχ₀ : X →L[ℝ] TimeL2 E),
        (∀ f : TimeL2 E, (fun r : ℝ => Mχ₀ f r) =ᵐ[volume] fun r => χ₀ r • f r) ∧
        (∀ v : X, let u := (v : TimeL2 E × TimeL2 E × TimeL2 E); let w := (Xχ₀ v : TimeL2 E × TimeL2 E × TimeL2 E)
          (fun r : ℝ => w.1 r) =ᵐ[volume] (fun r => χ₀ r • u.1 r) ∧
          (fun r : ℝ => w.2.1 r) =ᵐ[volume]
            (fun r => χ₀ r • u.2.1 r + deriv χ₀ r • u.1 r) ∧
          (fun r : ℝ => w.2.2 r) =ᵐ[volume] (fun r => χ₀ r • u.2.2 r)) ∧
        (∀ v : X, (fun r : ℝ => Cχ₀ v r) =ᵐ[volume]
          fun r => (sig * deriv χ₀ r) • (v : TimeL2 E × TimeL2 E × TimeL2 E).1 r) ∧
        P.comp Xχ₀ = Mχ₀.comp P + Cχ₀ ∧
        IsCompactOperator (Cχ₀ : X → TimeL2 E)) :
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ Set.Ioi 1 →
      let Half := Lp E 2 ((volume : Measure ℝ).restrict (Set.Ioi 1));
      let dχ := fun t : ℝ => deriv χ t;
      let rangeχ := tsupport χ;
      ∃ (res : TimeL2 E →L[ℝ] Half) (ext : Half →L[ℝ] TimeL2 E)
        (Mhalf : Half →L[ℝ] Half) (MX : X →L[ℝ] X) (ML Cχ : TimeL2 E →L[ℝ] TimeL2 E)
        (Dχ : X →L[ℝ] TimeL2 E),
        (∀ u : TimeL2 E, (fun t : ℝ => res u t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 1)] fun t => u t) ∧
        (∀ u : Half, (fun t : ℝ => ext u t) =ᵐ[volume] (Set.Ioi 1).indicator (fun t => u t)) ∧
        res.comp ext = ContinuousLinearMap.id ℝ Half ∧
        (∀ u : Half, (fun t : ℝ => Mhalf u t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 1)]
          fun t => χ t • u t) ∧
        (∀ u : TimeL2 E, (fun t : ℝ => ML u t) =ᵐ[volume] fun t => χ t • u t) ∧
        (∀ u : TimeL2 E, (fun t : ℝ => Cχ u t) =ᵐ[volume] fun t => (sig * dχ t) • u t) ∧
        (∀ v : X, let w := (MX v : TimeL2 E × TimeL2 E × TimeL2 E); let u := (v : TimeL2 E × TimeL2 E × TimeL2 E);
          w.1 = ML u.1 ∧ w.2.2 = ML u.2.2 ∧
          ((fun t : ℝ => w.2.1 t) =ᵐ[volume] fun t => χ t • u.2.1 t + dχ t • u.1 t)) ∧
        (∀ v : X, let w := (MX v : TimeL2 E × TimeL2 E × TimeL2 E);
          ∀ᵐ t : ℝ ∂volume, t ∉ rangeχ → w.1 t = 0 ∧ w.2.1 t = 0 ∧ w.2.2 t = 0) ∧
        let J := (ContinuousLinearMap.fst ℝ (TimeL2 E) (TimeL2 E × TimeL2 E)).comp X.toSubmodule.subtypeL;
        Dχ = P.comp MX - ML.comp P ∧ Dχ = Cχ.comp J ∧ IsCompactOperator (Dχ : X → TimeL2 E) ∧
        ML.comp ext = ext.comp Mhalf ∧
        let Rphysical := MX.comp (R.comp ext);
        let err := res.comp (Dχ.comp (R.comp ext));
        res.comp (P.comp Rphysical) = Mhalf + err ∧ IsCompactOperator (err : Half → Half) ∧
        ∀ (Yphysical : Type v) [NormedAddCommGroup Yphysical] [NormedSpace ℝ Yphysical]
          (physical : Half ≃L[ℝ] Yphysical),
          let pL := physical.toContinuousLinearMap;
          let pR := physical.symm.toContinuousLinearMap;
          let errPhysical := pL.comp (err.comp pR);
          pL.comp ((res.comp (P.comp Rphysical)).comp pR) =
            pL.comp (Mhalf.comp pR) + errPhysical ∧
          IsCompactOperator (errPhysical : Yphysical → Yphysical) := by
  intro χ hχ hcχ _hχsupp
  dsimp only
  let L := TimeL2 E
  let Half := Lp E 2 ((volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ)))
  let dχ : ℝ → ℝ := fun t => deriv χ t
  let rangeχ : Set ℝ := tsupport χ
  rcases half_cylinder_restriction_and_zero_extension E with ⟨res, ext, hRes, hExt, hResExt⟩
  rcases hcχ.exists_bound_of_continuous hχ.continuous with ⟨B, hB⟩
  let M : ℝ := max B 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hMne : M ≠ 0 := hMpos.ne'
  have hχB (t : ℝ) : |χ t| ≤ M := by
    simpa only [Real.norm_eq_abs] using (hB t).trans (le_max_left B 1)
  let χ₀ : ℝ → ℝ := fun t => M⁻¹ * χ t
  have hχ₀_cd : ContDiff ℝ ∞ χ₀ := contDiff_const.mul hχ
  have hχ₀_le (t : ℝ) : |χ₀ t| ≤ 1 := by
    simp only [χ₀, abs_mul, abs_inv, abs_of_pos hMpos]
    exact (mul_le_mul_of_nonneg_left (hχB t) (inv_nonneg.mpr hMpos.le)).trans_eq
      (inv_mul_cancel₀ hMne)
  have hχ₀_deriv (t : ℝ) : deriv χ₀ t = M⁻¹ * dχ t :=
    deriv_const_mul M⁻¹ (hχ.differentiable (by simp) t)
  have hχ₀_dcs : HasCompactSupport (deriv χ₀) := by
    have hfun : deriv χ₀ = fun t => M⁻¹ * dχ t := funext hχ₀_deriv
    rw [hfun]
    exact hcχ.deriv.mul_left
  rcases hcut χ₀ hχ₀_cd hχ₀_le hχ₀_dcs with
    ⟨Xχ₀, Mχ₀, Cχ₀, hMχ₀, hXχ₀, hCχ₀, hcomm₀, hcomp₀⟩
  rcases bounded_scalar_multiplier_lp E
    ((volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ))) χ hχ.continuous.measurable M hMpos.le hχB
    with ⟨Mhalf, _hMhalf_norm, hMhalf⟩
  have hsd_cont : Continuous (fun t : ℝ => sig * dχ t) :=
    continuous_const.mul (hχ.continuous_deriv (by simp))
  have hsd_cs : HasCompactSupport (fun t : ℝ => sig * dχ t) := hcχ.deriv.mul_left
  rcases hsd_cs.exists_bound_of_continuous hsd_cont with ⟨Bd, hBd⟩
  rcases bounded_scalar_multiplier_lp E (volume : Measure ℝ)
    (fun t => sig * dχ t) hsd_cont.measurable (max Bd 0) (le_max_right Bd 0)
    (fun t => by simpa only [Real.norm_eq_abs] using (hBd t).trans (le_max_left Bd 0))
    with ⟨Cχ, _hCχ_norm, hCχ⟩
  let MX : X →L[ℝ] X := M • Xχ₀
  let ML : L →L[ℝ] L := M • Mχ₀
  let Dχ : X →L[ℝ] L := M • Cχ₀
  have hML (u : L) : (fun t : ℝ => ML u t) =ᵐ[volume] fun t => χ t • u t := by
    filter_upwards [Lp.coeFn_smul M (Mχ₀ u), hMχ₀ u] with t hsm hm
    simp only [Pi.smul_apply] at hsm
    change (M • Mχ₀ u) t = χ t • u t
    rw [hsm, hm, smul_smul]
    simp only [χ₀, mul_inv_cancel_left₀ hMne]
  have hMX (v : X) :
      let w := (MX v : L × L × L)
      let u := (v : L × L × L)
      w.1 = ML u.1 ∧ w.2.2 = ML u.2.2 ∧
      ((fun t : ℝ => w.2.1 t) =ᵐ[volume] fun t => χ t • u.2.1 t + dχ t • u.1 t) := by
    dsimp only
    have hjet := hXχ₀ v
    refine ⟨?_, ?_, ?_⟩
    · apply Lp.ext
      filter_upwards [Lp.coeFn_smul M (Xχ₀ v : L × L × L).1, hjet.1, hML (v : L × L × L).1]
        with t hsm hw hml
      simp only [Pi.smul_apply] at hsm
      change (M • (Xχ₀ v : L × L × L).1) t = ML (v : L × L × L).1 t
      rw [hsm, hml, hw, smul_smul]
      simp only [χ₀, mul_inv_cancel_left₀ hMne]
    · apply Lp.ext
      filter_upwards [Lp.coeFn_smul M (Xχ₀ v : L × L × L).2.2, hjet.2.2, hML (v : L × L × L).2.2]
        with t hsm hw hml
      simp only [Pi.smul_apply] at hsm
      change (M • (Xχ₀ v : L × L × L).2.2) t = ML (v : L × L × L).2.2 t
      rw [hsm, hml, hw, smul_smul]
      simp only [χ₀, mul_inv_cancel_left₀ hMne]
    · filter_upwards [Lp.coeFn_smul M (Xχ₀ v : L × L × L).2.1, hjet.2.1] with t hsm hw
      simp only [Pi.smul_apply] at hsm
      change (M • (Xχ₀ v : L × L × L).2.1) t = _
      rw [hsm, hw, smul_add, smul_smul, smul_smul, hχ₀_deriv t]
      simp only [χ₀, mul_inv_cancel_left₀ hMne]
  have hSupp (v : X) :
      let w := (MX v : L × L × L)
      ∀ᵐ t : ℝ ∂volume, t ∉ rangeχ → w.1 t = 0 ∧ w.2.1 t = 0 ∧ w.2.2 t = 0 := by
    dsimp only
    rcases hMX v with ⟨hw1, hw22, hw21⟩
    filter_upwards [hML (v : L × L × L).1, hML (v : L × L × L).2.2, hw21] with t h1 h22 h21 ht
    have hχ0 : χ t = 0 := image_eq_zero_of_notMem_tsupport ht
    have hzero_nhds : χ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds ht] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hd0 : dχ t = 0 :=
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero_nhds).deriv
    refine ⟨?_, ?_, ?_⟩
    · rw [hw1, h1, hχ0, zero_smul]
    · rw [h21, hχ0, hd0, zero_smul, zero_smul, add_zero]
    · rw [hw22, h22, hχ0, zero_smul]
  let J := (ContinuousLinearMap.fst ℝ L (L × L)).comp X.toSubmodule.subtypeL
  have hDχ_comm : Dχ = P.comp MX - ML.comp P := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : P (Xχ₀ v) = Mχ₀ (P v) + Cχ₀ v := congrArg (fun f : X →L[ℝ] L => f v) hcomm₀
    change M • Cχ₀ v = P (M • Xχ₀ v) - M • Mχ₀ (P v)
    rw [map_smul, hv, smul_add, add_sub_cancel_left]
  have hDχ_CJ : Dχ = Cχ.comp J := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul M (Cχ₀ v), hCχ₀ v, hCχ (v : L × L × L).1] with t hsm hc0 hc
    simp only [Pi.smul_apply] at hsm
    change (M • Cχ₀ v) t = Cχ (v : L × L × L).1 t
    rw [hsm, hc, hc0, smul_smul, hχ₀_deriv t]
    congr 1
    rw [← mul_assoc, mul_comm M sig, mul_assoc sig, mul_inv_cancel_left₀ hMne]
  have hDχ_eq : Dχ = (M • ContinuousLinearMap.id ℝ L).comp Cχ₀ := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hDχ_compact : IsCompactOperator (Dχ : X → L) := by
    rw [hDχ_eq]
    exact hcomp₀.clm_comp (M • ContinuousLinearMap.id ℝ L)
  have hMLext : ML.comp ext = ext.comp Mhalf := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    have hmh := (ae_restrict_iff' isOpen_Ioi.measurableSet).mp (hMhalf u)
    filter_upwards [hML (ext u), hExt u, hExt (Mhalf u), hmh] with t hml he hem hm
    change ML (ext u) t = ext (Mhalf u) t
    rw [hml, he, hem]
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, hm ht]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  let Rphysical := MX.comp (R.comp ext)
  let err := res.comp (Dχ.comp (R.comp ext))
  have hRightEq : res.comp (P.comp Rphysical) = Mhalf + err := by
    apply ContinuousLinearMap.ext
    intro u
    have h1 : P (MX (R (ext u))) = ML (P (R (ext u))) + Dχ (R (ext u)) := by
      have hd := congrArg (fun f : X →L[ℝ] L => f (R (ext u))) hDχ_comm
      change Dχ (R (ext u)) = P (MX (R (ext u))) - ML (P (R (ext u))) at hd
      exact eq_add_of_sub_eq' hd.symm
    have h2 : P (R (ext u)) = ext u := congrArg (fun f : L →L[ℝ] L => f (ext u)) hPR
    have h3 : ML (ext u) = ext (Mhalf u) := congrArg (fun f : Half →L[ℝ] L => f u) hMLext
    have h4 : res (ext (Mhalf u)) = Mhalf u :=
      congrArg (fun f : Half →L[ℝ] Half => f (Mhalf u)) hResExt
    change res (P (MX (R (ext u)))) = Mhalf u + res (Dχ (R (ext u)))
    rw [h1, h2, h3, map_add, h4]
  have herr_compact : IsCompactOperator (err : Half → Half) :=
    (hDχ_compact.comp_clm (R.comp ext)).clm_comp res
  refine ⟨res, ext, Mhalf, MX, ML, Cχ, Dχ,
    hRes, hExt, hResExt, hMhalf, hML, hCχ, hMX, hSupp,
    hDχ_comm, hDχ_CJ, hDχ_compact, hMLext, hRightEq, herr_compact, ?_⟩
  intro Yphysical _ _ physical
  let pL := physical.toContinuousLinearMap
  let pR := physical.symm.toContinuousLinearMap
  refine ⟨?_, (herr_compact.comp_clm pR).clm_comp pL⟩
  apply ContinuousLinearMap.ext
  intro y
  have h := congrArg (fun f : Half →L[ℝ] Half => f (pR y)) hRightEq
  change pL (res (P (Rphysical (pR y)))) = pL (Mhalf (pR y)) + pL (err (pR y))
  rw [← map_add]
  exact congrArg pL h

private theorem extend_end_slot_with_right_cutoff_defects
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sig : ℝ)
    {D : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E × TimeL2 E) → Prop}
    {PV : (X : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E × TimeL2 E)) → (X →L[ℝ] TimeL2 E) → Prop}
    {Est : (X : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E × TimeL2 E)) → (TimeL2 E →L[ℝ] X) → Prop}
    {Extra : (X : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E × TimeL2 E)) →
      (ℝ → ℝ) → (X →L[ℝ] X) → (TimeL2 E →L[ℝ] TimeL2 E) → (X →L[ℝ] TimeL2 E) → Prop}
    (h : ∃ X : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E × TimeL2 E), D X ∧
      ∃ (P : X →L[ℝ] TimeL2 E) (R : TimeL2 E →L[ℝ] X),
        PV X P ∧ R.comp P = ContinuousLinearMap.id ℝ X ∧
        P.comp R = ContinuousLinearMap.id ℝ (TimeL2 E) ∧ Est X R ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ X - R.comp P) : X →L[ℝ] X) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ (TimeL2 E) - P.comp R) : TimeL2 E →L[ℝ] TimeL2 E) ∧
        ∀ (χ₀ : ℝ → ℝ), ContDiff ℝ ∞ χ₀ → (∀ r, |χ₀ r| ≤ 1) →
          HasCompactSupport (deriv χ₀) →
          ∃ (Xχ₀ : X →L[ℝ] X) (Mχ₀ : TimeL2 E →L[ℝ] TimeL2 E) (Cχ₀ : X →L[ℝ] TimeL2 E),
            (∀ f : TimeL2 E, (fun r : ℝ => Mχ₀ f r) =ᵐ[volume] fun r => χ₀ r • f r) ∧
            (∀ v : X, let u := (v : TimeL2 E × TimeL2 E × TimeL2 E);
              let w := (Xχ₀ v : TimeL2 E × TimeL2 E × TimeL2 E)
              (fun r : ℝ => w.1 r) =ᵐ[volume] (fun r => χ₀ r • u.1 r) ∧
              (fun r : ℝ => w.2.1 r) =ᵐ[volume]
                (fun r => χ₀ r • u.2.1 r + deriv χ₀ r • u.1 r) ∧
              (fun r : ℝ => w.2.2 r) =ᵐ[volume] (fun r => χ₀ r • u.2.2 r)) ∧
            (∀ v : X, (fun r : ℝ => Cχ₀ v r) =ᵐ[volume]
              fun r => (sig * deriv χ₀ r) • (v : TimeL2 E × TimeL2 E × TimeL2 E).1 r) ∧
            P.comp Xχ₀ = Mχ₀.comp P + Cχ₀ ∧
            IsCompactOperator (Cχ₀ : X → TimeL2 E) ∧ Extra X χ₀ Xχ₀ Mχ₀ Cχ₀) :
    ∃ X : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E × TimeL2 E), D X ∧
      ∃ (P : X →L[ℝ] TimeL2 E) (R : TimeL2 E →L[ℝ] X),
        PV X P ∧ R.comp P = ContinuousLinearMap.id ℝ X ∧
        P.comp R = ContinuousLinearMap.id ℝ (TimeL2 E) ∧ Est X R ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ X - R.comp P) : X →L[ℝ] X) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ (TimeL2 E) - P.comp R) : TimeL2 E →L[ℝ] TimeL2 E) ∧
        ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
          tsupport χ ⊆ Set.Ioi 1 →
          let Half := Lp E 2 ((volume : Measure ℝ).restrict (Set.Ioi 1));
          let dχ := fun t : ℝ => deriv χ t;
          let rangeχ := tsupport χ;
          ∃ (res : TimeL2 E →L[ℝ] Half) (ext : Half →L[ℝ] TimeL2 E)
            (Mhalf : Half →L[ℝ] Half) (MX : X →L[ℝ] X) (ML Cχ : TimeL2 E →L[ℝ] TimeL2 E)
            (Dχ : X →L[ℝ] TimeL2 E),
            (∀ u : TimeL2 E, (fun t : ℝ => res u t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 1)] fun t => u t) ∧
            (∀ u : Half, (fun t : ℝ => ext u t) =ᵐ[volume] (Set.Ioi 1).indicator (fun t => u t)) ∧
            res.comp ext = ContinuousLinearMap.id ℝ Half ∧
            (∀ u : Half, (fun t : ℝ => Mhalf u t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 1)]
              fun t => χ t • u t) ∧
            (∀ u : TimeL2 E, (fun t : ℝ => ML u t) =ᵐ[volume] fun t => χ t • u t) ∧
            (∀ u : TimeL2 E, (fun t : ℝ => Cχ u t) =ᵐ[volume] fun t => (sig * dχ t) • u t) ∧
            (∀ v : X, let w := (MX v : TimeL2 E × TimeL2 E × TimeL2 E); let u := (v : TimeL2 E × TimeL2 E × TimeL2 E);
              w.1 = ML u.1 ∧ w.2.2 = ML u.2.2 ∧
              ((fun t : ℝ => w.2.1 t) =ᵐ[volume] fun t => χ t • u.2.1 t + dχ t • u.1 t)) ∧
            (∀ v : X, let w := (MX v : TimeL2 E × TimeL2 E × TimeL2 E);
              ∀ᵐ t : ℝ ∂volume, t ∉ rangeχ → w.1 t = 0 ∧ w.2.1 t = 0 ∧ w.2.2 t = 0) ∧
            let J := (ContinuousLinearMap.fst ℝ (TimeL2 E) (TimeL2 E × TimeL2 E)).comp X.toSubmodule.subtypeL;
            Dχ = P.comp MX - ML.comp P ∧ Dχ = Cχ.comp J ∧ IsCompactOperator (Dχ : X → TimeL2 E) ∧
            ML.comp ext = ext.comp Mhalf ∧
            let Rphysical := MX.comp (R.comp ext);
            let err := res.comp (Dχ.comp (R.comp ext));
            res.comp (P.comp Rphysical) = Mhalf + err ∧ IsCompactOperator (err : Half → Half) ∧
            ∀ (Yphysical : Type v) [NormedAddCommGroup Yphysical] [NormedSpace ℝ Yphysical]
              (physical : Half ≃L[ℝ] Yphysical),
              let pL := physical.toContinuousLinearMap;
              let pR := physical.symm.toContinuousLinearMap;
              let errPhysical := pL.comp (err.comp pR);
              pL.comp ((res.comp (P.comp Rphysical)).comp pR) =
                pL.comp (Mhalf.comp pR) + errPhysical ∧
              IsCompactOperator (errPhysical : Yphysical → Yphysical) := by
  rcases h with ⟨X, hX, P, R, hP, hRP, hPR, hest, hKX, hKL, hcut⟩
  refine ⟨X, hX, P, R, hP, hRP, hPR, hest, hKX, hKL,
    right_cutoff_defects_from_cylinder_slot.{v} E sig X P R hPR ?_⟩
  intro χ₀ hχ₀ hb hc
  rcases hcut χ₀ hχ₀ hb hc with ⟨Xχ₀, Mχ₀, Cχ₀, h1, h2, h3, h4, h5, _⟩
  exact ⟨Xχ₀, Mχ₀, Cχ₀, h1, h2, h3, h4, h5⟩

set_option backward.isDefEq.respectTransparency false in
theorem the_same_actual_rc_end_inverses_supply_the_physical_right_compact_cutoff_defects :
∀ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
  (_hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
    (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
  (z₀ : Circle) (lambda : birthTargetResidueInterval m),
  birthTargetLowerResidue m < lambda.val →
  let K := SourceMarkedFamilyAlignment.sourceRepresentative m
  let E := H K (n : ℝ)
  let A := fun s : Bool => if s then
    SourceOriginalCollarGaugeNormalization.residueB m hm lambda
    else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val
  let T := fun s : Bool =>
    minimalHessian K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth
  let D := fun s : Bool =>
    nativeClosedGraph K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth

  let L := TimeL2 E
  ∃ eta : ℝ, 0 < eta ∧
    ∀ (delta : ℝ), 0 < delta → delta < eta / 2 →
    ∀ (sig : Bool → ℝ), (∀ s, sig s = 1 ∨ sig s = -1) →
    let shift := fun s : Bool => if s then (0 : ℝ) else -delta
    let kap := fun s : Bool => if s then eta else delta
    ∀ s : Bool,
      (∀ v : (T s).domain,
        kap s * ‖(v : E)‖ ≤ ‖T s v + shift s • (v : E)‖) ∧
      (∀ a : ℝ, |a| < kap s →
        ∃ Q : E →L[ℝ] E,
          ‖Q‖ ≤ (kap s - |a|)⁻¹ ∧
          (∀ f : E, (Q f, f + (a - shift s) • Q f) ∈ (T s).graph) ∧
          (∀ u v : E, (u,v) ∈ (T s).graph → Q (v + (shift s - a) • u) = u)) ∧
      ∃ X : ClosedSubmodule ℝ (L × L × L),
        (∀ v : L × L × L, v ∈ X.toSubmodule ↔
          Task0606GenericRegularity.WeakTimeDerivative E v.1 v.2.1 ∧
          (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (v.1 r,v.2.2 r) ∈ (T s).graph)) ∧
        ∃ (P : X →L[ℝ] L) (R : L →L[ℝ] X),
          (∀ v : X, let u := (v : L × L × L)
            P v = sig s • u.2.1 + u.2.2 + shift s • u.1) ∧
          R.comp P = ContinuousLinearMap.id ℝ X ∧
          P.comp R = ContinuousLinearMap.id ℝ L ∧
          (∀ f : L, let v := (R f : L × L × L)
            ‖v.1‖ ≤ (kap s)⁻¹ * ‖f‖ ∧ ‖v.2.1‖ ≤ ‖f‖ ∧
            ‖v.2.2 + shift s • v.1‖ ≤ ‖f‖) ∧
          IsCompactOperator ((ContinuousLinearMap.id ℝ X - R.comp P) : X →L[ℝ] X) ∧
          IsCompactOperator ((ContinuousLinearMap.id ℝ L - P.comp R) : L →L[ℝ] L) ∧
          ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
            tsupport χ ⊆ Set.Ioi 1 →
            let Half := Lp E 2 ((volume : Measure ℝ).restrict (Set.Ioi 1));
            let dχ := fun t : ℝ => deriv χ t;
            let rangeχ := tsupport χ;
            ∃ (res : L →L[ℝ] Half) (ext : Half →L[ℝ] L)
              (Mhalf : Half →L[ℝ] Half) (MX : X →L[ℝ] X) (ML Cχ : L →L[ℝ] L)
              (Dχ : X →L[ℝ] L),
              (∀ u : L, (fun t : ℝ => res u t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 1)] fun t => u t) ∧
              (∀ u : Half, (fun t : ℝ => ext u t) =ᵐ[volume] (Set.Ioi 1).indicator (fun t => u t)) ∧
              res.comp ext = ContinuousLinearMap.id ℝ Half ∧
              (∀ u : Half, (fun t : ℝ => Mhalf u t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 1)]
                fun t => χ t • u t) ∧
              (∀ u : L, (fun t : ℝ => ML u t) =ᵐ[volume] fun t => χ t • u t) ∧
              (∀ u : L, (fun t : ℝ => Cχ u t) =ᵐ[volume] fun t => (sig s * dχ t) • u t) ∧
              (∀ v : X, let w := (MX v : L × L × L); let u := (v : L × L × L);
                w.1 = ML u.1 ∧ w.2.2 = ML u.2.2 ∧
                ((fun t : ℝ => w.2.1 t) =ᵐ[volume] fun t => χ t • u.2.1 t + dχ t • u.1 t)) ∧
              (∀ v : X, let w := (MX v : L × L × L);
                ∀ᵐ t : ℝ ∂volume, t ∉ rangeχ → w.1 t = 0 ∧ w.2.1 t = 0 ∧ w.2.2 t = 0) ∧
              let J := (ContinuousLinearMap.fst ℝ L (L × L)).comp X.toSubmodule.subtypeL;
              Dχ = P.comp MX - ML.comp P ∧ Dχ = Cχ.comp J ∧ IsCompactOperator (Dχ : X → L) ∧
              ML.comp ext = ext.comp Mhalf ∧
              let Rphysical := MX.comp (R.comp ext);
              let err := res.comp (Dχ.comp (R.comp ext));
              res.comp (P.comp Rphysical) = Mhalf + err ∧ IsCompactOperator (err : Half → Half) ∧
              ∀ (Yphysical : Type v) [NormedAddCommGroup Yphysical] [NormedSpace ℝ Yphysical]
                (physical : Half ≃L[ℝ] Yphysical),
                let pL := physical.toContinuousLinearMap;
                let pR := physical.symm.toContinuousLinearMap;
                let errPhysical := pL.comp (err.comp pR);
                pL.comp ((res.comp (P.comp Rphysical)).comp pR) =
                  pL.comp (Mhalf.comp pR) + errPhysical ∧
                IsCompactOperator (errPhysical : Yphysical → Yphysical) := by
  intro m hm n hnu hlarge z₀ lambda hlo
  dsimp only
  have base := OriginalASDEndHessianCylinderParametrix.original_rc_shifted_cylinder_inverses_supply_both_end_slots
  specialize base m
  specialize base hm
  specialize base n
  specialize base hnu
  specialize base hlarge
  specialize base z₀
  specialize base lambda
  specialize base hlo
  let eta := Classical.choose base
  have heta : 0 < eta := (Classical.choose_spec base).1
  have hs := (Classical.choose_spec base).2
  refine ⟨eta, heta, ?_⟩
  intro delta hd hsmall sig hsig s
  have hh := hs delta hd hsmall sig hsig s
  refine ⟨hh.1, hh.2.1, ?_⟩
  exact extend_end_slot_with_right_cutoff_defects.{v}
    (H (SourceMarkedFamilyAlignment.sourceRepresentative m) (n : ℝ)) (sig s) hh.2.2

end KnotHolonomy.ProofExecution20261113.OriginalASDTwoActualEndsHaveTheirRightCompactCutoffGraphDefects
