import Mathlib.Geometry.Manifold.PartitionOfUnity
import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasPositiveStereographicVolume
import KnotHolonomy.ProofExecution20261113.ZeroIntegralSmoothThreeDensityHasACompactlySupportedPrimitive
import KnotHolonomy.ProofExecution20261113.ExactThreeFormHasZeroIntegralOnTheOriginalClosedEquator

noncomputable section
open Set Manifold MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.ExactZeroMassDensityOnOriginalQuaternionSphere

open scoped _root_.Topology ENNReal

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B814:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f20a0c61895a_B814_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := S4StereographicMetric.E4
private abbrev S := ↥(Metric.sphere (0 : E4) 1)
private abbrev σ : Measure S := (volume : Measure E4).toSphere
private abbrev P : Set E4 := {y | y ≠ 0}
private abbrev b₃ (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)
private abbrev b₄ := S4StereographicMetric.basis
private abbrev RealTwo := Fin 4 → Fin 4 → E4 → ℝ

private instance quaternion_compact : CompactSpace S :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

private theorem unit_norm (u : S) : ‖(u : E4)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.property

private theorem unit_ne_zero (u : S) : (u : E4) ≠ 0 := by
  intro h
  simpa [h] using unit_norm u

private theorem isOpen_P : IsOpen P := isClosed_singleton.isOpen_compl

private def coord₃ (i : Fin 3) : E3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

private def coord₄ (i : Fin 4) : E4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

private def head (u : S) : ℝ := (u : E4) 0

private theorem head_smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ head :=
  (coord₄ 0).contDiff.contMDiff.comp contMDiff_coe_sphere

private def pole (c : Bool) : ℝ := if c then 1 else -1

private def chartTarget (c : Bool) : Set S := {u | head u ≠ pole c}

private def scale (x : E3) : ℝ := 2 / (1 + ‖x‖^2)

private theorem scale_pos (x : E3) : 0 < scale x := by unfold scale; positivity

private theorem scale_smooth : ContDiff ℝ ∞ scale := by
  have hn : ContDiff ℝ ∞ (fun x : E3 => ‖x‖^2) := contDiff_norm_sq ℝ
  exact contDiff_const.div (contDiff_const.add hn) (fun _ => by positivity)

private def baseA (x : E3) : E4 :=
  WithLp.toLp 2 (Fin.cases ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) (fun i : Fin 3 => scale x * x i))

private def flip (y : E4) : E4 :=
  WithLp.toLp 2 (fun i : Fin 4 => if i = 0 ∨ i = 1 then -y i else y i)

private def A (c : Bool) (x : E3) : E4 := if c then flip (baseA x) else baseA x

private def orientedMatrix (c : Bool) (x : E3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    (Fin.cases (motive := fun _ => E4) (A c x) (fun l => fderiv ℝ (A c) x (b₃ l)) j) i

private def weight (x : E3) : ℝ≥0∞ := ENNReal.ofReal (scale x ^ 3)

private theorem weight_measurable : Measurable weight :=
  (scale_smooth.continuous.measurable.pow_const _).ennreal_ofReal

private structure OriginalChart (c : Bool) where
  e : OpenPartialHomeomorph E3 S
  source : e.source = Set.univ
  target : e.target = chartTarget c
  value : ∀ x, (e x : E4) = A c x
  smooth : ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ e
  positive_det : ∀ x, (orientedMatrix c x).det = scale x ^ 3
  measure : Measure.map e ((volume : Measure E3).withDensity weight) = σ

private theorem originalChart_nonempty (c : Bool) : Nonempty (OriginalChart c) := by
  obtain ⟨e, hs, ht, hv, hSmooth, _, hDet, hμ⟩ :=
    OriginalQuaternionSphereHasPositiveStereographicVolume.the_original_quaternion_sphere_has_its_positive_stereographic_volume c
  exact ⟨⟨e, hs, ht, hv, hSmooth, hDet, hμ⟩⟩

private theorem smooth_integrable {f : S → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    Integrable f σ :=
  hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def switch (t : ℝ) : ℝ := Real.smoothTransition (2*t + 1/2)

private theorem switch_smooth : ContDiff ℝ ∞ switch := by
  apply Real.smoothTransition.contDiff.comp
  fun_prop

private def partWeight (c : Bool) (u : S) : ℝ := if c then 1 - switch (head u) else switch (head u)

private theorem partWeight_smooth (c : Bool) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (partWeight c) := by
  have h := switch_smooth.contMDiff.comp head_smooth
  cases c
  · exact h
  · exact contMDiff_const.sub h

private theorem partWeight_sum (u : S) : partWeight false u + partWeight true u = 1 := by
  simp only [partWeight, Bool.false_eq_true, ite_false, ite_true]
  ring

private def overlapRaw (u : S) : ℝ := 1 - Real.smoothTransition (4 * head u ^ 2)

private theorem overlapRaw_smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ overlapRaw := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => 1 - Real.smoothTransition (4*t^2)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  exact h.contMDiff.comp head_smooth

private theorem overlap_mass_pos : 0 < ∫ u : S, overlapRaw u ∂σ := by
  let u : S := ⟨b₄ 1, by
    rw [mem_sphere_zero_iff_norm]
    simp [b₄, S4StereographicMetric.basis]⟩
  have hu : head u = 0 := by
    simp [u, head, b₄, S4StereographicMetric.basis]
  apply integral_pos_of_integrable_nonneg_nonzero (x := u) overlapRaw_smooth.continuous
    (smooth_integrable overlapRaw_smooth)
  · intro u
    exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
  · simp [overlapRaw, hu, Real.smoothTransition.zero]

private def bump (u : S) : ℝ := overlapRaw u / (∫ v : S, overlapRaw v ∂σ)

private theorem bump_smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ bump := by
  unfold bump
  simp_rw [div_eq_mul_inv]
  exact overlapRaw_smooth.mul contMDiff_const

private theorem bump_mass : (∫ u : S, bump u ∂σ) = 1 := by
  unfold bump
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, mul_inv_cancel₀ overlap_mass_pos.ne']

private def band (c : Bool) : Set S :=
  if c then {u | head u ≤ 1/2} else {u | -(1/2 : ℝ) ≤ head u}

private theorem band_closed (c : Bool) : IsClosed (band c) := by
  cases c
  · exact isClosed_le continuous_const head_smooth.continuous
  · exact isClosed_le head_smooth.continuous continuous_const

private theorem band_in_target (c : Bool) : band c ⊆ chartTarget c := by
  intro u hu
  cases c
  · change -(1/2 : ℝ) ≤ head u at hu
    change head u ≠ -1
    intro h
    linarith
  · change head u ≤ (1/2 : ℝ) at hu
    change head u ≠ 1
    intro h
    linarith

private theorem partWeight_zero {c : Bool} {u : S} (h : u ∉ band c) : partWeight c u = 0 := by
  cases c
  · change ¬ -(1/2 : ℝ) ≤ head u at h
    exact Real.smoothTransition.zero_of_nonpos (by linarith [lt_of_not_ge h])
  · change ¬ head u ≤ (1/2 : ℝ) at h
    change 1 - switch (head u) = 0
    rw [switch, Real.smoothTransition.one_of_one_le (by linarith [lt_of_not_ge h]), sub_self]

private theorem bump_zero {c : Bool} {u : S} (h : u ∉ band c) : bump u = 0 := by
  have ha : 1/2 ≤ |head u| := by
    cases c
    · change ¬ -(1/2 : ℝ) ≤ head u at h
      exact le_trans (by linarith [lt_of_not_ge h] : (1/2 : ℝ) ≤ -head u) (neg_le_abs _)
    · change ¬ head u ≤ (1/2 : ℝ) at h
      exact (lt_of_not_ge h).le.trans (le_abs_self _)
  have hb : (1 : ℝ) ≤ 4 * head u ^ 2 := by
    have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ha 2
    rw [sq_abs] at hq
    nlinarith
  rw [bump, overlapRaw, Real.smoothTransition.one_of_one_le hb, sub_self, zero_div]

private def chartPiece (a : S → ℝ) (c : Bool) (u : S) : ℝ :=
  partWeight c u * a u - (∫ v : S, partWeight c v * a v ∂σ) * bump u

private theorem chartPiece_smooth {a : S → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a) (c : Bool) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (chartPiece a c) :=
  ((partWeight_smooth c).mul ha).sub (contMDiff_const.mul bump_smooth)

private theorem chartPiece_support (a : S → ℝ) (c : Bool) : tsupport (chartPiece a c) ⊆ chartTarget c := by
  apply Set.Subset.trans _ (band_in_target c)
  apply closure_minimal _ (band_closed c)
  intro u hu
  by_contra hn
  apply hu
  simp [chartPiece, partWeight_zero hn, bump_zero hn]

private theorem chartPiece_mass {a : S → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a) (c : Bool) :
    (∫ u : S, chartPiece a c u ∂σ) = 0 := by
  unfold chartPiece
  have hPart : Integrable (fun u => partWeight c u * a u) σ :=
    smooth_integrable ((partWeight_smooth c).mul ha)
  rw [integral_sub hPart ((smooth_integrable bump_smooth).const_mul _),
    integral_const_mul, bump_mass, mul_one, sub_self]

private theorem chartPiece_sum {a : S → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a)
    (hMass : (∫ u : S, a u ∂σ) = 0) (u : S) :
    chartPiece a false u + chartPiece a true u = a u := by
  have hM : (∫ v : S, partWeight false v * a v ∂σ) +
      (∫ v : S, partWeight true v * a v ∂σ) = 0 := by
    have hFalse : Integrable (fun v => partWeight false v * a v) σ :=
      smooth_integrable ((partWeight_smooth false).mul ha)
    have hTrue : Integrable (fun v => partWeight true v * a v) σ :=
      smooth_integrable ((partWeight_smooth true).mul ha)
    rw [← integral_add hFalse hTrue, ← hMass]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun v => by
      change partWeight false v * a v + partWeight true v * a v = a v
      rw [← add_mul, partWeight_sum, one_mul]
  unfold chartPiece
  calc
    _ = (partWeight false u + partWeight true u) * a u -
        ((∫ v : S, partWeight false v * a v ∂σ) +
          (∫ v : S, partWeight true v * a v ∂σ)) * bump u := by ring
    _ = _ := by rw [partWeight_sum, hM, zero_mul, sub_zero, one_mul]

run_cmd recordBoundary "SAME_SPHERE_TWO_ZERO_MASS_DENSITIES"

private def chartDensity {c : Bool} (C : OriginalChart c) (f : S → ℝ) (x : E3) : ℝ :=
  scale x^3 * f (C.e x)

private theorem chartDensity_smooth {c : Bool} (C : OriginalChart c)
    {f : S → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiff ℝ ∞ (chartDensity C f) :=
  (scale_smooth.pow 3).mul (hf.comp C.smooth).contDiff

private theorem chartDensity_mass {c : Bool} (C : OriginalChart c)
    {f : S → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    (∫ x, chartDensity C f x ∂(volume : Measure E3)) = ∫ u : S, f u ∂σ := by
  let μ : Measure E3 := (volume : Measure E3).withDensity weight
  have hmap : Measure.map C.e μ = σ := C.measure
  have hFinite : ∀ᵐ x ∂(volume : Measure E3), weight x < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  calc
    _ = ∫ x, f (C.e x) ∂μ := by
      change _ = ∫ x, f (C.e x) ∂(volume : Measure E3).withDensity weight
      rw [integral_withDensity_eq_integral_toReal_smul weight_measurable hFinite]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change (scale x)^3 * f (C.e x) = (weight x).toReal • f (C.e x)
        rw [weight, ENNReal.toReal_ofReal (pow_nonneg (scale_pos x).le _), smul_eq_mul]
    _ = ∫ u : S, f u ∂σ := by
      rw [← hmap]
      exact (integral_map C.smooth.continuous.measurable.aemeasurable
        hf.continuous.stronglyMeasurable.aestronglyMeasurable).symm

private theorem chartDensity_compact {c : Bool} (C : OriginalChart c) (f : S → ℝ)
    (hf : tsupport f ⊆ chartTarget c) : HasCompactSupport (chartDensity C f) := by
  have hc : IsCompact (tsupport f) := HasCompactSupport.of_compactSpace f
  have ht : tsupport f ⊆ C.e.target := by rw [C.target]; exact hf
  have hCompact : IsCompact (C.e.symm '' tsupport f) :=
    hc.image_of_continuousOn (C.e.continuousOn_symm.mono ht)
  apply HasCompactSupport.of_support_subset_isCompact hCompact
  intro x hx
  have hfx : f (C.e x) ≠ 0 := by
    intro hz
    exact hx (by simp [chartDensity, hz])
  have hSource : x ∈ C.e.source := C.source.symm ▸ Set.mem_univ x
  exact ⟨C.e x, subset_tsupport f hfx, C.e.left_inv hSource⟩

run_cmd recordBoundary "ACTUAL_WEIGHTED_CHART_DENSITIES"

private def tail₄ (y : E4) : E3 := WithLp.toLp 2 (fun i : Fin 3 => y i.succ)

private def tail₄CLM : E4 →L[ℝ] E3 :=
  ({ toFun := tail₄
     map_add' := fun a b => by
       apply WithLp.ofLp_injective 2
       funext i
       rfl
     map_smul' := fun a b => by
       apply WithLp.ofLp_injective 2
       funext i
       rfl } : E4 →ₗ[ℝ] E3).toContinuousLinearMap

private def flipCLM : E4 →L[ℝ] E4 :=
  ({ toFun := flip
     map_add' := fun a b => by
       apply WithLp.ofLp_injective 2
       funext i
       by_cases hi : i = 0 ∨ i = 1
       · simp [flip, PiLp.toLp_apply, hi, add_comm]
       · simp [flip, PiLp.toLp_apply, hi]
     map_smul' := fun a b => by
       apply WithLp.ofLp_injective 2
       funext i
       by_cases hi : i = 0 ∨ i = 1 <;> simp [flip, PiLp.toLp_apply, hi] } :
          E4 →ₗ[ℝ] E4).toContinuousLinearMap

private def spin (c : Bool) : E4 →L[ℝ] E4 := if c then flipCLM else ContinuousLinearMap.id ℝ E4

private theorem spin_A (c : Bool) (x : E3) : spin c (A c x) = baseA x := by
  cases c
  · rfl
  · change flip (flip (baseA x)) = baseA x
    apply WithLp.ofLp_injective 2
    funext i
    by_cases hi : i = 0 ∨ i = 1 <;> simp [flip, PiLp.toLp_apply, hi]

private def den (c : Bool) (y : E4) : ℝ := ‖y‖ + (spin c y) 0

private def domain (c : Bool) : Set E4 := {y | y ≠ 0 ∧ den c y ≠ 0}

private def q (c : Bool) (y : E4) : E3 := (den c y)⁻¹ • tail₄ (spin c y)

private theorem domain_open (c : Bool) : IsOpen (domain c) := by
  have hCont : Continuous (den c) :=
    continuous_norm.add ((coord₄ 0).continuous.comp (spin c).continuous)
  exact isOpen_P.inter (isOpen_ne_fun hCont continuous_const)

private theorem q_smooth (c : Bool) : ContDiffOn ℝ ∞ (q c) (domain c) := by
  intro y hy
  have hNorm : ContDiffAt ℝ ∞ (norm : E4 → ℝ) y := contDiffAt_norm ℝ hy.1
  have hCoord : ContDiffAt ℝ ∞ (fun z : E4 => (spin c z) 0) y :=
    ((coord₄ 0).comp (spin c)).contDiff.contDiffAt
  have hTail : ContDiffAt ℝ ∞ (fun z : E4 => tail₄ (spin c z)) y :=
    (tail₄CLM.comp (spin c)).contDiff.contDiffAt
  exact (((hNorm.add hCoord).inv hy.2).smul hTail).contDiffWithinAt

private theorem unit_domain_iff (c : Bool) (u : S) : (u : E4) ∈ domain c ↔ u ∈ chartTarget c := by
  constructor
  · intro h
    have hn := h.2
    change ‖(u : E4)‖ + (spin c (u : E4)) 0 ≠ 0 at hn
    rw [unit_norm] at hn
    change head u ≠ pole c
    cases c
    · change 1 + head u ≠ 0 at hn
      intro he
      change head u = -1 at he
      apply hn
      linarith
    · have hsp : (spin true (u : E4)) 0 = -head u := by
        change flip (u : E4) 0 = _
        simp [flip, PiLp.toLp_apply, head]
      rw [hsp] at hn
      change head u ≠ 1
      intro he
      apply hn
      linarith
  · intro h
    refine ⟨unit_ne_zero u, ?_⟩
    change ‖(u : E4)‖ + (spin c (u : E4)) 0 ≠ 0
    rw [unit_norm]
    cases c
    · change head u ≠ -1 at h
      change 1 + head u ≠ 0
      intro he
      apply h
      linarith
    · have hsp : (spin true (u : E4)) 0 = -head u := by
        change flip (u : E4) 0 = _
        simp [flip, PiLp.toLp_apply, head]
      rw [hsp]
      change head u ≠ 1 at h
      intro he
      apply h
      linarith

private theorem A_in_domain {c : Bool} (C : OriginalChart c) (x : E3) : A c x ∈ domain c := by
  rw [← C.value]
  apply (unit_domain_iff c (C.e x)).2
  rw [← C.target]
  exact C.e.map_source (C.source.symm ▸ Set.mem_univ x)

private theorem A_smooth {c : Bool} (C : OriginalChart c) : ContDiff ℝ ∞ (A c) := by
  have h : A c = fun x => (C.e x : E4) := funext fun x => (C.value x).symm
  rw [h]
  exact (contMDiff_coe_sphere.comp C.smooth).contDiff

private theorem q_A {c : Bool} (C : OriginalChart c) (x : E3) : q c (A c x) = x := by
  have hNorm : ‖A c x‖ = 1 := by rw [← C.value, unit_norm]
  have hHead : (baseA x) 0 = scale x - 1 := by
    change (1 - ‖x‖^2) / (1 + ‖x‖^2) = scale x - 1
    unfold scale
    have h : (1 : ℝ) + ‖x‖^2 ≠ 0 := by positivity
    field_simp
    ring
  have ht : tail₄ (baseA x) = scale x • x := rfl
  have hden : den c (A c x) = scale x := by
    rw [den, hNorm, spin_A, hHead]
    ring
  rw [q, hden, spin_A, ht, smul_smul, inv_mul_cancel₀ (scale_pos x).ne', one_smul]

private theorem q_derivative_on_tangent {c : Bool} (C : OriginalChart c) (x v : E3) :
    fderiv ℝ (q c) (A c x) (fderiv ℝ (A c) x v) = v := by
  have hx := A_in_domain C x
  have hqAt : DifferentiableAt ℝ (q c) (A c x) :=
    (((q_smooth c) _ hx).contDiffAt ((domain_open c).mem_nhds hx)).differentiableAt (by simp)
  have hcomp : q c ∘ A c = id := funext (q_A C)
  have h := (hqAt.hasFDerivAt.comp x ((A_smooth C).differentiable (by simp) x).hasFDerivAt).fderiv
  rw [hcomp, fderiv_id] at h
  exact (congrArg (fun L : E3 →L[ℝ] E3 => L v) h).symm

private theorem den_smul (c : Bool) {r : ℝ} (hr : 0 < r) (y : E4) :
    den c (r • y) = r * den c y := by
  rw [den, norm_smul, Real.norm_eq_abs, abs_of_pos hr, (spin c).map_smul, den]
  change r * ‖y‖ + r * (spin c y) 0 = _
  ring

private theorem q_smul {c : Bool} {y : E4} (hy : y ∈ domain c) {r : ℝ} (hr : 0 < r) :
    q c (r • y) = q c y := by
  have ht : tail₄ (r • spin c y) = r • tail₄ (spin c y) := tail₄CLM.map_smul _ _
  rw [q, den_smul c hr, (spin c).map_smul, ht, smul_smul, q]
  have h : (r * den c y)⁻¹ * r = (den c y)⁻¹ := by field_simp [hr.ne', hy.2]
  rw [h]

private theorem q_derivative_radial {c : Bool} {y : E4} (hy : y ∈ domain c) :
    fderiv ℝ (q c) y y = 0 := by
  let L : ℝ →L[ℝ] E4 := (ContinuousLinearMap.id ℝ ℝ).smulRight y
  have hL (r : ℝ) : L r = r • y := rfl
  have hqAt : DifferentiableAt ℝ (q c) y :=
    (((q_smooth c) y hy).contDiffAt ((domain_open c).mem_nhds hy)).differentiableAt (by simp)
  have hOne : L (1 : ℝ) = y := by rw [hL, one_smul]
  have hAt : HasFDerivAt (q c) (fderiv ℝ (q c) y) (L (1 : ℝ)) := by
    rw [hOne]
    exact hqAt.hasFDerivAt
  have hD : fderiv ℝ (fun r : ℝ => q c (L r)) 1 = (fderiv ℝ (q c) y).comp L :=
    (hAt.comp (1 : ℝ) L.hasFDerivAt).fderiv
  have hEq : (fun r : ℝ => q c (L r)) =ᶠ[𝓝 (1 : ℝ)] fun _ => q c y :=
    (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).mono fun r hr => by
      change q c (L r) = q c y
      rw [hL, q_smul hy hr]
  have hz := hEq.fderiv_eq (𝕜 := ℝ)
  have hZ : fderiv ℝ (fun _ : ℝ => q c y) 1 = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (q c y) (1 : ℝ)).fderiv
  rw [hD, hZ] at hz
  have hw := congrArg (fun M : ℝ →L[ℝ] E3 => M 1) hz
  change fderiv ℝ (q c) y (L 1) = 0 at hw
  rwa [hOne] at hw

run_cmd recordBoundary "ACTUAL_RADIAL_STEREOGRAPHIC_INVERSE_AND_DERIVATIVE"

private def normalized (y : E4) : E4 := ‖y‖⁻¹ • y

private theorem normalized_norm {y : E4} (hy : y ≠ 0) : ‖normalized y‖ = 1 := by
  have hn := norm_pos_iff.mpr hy
  rw [normalized, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private theorem normalized_continuousAt {y : E4} (hy : y ≠ 0) : ContinuousAt normalized y := by
  have hn : ContDiffAt ℝ ∞ (norm : E4 → ℝ) y := contDiffAt_norm ℝ hy
  exact ((hn.inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id).continuousAt

private theorem normalized_in_domain {c : Bool} {y : E4} (hy : y ∈ domain c) :
    normalized y ∈ domain c := by
  have h : ‖normalized y‖ = 1 := normalized_norm hy.1
  have hne : normalized y ≠ 0 := by intro hz; simp [hz] at h
  refine ⟨hne, ?_⟩
  change den c (‖y‖⁻¹ • y) ≠ 0
  rw [den_smul c (inv_pos.mpr (norm_pos_iff.mpr hy.1))]
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hy.1)) hy.2

private theorem normalized_is_chart {c : Bool} (C : OriginalChart c) {y : E4} (hy : y ∈ domain c) :
    normalized y = (C.e (q c y) : E4) := by
  let u : S := ⟨normalized y, mem_sphere_zero_iff_norm.mpr (normalized_norm hy.1)⟩
  have hTarget : u ∈ C.e.target := by
    rw [C.target]
    exact (unit_domain_iff c u).1 (normalized_in_domain hy)
  let x := C.e.symm u
  have hu : C.e x = u := C.e.right_inv hTarget
  have hA : normalized y = A c x := (congrArg Subtype.val hu).symm.trans (C.value x)
  have hq : q c y = x := by
    have he : q c (normalized y) = q c y := q_smul hy (inv_pos.mpr (norm_pos_iff.mpr hy.1))
    rw [hA, q_A C] at he
    exact he.symm
  rw [hq, hu]

private def triple : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E3) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap.compLinearMap
    (fun _ : Fin 3 => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toLinearMap)
  cont := by
    change Continuous (fun a : Fin 3 → E3 => Matrix.det (fun i j : Fin 3 => a i j))
    have hm : Continuous (fun a : Fin 3 → E3 => fun i j : Fin 3 => a i j) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact (coord₃ j).continuous.comp (continuous_apply i)
    have hDet : Continuous (fun m : Matrix (Fin 3) (Fin 3) ℝ => m.det) := by
      simp_rw [Matrix.det_fin_three]
      fun_prop
    exact hDet.comp hm

private def pairValue (v x y : E3) : ℝ := triple ![v,x,y]

private theorem pairValue_formula (v x y : E3) :
    pairValue v x y =
      v 0 * (x 1 * y 2 - x 2 * y 1) -
      v 1 * (x 0 * y 2 - x 2 * y 0) +
      v 2 * (x 0 * y 1 - x 1 * y 0) := by
  change (Matrix.of fun i j : Fin 3 => (![v,x,y] i) j).det = _
  rw [Matrix.det_fin_three]
  change v 0 * x 1 * y 2 - v 0 * x 2 * y 1 - v 1 * x 0 * y 2 +
    v 1 * x 2 * y 0 + v 2 * x 0 * y 1 - v 2 * x 1 * y 0 = _
  ring

private theorem pairValue_swap (v x y : E3) : pairValue v y x = -pairValue v x y := by
  simp only [pairValue_formula]
  ring

private def uncutTwo (c : Bool) (V : E3 → E3) (i j : Fin 4) (y : E4) : ℝ :=
  pairValue (V (q c y)) (fderiv ℝ (q c) y (b₄ i)) (fderiv ℝ (q c) y (b₄ j))

private def liftedTwo (c : Bool) (V : E3 → E3) (i j : Fin 4) (y : E4) : ℝ := by
  classical
  exact if y ∈ domain c then uncutTwo c V i j y else 0

private theorem liftedTwo_skew (c : Bool) (V : E3 → E3) (i j : Fin 4) (y : E4) :
    liftedTwo c V i j y = -liftedTwo c V j i y := by
  by_cases hy : y ∈ domain c
  · simp only [liftedTwo, ite_eq_left hy, uncutTwo]
    exact pairValue_swap _ _ _
  · simp [liftedTwo, hy]

private theorem uncutTwo_smooth (c : Bool) {V : E3 → E3} (hV : ContDiff ℝ ∞ V) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (uncutTwo c V i j) (domain c) := by
  have hq := q_smooth c
  have hD (i : Fin 4) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (q c) y (b₄ i)) (domain c) :=
    (hq.fderiv_of_isOpen (domain_open c) (by simp)).clm_apply contDiffOn_const
  have h : ContDiffOn ℝ ∞ (fun y => ![V (q c y), fderiv ℝ (q c) y (b₄ i),
      fderiv ℝ (q c) y (b₄ j)]) (domain c) := by
    apply contDiffOn_pi.2
    intro n
    fin_cases n
    · exact hV.comp_contDiffOn hq
    · exact hD i
    · exact hD j
  exact triple.contDiff.comp_contDiffOn h

private theorem liftedTwo_germ_on {c : Bool} (V : E3 → E3) (i j : Fin 4)
    {y : E4} (hy : y ∈ domain c) : liftedTwo c V i j =ᶠ[𝓝 y] uncutTwo c V i j := by
  have hNear : ∀ᶠ z in 𝓝 y, z ∈ domain c := (domain_open c).mem_nhds hy
  exact hNear.mono fun _ hz => by simp [liftedTwo, hz]

private theorem compact_chart_image {c : Bool} (C : OriginalChart c) {K : Set E3} (hK : IsCompact K) :
    IsCompact ((fun x => (C.e x : E4)) '' K) :=
  hK.image (continuous_subtype_val.comp C.smooth.continuous)

private theorem liftedTwo_germ_off {c : Bool} (C : OriginalChart c) {K : Set E3} (hK : IsCompact K)
    {V : E3 → E3} (hV : ∀ x ∉ K, V x = 0) (i j : Fin 4) {y : E4} (hy : y ≠ 0)
    (hn : normalized y ∉ (fun x => (C.e x : E4)) '' K) :
    liftedTwo c V i j =ᶠ[𝓝 y] fun _ => 0 := by
  have hClosed := (compact_chart_image C hK).isClosed
  have hDist : ∀ᶠ z in 𝓝 y, normalized z ∉ (fun x => (C.e x : E4)) '' K :=
    (normalized_continuousAt hy).preimage_mem_nhds (hClosed.isOpen_compl.mem_nhds hn)
  filter_upwards [hDist] with z hz
  by_cases hDomain : z ∈ domain c
  · have hq : q c z ∉ K := by
      intro hk
      apply hz
      exact ⟨q c z, hk, (normalized_is_chart C hDomain).symm⟩
    rw [liftedTwo, ite_eq_left hDomain, uncutTwo, hV _ hq]
    simp [pairValue_formula]
  · simp [liftedTwo, hDomain]

private theorem liftedTwo_smooth {c : Bool} (C : OriginalChart c) {K : Set E3} (hK : IsCompact K)
    {V : E3 → E3} (hV : ∀ x ∉ K, V x = 0) (hSmooth : ContDiff ℝ ∞ V) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (liftedTwo c V i j) P := by
  intro y (hy : y ≠ 0)
  by_cases hDomain : y ∈ domain c
  · exact (((uncutTwo_smooth c hSmooth i j) y hDomain).contDiffAt
      ((domain_open c).mem_nhds hDomain)).congr_of_eventuallyEq
        (liftedTwo_germ_on V i j hDomain) |>.contDiffWithinAt
  · have hn : normalized y ∉ (fun x => (C.e x : E4)) '' K := by
      rintro ⟨x, _, hx⟩
      have hxDomain : normalized y ∈ domain c := by
        change (C.e x : E4) = normalized y at hx
        rw [← hx, C.value]
        exact A_in_domain C x
      have hd : den c (‖y‖⁻¹ • y) ≠ 0 := hxDomain.2
      rw [den_smul c (inv_pos.mpr (norm_pos_iff.mpr hy))] at hd
      exact hDomain ⟨hy, fun he => hd (by rw [he, mul_zero])⟩
    exact (contDiffAt_const.congr_of_eventuallyEq
      (liftedTwo_germ_off C hK hV i j hy hn)).contDiffWithinAt

run_cmd recordBoundary "ACTUAL_SMOOTH_ZERO_EXTENSION_ON_PUNCTURED_SPACE"

private def dir (i : Fin 4) (f : E4 → ℝ) (y : E4) : ℝ := fderiv ℝ f y (b₄ i)

private def exterior (T : RealTwo) (i j k : Fin 4) (y : E4) : ℝ :=
  dir i (T j k) y - dir j (T i k) y + dir k (T i j) y

private def realFlux (T : RealTwo) (u : S) : ℝ :=
  (u : E4) 0 * exterior T 1 2 3 u - (u : E4) 1 * exterior T 0 2 3 u +
    (u : E4) 2 * exterior T 0 1 3 u - (u : E4) 3 * exterior T 0 1 2 u

private theorem pairValue_derivative {F G H : E4 → E3} {y : E4}
    (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) (hH : DifferentiableAt ℝ H y) (v : E4) :
    fderiv ℝ (fun z => pairValue (F z) (G z) (H z)) y v =
      pairValue (fderiv ℝ F y v) (G y) (H y) +
      pairValue (F y) (fderiv ℝ G y v) (H y) +
      pairValue (F y) (G y) (fderiv ℝ H y v) := by
  let D := ![fderiv ℝ F y, fderiv ℝ G y, fderiv ℝ H y]
  have hD : HasFDerivAt (fun z => ![F z,G z,H z]) (ContinuousLinearMap.pi D) y := by
    apply hasFDerivAt_pi.2
    intro i
    fin_cases i
    · exact hF.hasFDerivAt
    · exact hG.hasFDerivAt
    · exact hH.hasFDerivAt
  have h := congrArg (fun L : E4 →L[ℝ] ℝ => L v)
    ((triple.hasFDerivAt ![F y,G y,H y]).comp y hD).fderiv
  refine h.trans ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply, Fin.sum_univ_three]
  change triple (Function.update ![F y,G y,H y] 0 (fderiv ℝ F y v)) +
      triple (Function.update ![F y,G y,H y] 1 (fderiv ℝ G y v)) +
      triple (Function.update ![F y,G y,H y] 2 (fderiv ℝ H y v)) = _
  have h₀ : Function.update ![F y,G y,H y] 0 (fderiv ℝ F y v) = ![fderiv ℝ F y v,G y,H y] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have h₁ : Function.update ![F y,G y,H y] 1 (fderiv ℝ G y v) = ![F y,fderiv ℝ G y v,H y] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have h₂ : Function.update ![F y,G y,H y] 2 (fderiv ℝ H y v) = ![F y,G y,fderiv ℝ H y v] := by
    funext i
    fin_cases i <;> simp [Function.update]
  rw [h₀, h₁, h₂]
  rfl

private def Hess (c : Bool) (y : E4) (i j : Fin 4) : E3 :=
  fderiv ℝ (fderiv ℝ (q c)) y (b₄ i) (b₄ j)

private theorem q_hess_symm {c : Bool} {y : E4} (hy : y ∈ domain c) (i j : Fin 4) :
    Hess c y i j = Hess c y j i :=
  (((q_smooth c) y hy).contDiffAt ((domain_open c).mem_nhds hy)).isSymmSndFDerivAt (by simp)
    (b₄ i) (b₄ j)

private theorem uncutTwo_dir {c : Bool} {V : E3 → E3} (hV : ContDiff ℝ ∞ V) {y : E4}
    (hy : y ∈ domain c) (i j k : Fin 4) :
    let L := fderiv ℝ (q c) y;
    let M := fderiv ℝ V (q c y);
    dir i (uncutTwo c V j k) y =
      pairValue (M (L (b₄ i))) (L (b₄ j)) (L (b₄ k)) +
      pairValue (V (q c y)) (Hess c y i j) (L (b₄ k)) +
      pairValue (V (q c y)) (L (b₄ j)) (Hess c y i k) := by
  let L := fderiv ℝ (q c) y
  let M := fderiv ℝ V (q c y)
  change dir i (uncutTwo c V j k) y = _
  have hyN := (domain_open c).mem_nhds hy
  have hqD : DifferentiableAt ℝ (q c) y :=
    (((q_smooth c) y hy).contDiffAt hyN).differentiableAt (by simp)
  have hLSmooth : ContDiffOn ℝ ∞ (fderiv ℝ (q c)) (domain c) :=
    (q_smooth c).fderiv_of_isOpen (domain_open c) (by simp)
  have hL : DifferentiableAt ℝ (fderiv ℝ (q c)) y :=
    ((hLSmooth y hy).contDiffAt hyN).differentiableAt (by simp)
  have hVAt : HasFDerivAt (fun z => V (q c z)) (M.comp L) y :=
    ((hV.differentiable (by simp) (q c y)).hasFDerivAt.comp y hqD.hasFDerivAt)
  have hD (l : Fin 4) : HasFDerivAt (fun z => fderiv ℝ (q c) z (b₄ l))
      ((ContinuousLinearMap.apply ℝ E3 (b₄ l)).comp (fderiv ℝ (fderiv ℝ (q c)) y)) y :=
    (ContinuousLinearMap.apply ℝ E3 (b₄ l)).hasFDerivAt.comp y hL.hasFDerivAt
  change fderiv ℝ (fun z => pairValue (V (q c z)) (fderiv ℝ (q c) z (b₄ j)) (fderiv ℝ (q c) z (b₄ k)))
    y (b₄ i) = _
  rw [pairValue_derivative hVAt.differentiableAt (hD j).differentiableAt (hD k).differentiableAt,
    hVAt.fderiv, (hD j).fderiv, (hD k).fderiv]
  rfl

private theorem rebuild₃ (x : E3) : (∑ i : Fin 3, x i • b₃ i) = x := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x

private theorem rebuild₄ (x : E4) : (∑ i : Fin 4, x i • b₄ i) = x := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x

private theorem vector_map_read (M : E3 →L[ℝ] E3) (x : E3) (i : Fin 3) :
    M x i = x 0 * M (b₃ 0) i + x 1 * M (b₃ 1) i + x 2 * M (b₃ 2) i := by
  let L := (coord₃ i).comp M
  change L x = _
  calc
    _ = L (∑ j : Fin 3, x j • b₃ j) := congrArg L (rebuild₃ x).symm
    _ = ∑ j : Fin 3, x j * M (b₃ j) i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul]
      rfl
    _ = _ := Fin.sum_univ_three _

set_option maxHeartbeats 350000 in
private theorem trace_triple (M : E3 →L[ℝ] E3) (v w z : E3) :
    pairValue (M v) w z - pairValue (M w) v z + pairValue (M z) v w =
      (∑ i : Fin 3, M (b₃ i) i) * pairValue v w z := by
  simp only [Fin.sum_univ_three, pairValue_formula,
    vector_map_read M v, vector_map_read M w, vector_map_read M z]
  ring

private theorem liftedThree_formula {c : Bool} {V : E3 → E3} (hV : ContDiff ℝ ∞ V) {y : E4}
    (hy : y ∈ domain c) (i j k : Fin 4) :
    let L := fderiv ℝ (q c) y;
    exterior (liftedTwo c V) i j k y =
      (∑ l : Fin 3, fderiv ℝ V (q c y) (b₃ l) l) *
        pairValue (L (b₄ i)) (L (b₄ j)) (L (b₄ k)) := by
  let L := fderiv ℝ (q c) y
  change exterior (liftedTwo c V) i j k y = _
  have hg (a b l : Fin 4) : dir a (liftedTwo c V b l) y = dir a (uncutTwo c V b l) y :=
    congrArg (fun F : E4 →L[ℝ] ℝ => F (b₄ a)) ((liftedTwo_germ_on V b l hy).fderiv_eq (𝕜 := ℝ))
  unfold exterior
  rw [hg, hg, hg, uncutTwo_dir hV hy, uncutTwo_dir hV hy, uncutTwo_dir hV hy]
  have hTrace := trace_triple (fderiv ℝ V (q c y))
    (fderiv ℝ (q c) y (b₄ i)) (fderiv ℝ (q c) y (b₄ j)) (fderiv ℝ (q c) y (b₄ k))
  rw [← hTrace]
  simp only [q_hess_symm hy j i, q_hess_symm hy k i, q_hess_symm hy k j, pairValue_formula]
  ring

run_cmd recordBoundary "EXTERIOR_PULLBACK_CANCELLATION_OF_MIXED_HESSIANS"

private def inverseRows (L : E4 →L[ℝ] E3) (u : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => Fin.cases (u j) (fun n : Fin 3 => L (b₄ j) n) i

run_cmd recordBoundary "CHECK_INVERSE_ROW_MINOR"
set_option maxHeartbeats 280000 in
private theorem inverse_row_minor (L : E4 →L[ℝ] E3) (u : E4) (i : Fin 4) :
    ((inverseRows L u).submatrix Fin.succ i.succAbove).det =
      triple (fun j : Fin 3 => L (b₄ (i.succAbove j))) := by
  let M := (inverseRows L u).submatrix Fin.succ i.succAbove
  have hm : M.transpose = Matrix.of (fun j k : Fin 3 => L (b₄ (i.succAbove j)) k) := by
    ext j k
    rfl
  exact (Matrix.det_transpose M).symm.trans
    (congrArg (fun m : Matrix (Fin 3) (Fin 3) ℝ => m.det) hm)

run_cmd recordBoundary "CHECK_INVERSEROWS_EXPAND"
set_option maxHeartbeats 280000 in
private theorem inverseRows_expand (L : E4 →L[ℝ] E3) (u : E4) :
    (inverseRows L u).det =
      u 0 * pairValue (L (b₄ 1)) (L (b₄ 2)) (L (b₄ 3)) -
      u 1 * pairValue (L (b₄ 0)) (L (b₄ 2)) (L (b₄ 3)) +
      u 2 * pairValue (L (b₄ 0)) (L (b₄ 1)) (L (b₄ 3)) -
      u 3 * pairValue (L (b₄ 0)) (L (b₄ 1)) (L (b₄ 2)) := by
  have hRows (i : Fin 4) :
      (fun j : Fin 3 => L (b₄ (i.succAbove j))) =
        ![L (b₄ (i.succAbove 0)),L (b₄ (i.succAbove 1)),L (b₄ (i.succAbove 2))] := by
    funext j
    fin_cases j <;> rfl
  have hMinor (i : Fin 4) :
      ((inverseRows L u).submatrix Fin.succ i.succAbove).det =
        pairValue (L (b₄ (i.succAbove 0))) (L (b₄ (i.succAbove 1))) (L (b₄ (i.succAbove 2))) := by
    rw [inverse_row_minor, hRows]
    rfl
  have h00 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := by decide
  have h01 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide
  have h02 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h10 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have h11 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide
  have h12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h20 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have h21 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have h22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h30 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have h31 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have h32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [hMinor, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  norm_num [inverseRows]
  all_goals ring

private theorem column_read (L : E4 →L[ℝ] E3) (v : E4) (i : Fin 3) :
    (∑ j : Fin 4, L (b₄ j) i * v j) = L v i := by
  let D := (coord₃ i).comp L
  calc
    _ = ∑ j : Fin 4, D (v j • b₄ j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul]
      exact mul_comm _ _
    _ = D (∑ j : Fin 4, v j • b₄ j) := (map_sum D _ _).symm
    _ = _ := congrArg D (rebuild₄ v)

run_cmd recordBoundary "CHECK_INVERSEROWS_DET_TIMES_SCALE"
set_option maxHeartbeats 280000 in
private theorem inverseRows_det_times_scale {c : Bool} (C : OriginalChart c) (x : E3) :
    (inverseRows (fderiv ℝ (q c) (C.e x : E4)) (C.e x : E4)).det * scale x^3 = 1 := by
  let u : E4 := (C.e x : E4)
  let L := fderiv ℝ (q c) u
  let col : Fin 4 → E4 := Fin.cases u (fun i : Fin 3 => fderiv ℝ (A c) x (b₃ i))
  let W := inverseRows L u
  let M := orientedMatrix c x
  have hM (i j : Fin 4) : M i j = col j i := by
    change (Fin.cases (motive := fun _ => E4) (A c x)
        (fun l => fderiv ℝ (A c) x (b₃ l)) j) i =
      (Fin.cases (motive := fun _ => E4) (C.e x : E4)
        (fun l => fderiv ℝ (A c) x (b₃ l)) j) i
    rw [C.value]
  have h00 : (W * M) 0 0 = 1 := by
    rw [Matrix.mul_apply]
    change (∑ j : Fin 4, u j * M j 0) = 1
    simp_rw [hM]
    change (∑ j : Fin 4, u j * u j) = 1
    have h : ‖u‖^2 = 1 := by
      change ‖(C.e x : E4)‖^2 = 1
      rw [unit_norm (C.e x), one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa only [pow_two] using h
  have hb (i : Fin 3) (j : Fin 4) : (W * M) i.succ j = L (col j) i := by
    rw [Matrix.mul_apply]
    change (∑ k : Fin 4, L (b₄ k) i * M k j) = _
    simp_rw [hM]
    exact column_read L (col j) i
  have h0 (i : Fin 3) : (W * M) i.succ 0 = 0 := by
    rw [hb]
    change L u i = 0
    have hu : u ∈ domain c := by
      change (C.e x : E4) ∈ domain c
      rw [C.value]
      exact A_in_domain C x
    have hh : L u = 0 := q_derivative_radial hu
    rw [hh]
    rfl
  have hs (i j : Fin 3) : (W * M) i.succ j.succ = b₃ j i := by
    rw [hb]
    change (fderiv ℝ (q c) (C.e x : E4) (fderiv ℝ (A c) x (b₃ j))) i = _
    rw [C.value, q_derivative_on_tangent C]
  have hTri : (W * M).IsUpperTriangular := by
    intro i j
    refine Fin.cases ?_ (fun r => ?_) i
    · intro hij
      exact (not_lt_of_ge (Fin.zero_le j) hij).elim
    · refine Fin.cases (fun _ => h0 r) (fun s => ?_) j
      intro hij
      rw [hs]
      have hrs : s ≠ r := ne_of_lt (Fin.succ_lt_succ_iff.mp hij)
      simp [b₃, Ne.symm hrs]
  have hDiag (i : Fin 4) : (W * M) i i = 1 := by
    refine Fin.cases h00 (fun j => ?_) i
    rw [hs]
    simp [b₃]
  have hDet : (W*M).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hTri]
    simp_rw [hDiag]
    simp
  have hW := Matrix.det_mul W M
  have hMd : M.det = scale x^3 := C.positive_det x
  rw [hDet, hMd] at hW
  exact hW.symm

run_cmd recordBoundary "ACTUAL_POSITIVE_CHART_DETERMINANT_COFACTOR_FLUX"

private def vectorOf (V : Fin 3 → E3 → ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 (fun j => V j x)

private theorem vectorOf_smooth {V : Fin 3 → E3 → ℝ} (hV : ∀ i, ContDiff ℝ ∞ (V i)) :
    ContDiff ℝ ∞ (vectorOf V) := contDiff_piLp' 2 hV

private theorem vectorOf_derivative {V : Fin 3 → E3 → ℝ} (hV : ∀ i, ContDiff ℝ ∞ (V i))
    (x : E3) (i : Fin 3) :
    (fderiv ℝ (vectorOf V) x (b₃ i)) i = fderiv ℝ (V i) x (b₃ i) := by
  have h := (((coord₃ i).hasFDerivAt).comp x
    (((vectorOf_smooth hV).differentiable (by simp) x).hasFDerivAt)).fderiv
  exact (congrArg (fun D : E3 →L[ℝ] ℝ => D (b₃ i)) h).symm

run_cmd recordBoundary "CHECK_CHART_HAS_REAL_PRIMITIVE"
set_option maxHeartbeats 280000 in
private theorem chart_has_real_primitive {c : Bool} (C : OriginalChart c) (f : S → ℝ)
    (hSmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hSupport : tsupport f ⊆ chartTarget c)
    (hMass : (∫ u : S, f u ∂σ) = 0) :
    ∃ T : RealTwo, (∀ i j, ContDiffOn ℝ ∞ (T i j) P) ∧
      (∀ i j y, T i j y = -T j i y) ∧ ∀ u : S, realFlux T u = f u := by
  let F := chartDensity C f
  have hF : ContDiff ℝ ∞ F := chartDensity_smooth C hSmooth
  have hFc : HasCompactSupport F := chartDensity_compact C f hSupport
  have hFmass : (∫ x, F x ∂(volume : Measure E3)) = 0 := (chartDensity_mass C hSmooth).trans hMass
  obtain ⟨V, hV, hDiv⟩ :=
    ZeroIntegralSmoothThreeDensityHasACompactlySupportedPrimitive.zero_integral_smooth_three_density_has_a_compactly_supported_primitive
      F hF hFc hFmass
  let K := ⋃ i : Fin 3, tsupport (V i)
  have hK : IsCompact K := isCompact_iUnion fun i => (hV i).2
  let U := vectorOf V
  have hU : ContDiff ℝ ∞ U := vectorOf_smooth (fun i => (hV i).1)
  have hKzero : ∀ x ∉ K, U x = 0 := by
    intro x hx
    apply WithLp.ofLp_injective 2
    funext i
    change V i x = 0
    by_contra h
    exact hx (Set.mem_iUnion.2 ⟨i, subset_tsupport (V i) h⟩)
  have hDivU (x : E3) : (∑ i : Fin 3, fderiv ℝ U x (b₃ i) i) = F x := by
    change (∑ i : Fin 3, fderiv ℝ (vectorOf V) x (b₃ i) i) = F x
    simp_rw [vectorOf_derivative (fun i => (hV i).1) x]
    exact hDiv x
  refine ⟨liftedTwo c U, liftedTwo_smooth C hK hKzero hU, liftedTwo_skew c U, ?_⟩
  intro u
  by_cases hu : u ∈ chartTarget c
  · let x := C.e.symm u
    have hx : C.e x = u := C.e.right_inv (C.target.symm ▸ hu)
    have hq : q c (u : E4) = x := by
      rw [← hx, C.value, q_A C]
    have hd := (unit_domain_iff c u).2 hu
    let L := fderiv ℝ (q c) (u : E4)
    have hInv : (inverseRows L (u : E4)).det * scale x^3 = 1 := by
      have h := inverseRows_det_times_scale C x
      rw [hx] at h
      exact h
    unfold realFlux
    simp only [liftedThree_formula hU hd, hDivU, hq]
    change (u : E4) 0 * (F x * pairValue (L (b₄ 1)) (L (b₄ 2)) (L (b₄ 3))) -
      (u : E4) 1 * (F x * pairValue (L (b₄ 0)) (L (b₄ 2)) (L (b₄ 3))) +
      (u : E4) 2 * (F x * pairValue (L (b₄ 0)) (L (b₄ 1)) (L (b₄ 3))) -
      (u : E4) 3 * (F x * pairValue (L (b₄ 0)) (L (b₄ 1)) (L (b₄ 2))) = f u
    calc
      _ = ((inverseRows L (u : E4)).det * scale x^3) * f u := by
        have hValue : F x = scale x^3 * f u := by
          change scale x^3 * f (C.e x) = _
          rw [hx]
        rw [inverseRows_expand, hValue]
        ring
      _ = _ := by rw [hInv, one_mul]
  · have hn : normalized (u : E4) ∉ (fun x => (C.e x : E4)) '' K := by
      rintro ⟨x, _, h⟩
      have hUnit : normalized (u : E4) = (u : E4) := by simp [normalized, unit_norm u]
      have hx : C.e x = u := Subtype.ext (h.trans hUnit)
      apply hu
      rw [← C.target, ← hx]
      exact C.e.map_source (C.source.symm ▸ Set.mem_univ x)
    have hD (i j k : Fin 4) : dir i (liftedTwo c U j k) u = 0 := by
      unfold dir
      rw [(liftedTwo_germ_off C hK hKzero j k (unit_ne_zero u) hn).fderiv_eq (𝕜 := ℝ)]
      have hz : fderiv ℝ (fun _ : E4 => (0 : ℝ)) (u : E4) = 0 :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (u : E4)).fderiv
      rw [hz]
      rfl
    have hf : f u = 0 := by
      by_contra hne
      exact hu (hSupport (subset_tsupport f hne))
    simp [realFlux, exterior, hD, hf]

run_cmd recordBoundary "B805_COMPACT_PRIMITIVE_GIVES_ACTUAL_CHART_DENSITY"

private theorem realFlux_add {T U : RealTwo}
    (hT : ∀ i j, ContDiffOn ℝ ∞ (T i j) P) (hU : ∀ i j, ContDiffOn ℝ ∞ (U i j) P) (u : S) :
    realFlux (fun i j x => T i j x + U i j x) u = realFlux T u + realFlux U u := by
  have hu : (u : E4) ∈ P := unit_ne_zero u
  have hd (i j k : Fin 4) :
      dir i (fun x => T j k x + U j k x) u = dir i (T j k) u + dir i (U j k) u := by
    have h₁ : DifferentiableAt ℝ (T j k) (u : E4) :=
      (((hT j k) _ hu).contDiffAt (isOpen_P.mem_nhds hu)).differentiableAt (by simp)
    have h₂ : DifferentiableAt ℝ (U j k) (u : E4) :=
      (((hU j k) _ hu).contDiffAt (isOpen_P.mem_nhds hu)).differentiableAt (by simp)
    exact congrArg (fun D : E4 →L[ℝ] ℝ => D (b₄ i)) (h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv
  simp only [realFlux, exterior, hd]
  ring

private theorem real_primitive (a : S → ℝ) (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a)
    (hMass : (∫ u : S, a u ∂σ) = 0) :
    ∃ T : RealTwo, (∀ i j, ContDiffOn ℝ ∞ (T i j) P) ∧
      (∀ i j y, T i j y = -T j i y) ∧ ∀ u : S, realFlux T u = a u := by
  obtain ⟨C₀⟩ := originalChart_nonempty false
  obtain ⟨C₁⟩ := originalChart_nonempty true
  obtain ⟨T₀, h₀, hsk₀, hf₀⟩ := chart_has_real_primitive C₀ (chartPiece a false)
    (chartPiece_smooth ha false) (chartPiece_support a false) (chartPiece_mass ha false)
  obtain ⟨T₁, h₁, hsk₁, hf₁⟩ := chart_has_real_primitive C₁ (chartPiece a true)
    (chartPiece_smooth ha true) (chartPiece_support a true) (chartPiece_mass ha true)
  refine ⟨fun i j y => T₀ i j y + T₁ i j y, fun i j => (h₀ i j).add (h₁ i j), ?_, ?_⟩
  · intro i j y
    change T₀ i j y + T₁ i j y = -(T₀ j i y + T₁ j i y)
    rw [hsk₀ i j y, hsk₁ i j y, neg_add_rev, add_comm]
  · intro u
    rw [realFlux_add h₀ h₁, hf₀, hf₁, chartPiece_sum ha hMass]

private def complexify (T : RealTwo) (i j : Fin 4) (y : E4) : ℂ := (T i j y : ℂ)

run_cmd recordBoundary "CHECK_COMPLEXIFY_DIR"
set_option maxHeartbeats 280000 in
private theorem complexify_dir {T : RealTwo}
    (hT : ∀ i j, ContDiffOn ℝ ∞ (T i j) P) (u : S) (i j k : Fin 4) :
    fderiv ℝ (complexify T j k) u (b₄ i) = (dir i (T j k) u : ℂ) := by
  have hu : (u : E4) ∈ P := unit_ne_zero u
  have hD : DifferentiableAt ℝ (T j k) (u : E4) :=
    (((hT j k) _ hu).contDiffAt (isOpen_P.mem_nhds hu)).differentiableAt (by simp)
  exact congrArg (fun L : E4 →L[ℝ] ℂ => L (b₄ i))
    (Complex.ofRealCLM.hasFDerivAt.comp (u : E4) hD.hasFDerivAt).fderiv


run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_quaternion_sphere_zero_mass_density_is_an_exact_three_form :
let E4 := S4StereographicMetric.E4;
let S := ↥(Metric.sphere (0 : E4) 1);
let σ := (volume : Measure E4).toSphere;
let b := S4StereographicMetric.basis;
let O := {x : E4 | x ≠ 0};
∀ (a : S → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a →
  (∫ u : S, a u ∂σ) = 0 →
  ∃ T : Fin 4 → Fin 4 → E4 → ℂ,
    (∀ i j, ContDiffOn ℝ ∞ (T i j) O) ∧
    (∀ i j : Fin 4, ∀ x ∈ O, T i j x = -T j i x) ∧
    let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
    let dT := fun (i j k : Fin 4) (x : E4) =>
      dc i (T j k) x - dc j (T i k) x + dc k (T i j) x;
    ∀ u : S,
      ((u : E4) 0 : ℂ) * dT 1 2 3 u - ((u : E4) 1 : ℂ) * dT 0 2 3 u +
        ((u : E4) 2 : ℂ) * dT 0 1 3 u - ((u : E4) 3 : ℂ) * dT 0 1 2 u = (a u : ℂ)
:= by
  run_tac do liftM (recordBoundary "EXACT_PUBLIC_PROOF_ENTER")
  intro E4 S σ b O a ha hMass
  obtain ⟨T, hT, hSkew, hFlux⟩ := real_primitive a ha hMass
  refine ⟨complexify T, (fun i j => Complex.ofRealCLM.contDiff.comp_contDiffOn (hT i j)), ?_, ?_⟩
  · intro i j y _
    change (T i j y : ℂ) = -(T j i y : ℂ)
    simpa only [Complex.ofReal_neg] using congrArg Complex.ofReal (hSkew i j y)
  · intro dc dT u
    have hd (i j k : Fin 4) : dT i j k u = (exterior T i j k u : ℂ) := by
      change fderiv ℝ (complexify T j k) u (b₄ i) - fderiv ℝ (complexify T i k) u (b₄ j) +
        fderiv ℝ (complexify T i j) u (b₄ k) = _
      rw [complexify_dir hT, complexify_dir hT, complexify_dir hT]
      simp only [exterior, Complex.ofReal_add, Complex.ofReal_sub]
    simp only [hd]
    simpa only [realFlux, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] using
      congrArg Complex.ofReal (hFlux u)


run_cmd recordBoundary "ORIGINAL_AMBIENT_EXACT_DENSITY_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.ExactZeroMassDensityOnOriginalQuaternionSphere
