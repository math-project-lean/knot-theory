import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisTubeRoundMeasure

noncomputable section
open Set Function MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators Real InnerProductSpace _root_.Topology Matrix ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisAreaInItsTwoOrientedDisks

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B777:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f52cda30bf73_B777_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Space := S4StereographicMetric.E4
private abbrev Ambient := S4StereographicMetric.E5
private abbrev Sphere := S4StereographicMetric.S4

private def planeEmbed (u : Plane) : Space := !₂[u 0,u 1,0,0]
private def planeReflect (u : Plane) : Plane := !₂[-u 0,u 1]

private theorem embed_norm_sq (u : Plane) : ‖planeEmbed u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_four, Fin.sum_univ_two]
  change (u 0)^2 + (u 1)^2 + (0 : ℝ)^2 + (0 : ℝ)^2 = (u 0)^2 + (u 1)^2
  ring

private theorem embed_continuous : Continuous planeEmbed := by
  have h : Continuous (fun u : Plane => (![u 0,u 1,0,0] : Fin 4 → ℝ)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Plane →L[ℝ] ℝ).continuous
    · exact (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Plane →L[ℝ] ℝ).continuous
    · exact continuous_const
    · exact continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp h

private theorem reflect_norm (u : Plane) : ‖planeReflect u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two]
  change (-(u 0))^2 + (u 1)^2 = (u 0)^2 + (u 1)^2
  ring

private theorem reflect_involutive (u : Plane) : planeReflect (planeReflect u) = u := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change -(-(u 0)) = u 0
    exact neg_neg _
  · rfl

private def reflectCLM : Plane →L[ℝ] Plane :=
  ({ toFun := planeReflect
     map_add' := fun x y => by
       apply WithLp.ofLp_injective 2
       funext i
       fin_cases i
       · change -(x 0 + y 0) = -(x 0) + -(y 0)
         ring
       · rfl
     map_smul' := fun r u => by
       apply WithLp.ofLp_injective 2
       funext i
       fin_cases i
       · change -(r * u 0) = r * (-(u 0))
         ring
       · rfl } : Plane →ₗ[ℝ] Plane).toContinuousLinearMap

private def transition (u : Plane) : Plane := (‖u‖ ^ 2)⁻¹ • planeReflect u

private theorem transition_norm (u : Plane) (hu : u ≠ 0) : ‖transition u‖ = ‖u‖⁻¹ := by
  have hn := norm_ne_zero_iff.mpr hu
  rw [transition, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), reflect_norm]
  field_simp

private theorem transition_norm_sq (u : Plane) (hu : u ≠ 0) :
    ‖transition u‖ ^ 2 = (‖u‖ ^ 2)⁻¹ := by
  rw [transition_norm u hu, inv_pow]

private theorem transition_involutive (u : Plane) (hu : u ≠ 0) : transition (transition u) = u := by
  have hReflect : planeReflect (transition u) = (‖u‖ ^ 2)⁻¹ • u := by
    change reflectCLM ((‖u‖ ^ 2)⁻¹ • planeReflect u) = _
    rw [map_smul]
    change (‖u‖ ^ 2)⁻¹ • planeReflect (planeReflect u) = _
    rw [reflect_involutive]
  change (‖transition u‖ ^ 2)⁻¹ • planeReflect (transition u) = u
  rw [transition_norm_sq u hu, hReflect, smul_smul, inv_inv,
    mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)), one_smul]

private theorem infinity_on_axis (u : Plane) :
    S4StereographicMetric.sphereMap true (planeEmbed u) ∈ RoundS4CyclicGeometry.axis := by
  constructor <;> change 2 * (0 : ℝ) / S4StereographicMetric.denominator (planeEmbed u) = 0 <;> simp

private theorem zero_head (u : Plane) :
    ((S4StereographicMetric.sphereMap false (planeEmbed u) : Ambient) 0) =
      (1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2) := by
  change (1 - ‖planeEmbed u‖ ^ 2) / (1 + ‖planeEmbed u‖ ^ 2) = _
  rw [embed_norm_sq]

private theorem infinity_head (u : Plane) :
    ((S4StereographicMetric.sphereMap true (planeEmbed u) : Ambient) 0) =
      (‖u‖ ^ 2 - 1) / (1 + ‖u‖ ^ 2) := by
  change (‖planeEmbed u‖ ^ 2 - 1) / (1 + ‖planeEmbed u‖ ^ 2) = _
  rw [embed_norm_sq]

private theorem transition_is_actual (u : Plane) (hu : u ≠ 0) :
    S4StereographicMetric.sphereMap true (planeEmbed (transition u)) =
      S4StereographicMetric.sphereMap false (planeEmbed u) := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  have hd : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hi : (1 + (‖u‖ ^ 2)⁻¹ : ℝ) ≠ 0 := by positivity
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change ((S4StereographicMetric.sphereMap true (planeEmbed (transition u)) : Ambient) 0) =
      ((S4StereographicMetric.sphereMap false (planeEmbed u) : Ambient) 0)
    rw [infinity_head, zero_head, transition_norm_sq u hu]
    field_simp; ring
  · change 2 * (-(transition u 0)) / (1 + ‖planeEmbed (transition u)‖ ^ 2) =
      2 * u 0 / (1 + ‖planeEmbed u‖ ^ 2)
    simp only [embed_norm_sq, transition_norm_sq u hu]
    change 2 * (-((‖u‖ ^ 2)⁻¹ * -(u 0))) / (1 + (‖u‖ ^ 2)⁻¹) =
      2 * u 0 / (1 + ‖u‖ ^ 2)
    field_simp; ring
  · change 2 * (transition u 1) / (1 + ‖planeEmbed (transition u)‖ ^ 2) =
      2 * u 1 / (1 + ‖planeEmbed u‖ ^ 2)
    simp only [embed_norm_sq, transition_norm_sq u hu]
    change 2 * ((‖u‖ ^ 2)⁻¹ * u 1) / (1 + (‖u‖ ^ 2)⁻¹) = 2 * u 1 / (1 + ‖u‖ ^ 2)
    field_simp; ring
  · change 2 * (0 : ℝ) / (1 + ‖planeEmbed (transition u)‖ ^ 2) =
      2 * (0 : ℝ) / (1 + ‖planeEmbed u‖ ^ 2)
    simp
  · change 2 * (0 : ℝ) / (1 + ‖planeEmbed (transition u)‖ ^ 2) =
      2 * (0 : ℝ) / (1 + ‖planeEmbed u‖ ^ 2)
    simp

run_cmd recordBoundary "ORIGINAL_REFLECTED_COORDINATE_TRANSITION_CHECKED"

private def transitionDerivative (u : Plane) : Plane →L[ℝ] Plane :=
  (‖u‖ ^ 2)⁻¹ • reflectCLM +
    ((-((‖u‖ ^ 2)^2)⁻¹) • (((2 : ℕ) • innerSL ℝ u).comp
      (ContinuousLinearMap.id ℝ Plane))).smulRight (planeReflect u)

private theorem transition_hasFDeriv (u : Plane) (hu : u ≠ 0) :
    HasFDerivAt transition (transitionDerivative u) u := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  have hinv := (hasDerivAt_inv hn).comp_hasFDerivAt u (hasFDerivAt_id (𝕜 := ℝ) u).norm_sq
  exact hinv.smul reflectCLM.hasFDerivAt

private theorem transition_derivative_apply (u v : Plane) :
    transitionDerivative u v = (‖u‖ ^ 2)⁻¹ • planeReflect v +
      ((-((‖u‖ ^ 2)^2)⁻¹ * 2) * inner ℝ u v) • planeReflect u := by
  simp only [transitionDerivative, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  congr 1
  rw [two_nsmul]
  ring_nf

private theorem reflect_first (v : Plane) : planeReflect v 0 = -(v 0) := rfl
private theorem reflect_second (v : Plane) : planeReflect v 1 = v 1 := rfl

private theorem transition_det (u : Plane) (hu : u ≠ 0) :
    (fderiv ℝ transition u).det = (‖u‖ ^ 4)⁻¹ := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let A := LinearMap.toMatrix b b (transitionDerivative u).toLinearMap
  have hEntry (i j : Fin 2) :
      A i j = (‖u‖ ^ 2)⁻¹ * (planeReflect (EuclideanSpace.single j 1)) i +
        ((-((‖u‖ ^ 2)^2)⁻¹ * 2) * u j) * planeReflect u i := by
    dsimp only [A, b]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    have hh := congrArg (fun v : Plane => v i) (transition_derivative_apply u (EuclideanSpace.single j 1))
    change (transitionDerivative u (EuclideanSpace.single j 1)) i =
      (‖u‖ ^ 2)⁻¹ * (planeReflect (EuclideanSpace.single j 1)) i +
        ((-((‖u‖ ^ 2)^2)⁻¹ * 2) * inner ℝ u (EuclideanSpace.single j 1)) * planeReflect u i at hh
    simpa [EuclideanSpace.inner_single_right] using hh
  rw [(transition_hasFDeriv u hu).fderiv]
  change LinearMap.det (transitionDerivative u).toLinearMap = _
  rw [← LinearMap.det_toMatrix b]
  change A.det = _
  rw [Matrix.det_fin_two, hEntry 0 0, hEntry 1 1, hEntry 0 1, hEntry 1 0]
  norm_num [reflect_first, reflect_second, PiLp.single_apply]
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  have hsum : ‖u‖ ^ 2 = (u 0)^2 + (u 1)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hs : (u 0)^2 + (u 1)^2 ≠ 0 := hsum ▸ hn
  rw [show ‖u‖ ^ 4 = (‖u‖ ^ 2)^2 by ring, hsum]
  field_simp; ring

run_cmd recordBoundary "REFLECTED_INVERSION_JACOBIAN_CHECKED"

private def outer : Set Plane := {u | 1 < ‖u‖}
private def innerDisk : Set Plane := {u | ‖u‖ < 1 ∧ u ≠ 0}
private def closedDisk : Set Plane := Metric.closedBall 0 1

private theorem outer_nonzero {u : Plane} (hu : u ∈ outer) : u ≠ 0 := by
  rintro rfl
  norm_num [outer] at hu

private theorem outer_is_compl : outer = closedDiskᶜ := by
  ext u
  simp [outer, closedDisk, Metric.mem_closedBall, dist_zero_right]

private theorem innerDisk_measurable : MeasurableSet innerDisk := by
  have h : {u : Plane | ‖u‖ < 1} = Metric.ball 0 1 := by
    ext u
    simp [Metric.mem_ball, dist_zero_right]
  change MeasurableSet ({u : Plane | ‖u‖ < 1} ∩ ({0} : Set Plane)ᶜ)
  rw [h]
  exact Metric.isOpen_ball.measurableSet.inter (measurableSet_singleton 0).compl

private theorem transition_outer_image : transition '' outer = innerDisk := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hne := outer_nonzero hu
    have hPos := norm_pos_iff.mpr hne
    change ‖transition u‖ < 1 ∧ transition u ≠ 0
    rw [transition_norm u hne, ← one_div]
    refine ⟨(div_lt_iff₀ hPos).mpr ?_, ?_⟩
    · change 1 < ‖u‖ at hu
      simpa only [one_mul] using hu
    · intro hz
      have hh := transition_norm u hne
      rw [hz,norm_zero] at hh
      exact (inv_ne_zero (ne_of_gt hPos)) hh.symm
  · intro hv
    have hv' : ‖v‖ < 1 ∧ v ≠ 0 := hv
    refine ⟨transition v, ?_, transition_involutive v hv'.2⟩
    change 1 < ‖transition v‖
    rw [transition_norm v hv'.2, ← one_div]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hv'.2)).mpr (by simpa only [one_mul] using hv'.1)

private theorem transition_injOn_outer : InjOn transition outer := by
  intro x hx y hy hxy
  exact (transition_involutive x (outer_nonzero hx)).symm.trans
    ((congrArg transition hxy).trans (transition_involutive y (outer_nonzero hy)))

private def weight (u : Plane) : ℝ := (S4StereographicMetric.conformalFactor (planeEmbed u))^2
private def axisDensity (u : Plane) : ℝ≥0∞ := ENNReal.ofReal (weight u)
private def axisPlaneMeasure : Measure Plane := (volume : Measure Plane).withDensity axisDensity

private theorem weight_value (u : Plane) : weight u = (2 / (1 + ‖u‖ ^ 2))^2 := by
  change (2 / (1 + ‖planeEmbed u‖ ^ 2))^2 = _
  rw [embed_norm_sq]

private theorem density_measurable : Measurable axisDensity := by
  have h : weight = (fun u : Plane => (2 / (1 + ‖u‖ ^ 2))^2) := funext weight_value
  unfold axisDensity
  rw [h]
  fun_prop

private theorem jacobian_weight (u : Plane) (hu : u ≠ 0) :
    |(fderiv ℝ transition u).det| * weight (transition u) = weight u := by
  rw [transition_det u hu, abs_of_nonneg (by positivity), weight_value (transition u), weight_value u,
    transition_norm_sq u hu, show ‖u‖ ^ 4 = (‖u‖ ^ 2)^2 by ring]
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  have hd : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hi : (1 + (‖u‖ ^ 2)⁻¹ : ℝ) ≠ 0 := by positivity
  field_simp; ring

private theorem chart_outer_transport {Axis : Type} [MeasurableSpace Axis]
    (az ai : Plane → Axis) (haz : Measurable az) (hai : Measurable ai)
    (hchart : ∀ u ∈ outer, ai (transition u) = az u) :
    Measure.map az (axisPlaneMeasure.restrict outer) =
      Measure.map ai (axisPlaneMeasure.restrict innerDisk) := by
  have ho : MeasurableSet outer :=
    outer_is_compl.symm ▸ Metric.isClosed_closedBall.measurableSet.compl
  have hD := density_measurable
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg haz, lintegral_map hg hai]
  unfold axisPlaneMeasure
  rw [restrict_withDensity ho axisDensity, restrict_withDensity innerDisk_measurable axisDensity]
  have hgz : Measurable (fun u : Plane => g (az u)) := hg.comp haz
  have hgi : Measurable (fun u : Plane => g (ai u)) := hg.comp hai
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hgz,
      lintegral_withDensity_eq_lintegral_mul _ hD hgi]
  change (∫⁻ u in outer, axisDensity u * g (az u)) =
    ∫⁻ v in innerDisk, axisDensity v * g (ai v)
  rw [← transition_outer_image]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure Plane) ho
    (fun u hu => (transition_hasFDeriv u (outer_nonzero hu)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    transition_injOn_outer (fun v => axisDensity v * g (ai v))]
  apply setLIntegral_congr_fun ho
  intro u hu
  change axisDensity u * g (az u) =
    ENNReal.ofReal |(fderiv ℝ transition u).det| * (axisDensity (transition u) * g (ai (transition u)))
  rw [hchart u hu, ← mul_assoc]
  congr 1
  change ENNReal.ofReal (weight u) =
    ENNReal.ofReal |(fderiv ℝ transition u).det| * ENNReal.ofReal (weight (transition u))
  rw [← ENNReal.ofReal_mul (abs_nonneg _), jacobian_weight u (outer_nonzero hu)]

private theorem circle_null :
    axisPlaneMeasure (Metric.sphere (0 : Plane) 1) = 0 :=
  withDensity_absolutelyContinuous (volume : Measure Plane) axisDensity
    (Measure.addHaar_sphere (volume : Measure Plane) 0 1)

private theorem plane_point_null : axisPlaneMeasure ({0} : Set Plane) = 0 :=
  withDensity_absolutelyContinuous (volume : Measure Plane) axisDensity (measure_singleton 0)

private theorem inner_and_closed_restrict :
    axisPlaneMeasure.restrict innerDisk = axisPlaneMeasure.restrict closedDisk := by
  have hNull :
      axisPlaneMeasure (Metric.sphere (0 : Plane) 1 ∪ ({0} : Set Plane)) = 0 :=
    measure_union_null circle_null plane_point_null
  apply Measure.restrict_congr_set
  filter_upwards [compl_mem_ae_iff.mpr hNull] with u hu
  have hne : u ≠ 0 := fun h => hu (Or.inr (by simpa using h))
  have hs : ‖u‖ ≠ 1 := fun h => hu (Or.inl (by simpa [Metric.mem_sphere, dist_zero_right] using h))
  apply propext
  change (‖u‖ < 1 ∧ u ≠ 0) ↔ u ∈ Metric.closedBall 0 1
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun h => h.1.le, fun h => ⟨lt_of_le_of_ne h hs, hne⟩⟩

run_cmd recordBoundary "ACTUAL_WEIGHTED_OUTSIDE_TRANSPORT_CHECKED"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_fixed_axis_area_is_its_two_oriented_disk_measures :
let E2 := EuclideanSpace ℝ (Fin 2);
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let S4 := S4StereographicMetric.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let emb := fun u : E2 => (!₂[u 0,u 1,0,0] : E4);
let reflect := fun u : E2 => (!₂[-u 0,u 1] : E2);
let disk := Metric.closedBall (0 : E2) 1;
let density := fun u : E2 => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb u))^2);
let full := (volume : Measure E2).withDensity density;
let diskMeasure := ((volume : Measure E2).restrict disk).withDensity density;
∀ axChart : E2 → Axis,
  (∀ u : E2, (axChart u : S4) = S4StereographicMetric.sphereMap false (emb u)) →
  Measurable axChart →
  let area := Measure.map axChart full;
  ∃ axInfinity : E2 → Axis,
    (∀ u : E2, (axInfinity u : S4) = S4StereographicMetric.sphereMap true (emb u)) ∧
    Measurable axInfinity ∧
    (∀ u : E2, u ∈ disk ↔ 0 ≤ ((axChart u : S4) : E5) 0) ∧
    (∀ u : E2, u ∈ disk ↔ ((axInfinity u : S4) : E5) 0 ≤ 0) ∧
    (∀ u : E2, ‖u‖ = 1 → axInfinity (reflect u) = axChart u) ∧
    area {x : Axis | ((x : S4) : E5) 0 = 0} = 0 ∧
    area = Measure.map axChart diskMeasure + Measure.map axInfinity diskMeasure
:= by
  run_tac do liftM (recordBoundary "EXACT_PUBLIC_PROOF_ENTER")
  intro E2 E4 E5 S4 Axis
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  intro emb reflect disk density full diskMeasure axChart hChart hMeas area
  let axInfinity : Plane → Axis := fun u =>
    ⟨S4StereographicMetric.sphereMap true (planeEmbed u), infinity_on_axis u⟩
  have hCont : Continuous (fun u => S4StereographicMetric.sphereMap true (planeEmbed u)) :=
    (S4StereographicMetric.sphereMap_smooth true 0).continuous.comp embed_continuous
  have hInfinity : Measurable axInfinity := hCont.measurable.subtype_mk
  have hNorth (u : Plane) : u ∈ disk ↔ 0 ≤ ((axChart u : S4) : E5) 0 := by
    rw [hChart u]
    change u ∈ Metric.closedBall 0 1 ↔
      0 ≤ (S4StereographicMetric.sphereMap false (planeEmbed u) : Ambient) 0
    rw [zero_head, Metric.mem_closedBall, dist_zero_right, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg u) (show 0 ≤ (1 : ℝ) by norm_num)).symm
  have hSouth (u : Plane) : u ∈ disk ↔ ((axInfinity u : S4) : E5) 0 ≤ 0 := by
    change u ∈ Metric.closedBall 0 1 ↔
      (S4StereographicMetric.sphereMap true (planeEmbed u) : Ambient) 0 ≤ 0
    rw [infinity_head, Metric.mem_closedBall, dist_zero_right, div_le_iff₀ (by positivity), zero_mul, sub_nonpos]
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg u) (show 0 ≤ (1 : ℝ) by norm_num)).symm
  have hEquator (u : Plane) (hu : ‖u‖ = 1) : axInfinity (reflect u) = axChart u := by
    have ht : transition u = reflect u := by
      change transition u = planeReflect u
      simp [transition, hu]
    have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    rw [← ht]
    apply Subtype.ext
    change S4StereographicMetric.sphereMap true (planeEmbed (transition u)) = (axChart u : S4)
    rw [hChart]
    exact transition_is_actual u hne
  run_tac do liftM (recordBoundary "ORIGINAL_ORIENTED_CHARTS_AND_EQUATOR_LINKED")
  let equator : Set Axis := {p | ((p : S4) : E5) 0 = 0}
  have hCoord : Continuous (fun p : Axis => ((p : S4) : E5) 0) :=
    (PiLp.proj 2 (fun _ : Fin 5 => ℝ) 0 : Ambient →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  have hEquatorMeas : MeasurableSet equator := (isClosed_eq hCoord continuous_const).measurableSet
  have hEqPre : axChart ⁻¹' equator = Metric.sphere (0 : Plane) 1 := by
    ext u
    change ((axChart u : S4) : E5) 0 = 0 ↔ u ∈ Metric.sphere 0 1
    rw [hChart u]
    change (S4StereographicMetric.sphereMap false (planeEmbed u) : Ambient) 0 = 0 ↔
      u ∈ Metric.sphere 0 1
    rw [zero_head, div_eq_zero_iff, Metric.mem_sphere, dist_zero_right]
    have hd : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [hd, or_false, sub_eq_zero]
    rw [eq_comm (a := (1 : ℝ))]
    simpa only [one_pow] using sq_eq_sq₀ (norm_nonneg u) (show 0 ≤ (1 : ℝ) by norm_num)
  have hEqNull : area equator = 0 := by
    change Measure.map axChart axisPlaneMeasure equator = 0
    rw [Measure.map_apply hMeas hEquatorMeas, hEqPre]
    exact circle_null
  have hCoordEq (u : Plane) (hu : u ∈ outer) : axInfinity (transition u) = axChart u := by
    apply Subtype.ext
    change S4StereographicMetric.sphereMap true (planeEmbed (transition u)) = (axChart u : S4)
    rw [hChart]
    exact transition_is_actual u (outer_nonzero hu)
  refine ⟨axInfinity, fun _ => rfl, hInfinity, hNorth, hSouth, hEquator, hEqNull, ?_⟩
  have hdisk : MeasurableSet closedDisk := Metric.isClosed_closedBall.measurableSet
  have hSplit :
      Measure.map axChart axisPlaneMeasure =
        Measure.map axChart (axisPlaneMeasure.restrict closedDisk) +
          Measure.map axChart (axisPlaneMeasure.restrict outer) := by
    calc
      _ = Measure.map axChart (axisPlaneMeasure.restrict closedDisk + axisPlaneMeasure.restrict outer) := by
        rw [outer_is_compl, Measure.restrict_add_restrict_compl hdisk]
      _ = _ := Measure.map_add _ _ hMeas
  have hDiskMeasure : axisPlaneMeasure.restrict closedDisk = diskMeasure := by
    unfold axisPlaneMeasure
    rw [restrict_withDensity hdisk axisDensity]
    rfl
  change Measure.map axChart axisPlaneMeasure = Measure.map axChart diskMeasure + Measure.map axInfinity diskMeasure
  rw [hSplit, chart_outer_transport axChart axInfinity hMeas hInfinity hCoordEq,
    inner_and_closed_restrict, hDiskMeasure]

run_cmd recordBoundary "ACTUAL_TWO_DISK_AREA_THEOREM_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisAreaInItsTwoOrientedDisks
