import KnotHolonomy.ProofExecution20261113.S4NativeHeatPhaseGradientAndDivergence
import KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
import KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates

noncomputable section
open Set Function Filter Manifold Module _root_.Topology MeasureTheory KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
open scoped ENNReal Pointwise Manifold InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SamePhysicalNormalCapReadback

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B687:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_195b8635b194_B687_BOUNDARIES.log" .append (fun out => out.putStrLn message)
  else if (cwd.parent.bind fun path => path.fileName) == some "B687" then
    IO.FS.withFile "B687_RESIDENT_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

private abbrev NormalAt (p : S4StereographicMetric.S4) := (ℝ ∙ (p : E5))ᗮ
private abbrev Joint := E4 × E4

private theorem ambient_metric (c : Bool) (y u v : E4) :
    inner ℝ (ambientDerivative c y u) (ambientDerivative c y v) =
      conformalFactor y ^ 2 * inner ℝ u v := by
  have h := (native_metric c y u v).2.2
  unfold roundInner at h
  rw [(native_metric c y u v).1, (native_metric c y v u).1] at h
  exact h

private theorem normalized_ambient_norm (c : Bool) (y v : E4) :
    ‖(conformalFactor y)⁻¹ • ambientDerivative c y v‖ = ‖v‖ := by
  have hpos : 0 < conformalFactor y := conformalFactor_positive y
  have hm : ‖ambientDerivative c y v‖ ^ 2 = conformalFactor y ^ 2 * ‖v‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using ambient_metric c y v v
  have hn : ‖ambientDerivative c y v‖ = conformalFactor y * ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hpos.le (norm_nonneg _))).mp
    rw [mul_pow]
    exact hm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le), hn, ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul]

private def normalRead (c : Bool) (y : E4) : E4 →ₗᵢ[ℝ] NormalAt (sphereMap c y) where
  toLinearMap := (((conformalFactor y)⁻¹ • ambientDerivative c y).toLinearMap).codRestrict
    (NormalAt (sphereMap c y)) (fun v => by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      change inner ℝ (sigma c y) ((conformalFactor y)⁻¹ • ambientDerivative c y v) = 0
      rw [real_inner_smul_right, (native_metric c y v v).2.1, mul_zero])
  norm_map' := normalized_ambient_norm c y

private def normalFrame (c : Bool) (y : E4)
    (hDim : Module.finrank ℝ (NormalAt (sphereMap c y)) = 4) :
    E4 ≃ₗᵢ[ℝ] NormalAt (sphereMap c y) where
  toLinearEquiv := LinearEquiv.ofInjectiveOfFinrankEq (normalRead c y).toLinearMap
    (normalRead c y).injective
    ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).trans hDim.symm)
  norm_map' := (normalRead c y).norm_map

private theorem normalFrame_value (c : Bool) (y : E4)
    (hDim : Module.finrank ℝ (NormalAt (sphereMap c y)) = 4) (v : E4) :
    ((normalFrame c y hDim v : NormalAt (sphereMap c y)) : E5) =
      (conformalFactor y)⁻¹ • ambientDerivative c y v := rfl

private def physicalChart (c : Bool) (q : S4StereographicMetric.S4) : E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH q else RoundS4CyclicGeometry.chartZeroOPH q

private theorem physicalChart_left (c : Bool) : Function.LeftInverse (physicalChart c) (sphereMap c) := by
  have hCharts := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · rw [← hCharts.1]
    exact RoundS4CyclicGeometry.chartZero_inverse
  · rw [← hCharts.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_inverse

run_cmd recordBoundary "EXACT_NORMAL_FRAME_AND_NATIVE_CHART"

theorem the_same_native_normal_coordinates_supply_the_exact_spherical_cap_and_chart_range :
    ∀ (c : Bool) (r : ℝ), 0 < r → r < Real.pi / 2 →
    ∀ (O Y : Set E4) (N : (E4 × E4) → S4StereographicMetric.S4) (F : (E4 × E4) → E4),
    (∀ z : E4 × E4, (N z : E5) =
      Real.cos ‖z.1‖ • ((sphereMap c z.2 : S4StereographicMetric.S4) : E5) +
        Real.sinc ‖z.1‖ • ((conformalFactor z.2)⁻¹ • ambientDerivative c z.2 z.1)) →
    (∀ z ∈ (Metric.ball (0 : E4) r ×ˢ Y), F z ∈ O ∧ sphereMap c (F z) = N z) →
    letI : MeasurableSpace S4StereographicMetric.S4 := S4RoundVolume.borelMeasurableSpace
    letI : BorelSpace S4StereographicMetric.S4 := S4RoundVolume.borelSpace
    let Ba := Metric.ball (0 : E4) r
    let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
    let d := fun (y : E4) (q : S4StereographicMetric.S4) => InnerProductGeometry.angle (sphereMap c y : E5) (q : E5)
    let W := fun (y : E4) (q : S4StereographicMetric.S4) =>
      -((2 * Real.sinc (d y q))⁻¹) •
        S4NativeProjectedConnection.tangentProjection q (sphereMap c y : E5)
    ∀ y ∈ Y,
      let Ccap := {q : S4StereographicMetric.S4 | d y q < r}
      let Fn := fun x : E4 => F (x,y)
      let Nn := fun x : E4 => N (x,y)
      (∃ e : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (sphereMap c y : E5))ᗮ,
        ∀ v : E4, ((e v : (ℝ ∙ (sphereMap c y : E5))ᗮ) : E5) =
          (conformalFactor y)⁻¹ • ambientDerivative c y v) ∧
      Nn '' Ba = Ccap ∧ Ccap ⊆ Set.range (sphereMap c) ∧
      sphereMap c ⁻¹' Ccap ⊆ O ∧ Fn '' Ba = sphereMap c ⁻¹' Ccap ∧
      Measure.map Nn (((volume : Measure E4).restrict Ba).withDensity
        (fun x => ENNReal.ofReal (J x))) = S4RoundVolume.roundVolume.restrict Ccap ∧
      ∀ x ∈ Ba, S4RoundWeightedDivergence.roundDivergence (W y) (N (x,y)) =
        2 + (2 * J x)⁻¹ * fderiv ℝ J x x := by
  intro c r hr hrHalf O Y N F hN hChart Ba J d W y hy Ccap Fn Nn
  have hDim :=
    (S4NativeNormalExponentialAndRadialJacobian.round_sphere_normal_exponential_has_exact_radial_metric_and_jacobian
      (sphereMap c y)).1
  let e : E4 ≃ₗᵢ[ℝ] NormalAt (sphereMap c y) := normalFrame c y hDim
  obtain ⟨M, hM, _, hImage, _, _, hMeasure, _, _, _, _, hDiv⟩ :=
    S4NativeHeatPhaseGradientAndDivergence.actual_round_heat_phase_has_its_symmetric_radial_gradient_and_exact_divergence
      (sphereMap c y) e r hr hrHalf
  have hSame : Nn = M := by
    funext x
    apply Subtype.ext
    change (N (x,y) : E5) = (M x : E5)
    rw [hN, hM, normalFrame_value]
  subst M
  have hImageExact : Nn '' Ba = Ccap := hImage
  have hChartAt (x : E4) (hx : x ∈ Ba) : Fn x ∈ O ∧ sphereMap c (Fn x) = Nn x :=
    hChart (x,y) ⟨hx, hy⟩
  have hRange : Ccap ⊆ Set.range (sphereMap c) := by
    intro q hq
    have hq' : q ∈ Nn '' Ba := hImageExact.symm ▸ hq
    obtain ⟨x,hx,hxq⟩ := hq'
    exact ⟨Fn x, (hChartAt x hx).2.trans hxq⟩
  have hRead (t : E4) (ht : t ∈ sphereMap c ⁻¹' Ccap) :
      ∃ x ∈ Ba, Fn x = t := by
    have ht' : sphereMap c t ∈ Nn '' Ba := hImageExact.symm ▸ ht
    obtain ⟨x,hx,hxt⟩ := ht'
    exact ⟨x,hx,(physicalChart_left c).injective ((hChartAt x hx).2.trans hxt)⟩
  have hPreimage : sphereMap c ⁻¹' Ccap ⊆ O := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := hRead t ht
    exact (hChartAt x hx).1
  have hFImage : Fn '' Ba = sphereMap c ⁻¹' Ccap := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      change sphereMap c (Fn x) ∈ Ccap
      rw [(hChartAt x hx).2, ← hImageExact]
      exact ⟨x,hx,rfl⟩
    · exact fun t ht => hRead t ht
  exact ⟨⟨e, normalFrame_value c y hDim⟩, hImageExact, hRange, hPreimage, hFImage, hMeasure,
    fun x hx => (hDiv x hx).2⟩

run_cmd recordBoundary "SAME_NORMAL_CAP_RANGE_ROUND_MEASURE_AND_DIVERGENCE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SamePhysicalNormalCapReadback
