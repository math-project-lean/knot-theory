import KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
import KnotHolonomy.ProofExecution20261113.S4NativeRadialGaussianEikonal
import KnotHolonomy.ProofExecution20261113.S4NativeNormalToProjectedDiracPhase
import KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
import KnotHolonomy.ProofExecution20261113.S4RoundWeightedDivergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
open MeasureTheory Set Filter Function Bundle Manifold KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped InnerProductSpace Topology NNReal ENNReal BigOperators ContDiff Pointwise Manifold

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4NativeHeatPhaseGradientAndDivergence

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B645:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e2f766367dbe_B645_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B645" then
    IO.FS.withFile "B645_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"


private abbrev NativeField := S4NativeProjectedConnection.NativeVectorField
private abbrev column (q : S4) : TangentSpace (𝓡 4) q →L[ℝ] E5 :=
  mvfderiv (𝓡 4) ((↑) : S4 → E5) q
private abbrev projection (q : S4) := S4NativeProjectedConnection.tangentProjection q
private theorem column_projection (q : S4) (z : E5) :
    column q (projection q z) = z - inner ℝ (q : E5) z • (q : E5) :=
  S4NativeProjectedConnection.projection_values.1 q z

private theorem projection_column (q : S4) (v : TangentSpace (𝓡 4) q) :
    projection q (column q v) = v :=
  S4NativeProjectedConnection.projection_values.2 q v

private abbrev angleAt (p q : S4) := InnerProductGeometry.angle (p : E5) (q : E5)
private abbrev height (p q : S4) := inner ℝ (p : E5) (q : E5)
private abbrev amplitude (p q : S4) := -((2 * Real.sinc (angleAt p q))⁻¹)
private abbrev radialField (p : S4) : NativeField := fun q => amplitude p q • projection q (p : E5)
private abbrev spherePhase (p q : S4) := (angleAt p q) ^ 2 / 4
private abbrev normalPhase (x : E4) := ‖x‖ ^ 2 / 4

private theorem unit_sphere (q : S4) : ‖(q : E5)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using q.property

private theorem height_eq_cos (p q : S4) : height p q = Real.cos (angleAt p q) :=
  InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one (unit_sphere p) (unit_sphere q)

private theorem angle_eq_arccos (p q : S4) : angleAt p q = Real.arccos (height p q) := by
  simp [InnerProductGeometry.angle, unit_sphere p, unit_sphere q]

private theorem center_angle (p : S4) : angleAt p p = 0 :=
  InnerProductGeometry.angle_self (norm_ne_zero_iff.mp (by rw [unit_sphere p]; exact one_ne_zero))

private theorem sinc_positive {r : ℝ} (hr : 0 ≤ r) (hπ : r < Real.pi) : 0 < Real.sinc r := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, Real.sinc_zero]
    exact one_pos
  · rw [Real.sinc_of_ne_zero h.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h hπ) h

private theorem sin_eq_mul_sinc (r : ℝ) : Real.sin r = r * Real.sinc r := by
  by_cases h : r = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h]
  field_simp

private theorem column_tangent (q : S4) (v : TangentSpace (𝓡 4) q) :
    inner ℝ (q : E5) (column q v) = 0 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  exact (S4NativeProjectedConnection.ambientTangentEquiv q v).property

private theorem projection_pairing (q : S4) (w : E5) (v : TangentSpace (𝓡 4) q) :
    roundInner q (projection q w) v = inner ℝ w (column q v) := by
  change inner ℝ (column q (projection q w)) (column q v) = _
  rw [column_projection, inner_sub_left, real_inner_smul_left,
    column_tangent, mul_zero, sub_zero]

private theorem projection_center (q : S4) : projection q (q : E5) = 0 := by
  apply (injective_mvfderiv_subtypeVal_sphere (n := 4) q)
  change column q (projection q (q : E5)) = column q 0
  rw [column_projection, map_zero,
    real_inner_self_eq_norm_sq, unit_sphere q, one_pow, one_smul, sub_self]

private theorem radial_field_ambient (p q : S4) :
    S4NativeProjectedConnection.ambientField (radialField p) q =
      amplitude p q • ((p : E5) - height p q • (q : E5)) := by
  change column q (amplitude p q • projection q (p : E5)) = _
  rw [map_smul, column_projection, real_inner_comm (p : E5) (q : E5)]

private theorem height_smooth (p : S4) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (height p) :=
  ((innerSL ℝ (p : E5)).contDiff.contMDiff).comp contMDiff_coe_sphere

private theorem height_derivative (p q : S4) (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (height p) q v = roundInner q (projection q (p : E5)) v := by
  rw [projection_pairing]
  have hi : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) q :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  have hSmooth : ContDiff ℝ ∞ (innerSL ℝ (p : E5) : E5 → ℝ) :=
    (innerSL ℝ (p : E5)).contDiff
  have hAt : MDifferentiableAt 𝓘(ℝ, E5) 𝓘(ℝ, ℝ) (innerSL ℝ (p : E5)) (q : E5) :=
    hSmooth.contMDiff.mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply q hAt hi v
  change mvfderiv (𝓡 4) (height p) q v = _ at h
  rw [h, mvfderiv_eq_fderiv, (innerSL ℝ (p : E5)).fderiv]
  rfl

private def physicalChart (c : Bool) (q : S4) : E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH q else RoundS4CyclicGeometry.chartZeroOPH q

private theorem native_chart_inverse (c : Bool) :
    LeftInverse (physicalChart c) (sphereMap c) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (physicalChart c) (range (sphereMap c)) := by
  have hCharts := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · rw [← hCharts.1]
    refine ⟨RoundS4CyclicGeometry.chartZero_inverse, ?_⟩
    apply RoundS4CyclicGeometry.chartZeroOPH_smooth.mono
    rintro q ⟨y, rfl⟩
    rw [← RoundS4CyclicGeometry.chartZeroOPH_inverse_literal]
    apply RoundS4CyclicGeometry.chartZeroOPH.symm.map_source
    change y ∈ RoundS4CyclicGeometry.chartZeroOPH.target
    simp only [RoundS4CyclicGeometry.chartZero_target, mem_univ]
  · rw [← hCharts.2.1]
    refine ⟨RoundS4CyclicGeometry.chartInfinity_inverse, ?_⟩
    apply RoundS4CyclicGeometry.chartInfinityOPH_smooth.mono
    rintro q ⟨y, rfl⟩
    rw [← RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal]
    apply RoundS4CyclicGeometry.chartInfinityOPH.symm.map_source
    change y ∈ RoundS4CyclicGeometry.chartInfinityOPH.target
    simp only [RoundS4CyclicGeometry.chartInfinity_target, mem_univ]

private theorem lift_ambient_smooth_field
    (W : NativeField) {C : Set S4} (c : Bool) (hCover : C ⊆ range (sphereMap c))
    (hW : ContMDiffOn (𝓡 4) 𝓘(ℝ, E5) ∞ (S4NativeProjectedConnection.ambientField W) C) :
    ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (W q)) C := by
  let O := (sphereMap c) ⁻¹' C
  let K := S4NativeStereographicVectorCoordinates.roundChartVector c W
  have hT := (native_chart_inverse c).2.mono hCover
  have hInverse (q : S4) (hq : q ∈ C) : sphereMap c (physicalChart c q) = q := by
    obtain ⟨y, rfl⟩ := hCover hq
    rw [(native_chart_inverse c).1 y]
  have hMaps : MapsTo (physicalChart c) C O := by
    intro q hq
    change sphereMap c (physicalChart c q) ∈ C
    rwa [hInverse q hq]
  have hAmb : ContDiffOn ℝ ∞
      (fun y : E4 => S4NativeProjectedConnection.ambientField W (sphereMap c y)) O :=
    (hW.comp (sphereMap_smooth c ∞).contMDiffOn (fun _ hy => hy)).contDiffOn
  have hσ : ContDiff ℝ ∞ (sigma c) :=
    ((contMDiff_coe_sphere (m := ∞)).comp (sphereMap_smooth c ∞)).contDiff
  have hColumns (i : Fin 4) : ContDiff ℝ ∞ (fun y : E4 => ambientDerivative c y (basis i)) :=
    (hσ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDen : ContDiff ℝ ∞ denominator := contDiff_const.add (contDiff_norm_sq ℝ)
  have hScale : ContDiff ℝ ∞ conformalFactor :=
    contDiff_const.div hDen (fun y => ne_of_gt (denominator_positive y))
  have hSum : ContDiffOn ℝ ∞ (fun y : E4 =>
      ∑ i : Fin 4, inner ℝ (ambientDerivative c y (basis i))
        (S4NativeProjectedConnection.ambientField W (sphereMap c y)) • basis i) O := by
    apply ContDiffOn.sum
    intro i _
    exact ((hColumns i).contDiffOn.inner ℝ hAmb).smul_const (basis i)
  have hK : ContDiffOn ℝ ∞ K O := by
    have hh := ((hScale.pow 2).inv (fun y => pow_ne_zero 2 (conformalFactor_positive y).ne')).contDiffOn.smul hSum
    exact hh.congr (fun y _ => (S4NativeStereographicVectorCoordinates.roundChartVector_exact c W).1 y)
  let lift := fun y : E4 => Bundle.TotalSpace.mk' E4 y
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (K y))
  have hLift : ContMDiffOn 𝓘(ℝ, E4) (𝓘(ℝ, E4)).tangent ∞ lift O := by
    apply contMDiffOn_vectorSpace_iff_contDiffOn.mpr
    exact hK
  have hTangent := (sphereMap_smooth c ∞).contMDiff_tangentMap (m := ∞) (by simp)
  have hMapEq (y : E4) :
      tangentMap 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) (lift y) =
        Bundle.TotalSpace.mk' E4 (sphereMap c y) (W (sphereMap c y)) :=
    congrArg (fun v => Bundle.TotalSpace.mk' E4 (sphereMap c y) v)
      ((S4NativeStereographicVectorCoordinates.roundChartVector_exact c W).2.1 y)
  refine ((hTangent.comp_contMDiffOn hLift).comp hT hMaps).congr ?_
  intro q hq
  change Bundle.TotalSpace.mk' E4 q (W q) =
      tangentMap 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) (lift (physicalChart c q))
  rw [hMapEq, hInverse q hq]

run_cmd recordBoundary "ACTUAL_CHART_AND_NATIVE_TANGENT_LIFT"

private theorem round_connection_of_radial_field (p q : S4)
    (hA : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (amplitude p) q)
    (v : TangentSpace (𝓡 4) q) :
    S4NativeProjectedConnection.projectedConnection (radialField p) q v =
      (mvfderiv (𝓡 4) (amplitude p) q v) • projection q (p : E5) -
        (amplitude p q * height p q) • v := by
  let U := height p
  let P : S4 → E5 := fun z => (p : E5) - U z • (z : E5)
  have hU : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) U q :=
    (height_smooth p).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) q :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  have hP : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) P q := mdifferentiableAt_const.sub (hU.smul hi)
  have hAmbient : S4NativeProjectedConnection.ambientField (radialField p) =
      amplitude p • P := funext (radial_field_ambient p)
  have hDP : mvfderiv (𝓡 4) P q v =
      -(U q • column q v + (mvfderiv (𝓡 4) U q v) • (q : E5)) := by
    change mvfderiv (𝓡 4) ((fun _ : S4 => (p : E5)) - (U • ((↑) : S4 → E5))) q v = _
    rw [mvfderiv_sub mdifferentiableAt_const (hU.smul hi), mvfderiv_smul hU hi, mvfderiv_const]
    simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have hPValue : P q = column q (projection q (p : E5)) := by
    rw [column_projection]
    exact congrArg (fun a : ℝ => (p : E5) - a • (q : E5)) (real_inner_comm (q : E5) (p : E5))
  change projection q (mvfderiv (𝓡 4) (S4NativeProjectedConnection.ambientField (radialField p)) q v) = _
  rw [hAmbient, mvfderiv_smul hA hP]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [hDP, hPValue]
  simp only [map_add, map_neg, map_smul, projection_center, smul_zero, add_zero,
    projection_column, smul_neg, smul_smul]
  rw [add_comm, ← sub_eq_add_neg]


private theorem sinc_derivative {r : ℝ} (hr : 0 < r) :
    HasDerivAt Real.sinc ((Real.cos r - Real.sinc r) / r) r := by
  have hQ := (Real.hasDerivAt_sin r).fun_div (hasDerivAt_id' r) hr.ne'
  have hGerm : Real.sinc =ᶠ[𝓝 r] (fun t : ℝ => Real.sin t / t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact Real.sinc_of_ne_zero (ne_of_gt ht)
  convert hQ.congr_of_eventuallyEq hGerm using 1
  rw [Real.sinc_of_ne_zero hr.ne']
  field_simp [hr.ne']

private abbrev amplitudeSlope (r : ℝ) :=
  -(Real.cos r - Real.sinc r) / (2 * Real.sinc r ^ 2 * r * Real.sin r)

private theorem amplitude_derivative_from_height (p q : S4) (hr : 0 < angleAt p q)
    (hHalf : angleAt p q < Real.pi / 2) (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (amplitude p) q v =
      amplitudeSlope (angleAt p q) * roundInner q (projection q (p : E5)) v := by
  let r := angleAt p q
  let u := height p q
  have hπ : r < Real.pi := hHalf.trans (by linarith [Real.pi_pos])
  have hSin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr hπ
  have hSinc : 0 < Real.sinc r := sinc_positive hr.le hπ
  have hu : u = Real.cos r := height_eq_cos p q
  have hCos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hHalf⟩
  have huNeg : u ≠ -1 := by linarith
  have huOne : u ≠ 1 := by
    intro h
    have : Real.sin r ^ 2 = 0 := by nlinarith [Real.sin_sq_add_cos_sq r]
    exact (pow_ne_zero 2 hSin.ne') this
  have hRoot : Real.sqrt (1 - u ^ 2) = Real.sin r := by
    rw [hu, show 1 - Real.cos r ^ 2 = Real.sin r ^ 2 by nlinarith [Real.sin_sq_add_cos_sq r],
      Real.sqrt_sq hSin.le]
  have hArccos : HasDerivAt Real.arccos (-(Real.sin r)⁻¹) u := by
    simpa only [hRoot, one_div] using Real.hasDerivAt_arccos huNeg huOne
  have hR : r = Real.arccos u := angle_eq_arccos p q
  have hSi : HasDerivAt (fun t => Real.sinc (Real.arccos t))
      (-(Real.sin r)⁻¹ * ((Real.cos r - Real.sinc r) / r)) u :=
    (sinc_derivative hr).scomp_of_eq u hArccos hR
  have hTwice := hSi.const_mul (2 : ℝ)
  have hdenom : (2 * Real.sinc (Real.arccos u)) ≠ 0 := by rw [← hR]; positivity
  have hInv := (hasDerivAt_inv hdenom).scomp u hTwice
  have hCoeff : HasDerivAt (fun t => -((2 * Real.sinc (Real.arccos t))⁻¹))
      (amplitudeSlope r) u := by
    change HasDerivAt (fun t => (2 * Real.sinc (Real.arccos t))⁻¹) _ u at hInv
    convert hInv.fun_neg using 1
    simp only [← hR, amplitudeSlope, smul_eq_mul]
    field_simp [hSin.ne', hSinc.ne', hr.ne']
  let C : ℝ → ℝ := fun t => -((2 * Real.sinc (Real.arccos t))⁻¹)
  have hEq : amplitude p = C ∘ height p := by
    funext z
    change -((2 * Real.sinc (angleAt p z))⁻¹) = -((2 * Real.sinc (Real.arccos (height p z)))⁻¹)
    rw [angle_eq_arccos]
  have hCAt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) C u := hCoeff.differentiableAt.mdifferentiableAt
  rw [hEq, mvfderiv_comp_apply q hCAt ((height_smooth p).mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv, hCoeff.hasFDerivAt.fderiv]
  change mvfderiv (𝓡 4) (height p) q v • amplitudeSlope r = _
  rw [height_derivative, smul_eq_mul, mul_comm]

private theorem angle_of_distinct {p q : S4} (hpq : q ≠ p) : 0 < angleAt p q := by
  refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) ?_
  intro h
  apply hpq
  have hu : height p q = 1 := by rw [height_eq_cos, ← h, Real.cos_zero]
  apply Subtype.ext
  exact ((inner_eq_one_iff_of_norm_eq_one (unit_sphere p) (unit_sphere q)).mp hu).symm

private theorem radial_hessian_symmetric (p q : S4)
    (hA : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (amplitude p) q)
    (hHalf : angleAt p q < Real.pi / 2) (u v : TangentSpace (𝓡 4) q) :
    roundInner q u (S4NativeProjectedConnection.projectedConnection (radialField p) q v) =
      roundInner q v (S4NativeProjectedConnection.projectedConnection (radialField p) q u) := by
  let P := projection q (p : E5)
  let a := amplitude p q * height p q
  have hK : ∃ k : ℝ, ∀ z : TangentSpace (𝓡 4) q,
      S4NativeProjectedConnection.projectedConnection (radialField p) q z =
      (k * roundInner q P z) • P - a • z := by
    by_cases hq : q = p
    · refine ⟨0, fun z => ?_⟩
      have hz : P = 0 := by subst q; exact projection_center p
      rw [round_connection_of_radial_field p q hA]
      change mvfderiv (𝓡 4) (amplitude p) q z • P - a • z = _ • P - a • z
      simp only [hz, smul_zero]
    · exact ⟨amplitudeSlope (angleAt p q), fun z => by
        rw [round_connection_of_radial_field p q hA,
          amplitude_derivative_from_height p q (angle_of_distinct hq) hHalf]⟩
  obtain ⟨k, hK⟩ := hK
  rw [hK v, hK u]
  change inner ℝ (column q u) (column q ((k * inner ℝ (column q P) (column q v)) • P - a • v)) =
    inner ℝ (column q v) (column q ((k * inner ℝ (column q P) (column q u)) • P - a • u))
  simp only [map_sub, map_smul, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm (column q u) (column q P), real_inner_comm (column q v) (column q P),
    real_inner_comm (column q u) (column q v)]
  ring

private theorem projected_trace_norm (q : S4) :
    (∑ i : Fin 5, roundInner q (projection q (EuclideanSpace.single i (1 : ℝ)))
      (projection q (EuclideanSpace.single i (1 : ℝ)))) = 4 := by
  have hTerm (i : Fin 5) : roundInner q (projection q (EuclideanSpace.single i (1 : ℝ)))
      (projection q (EuclideanSpace.single i (1 : ℝ))) = 1 - (q : E5) i ^ 2 := by
    rw [projection_pairing, column_projection]
    simp [inner_sub_right, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, pow_two]
  simp_rw [hTerm, Finset.sum_sub_distrib, ← EuclideanSpace.real_norm_sq_eq]
  norm_num [unit_sphere q]

private theorem projected_trace_rank_one (p q : S4) :
    (∑ i : Fin 5, (roundInner q (projection q (p : E5))
      (projection q (EuclideanSpace.single i (1 : ℝ)))) ^ 2) = 1 - height p q ^ 2 := by
  let P := projection q (p : E5)
  have hTerm (i : Fin 5) :
      roundInner q P (projection q (EuclideanSpace.single i (1 : ℝ))) = (column q P) i := by
    change inner ℝ (column q P) (column q (projection q (EuclideanSpace.single i (1 : ℝ)))) = _
    rw [real_inner_comm]
    change roundInner q (projection q (EuclideanSpace.single i (1 : ℝ))) P = _
    rw [projection_pairing]
    simp [EuclideanSpace.inner_single_left]
  change (∑ i : Fin 5, (roundInner q P (projection q (EuclideanSpace.single i (1 : ℝ)))) ^ 2) = _
  simp_rw [hTerm]
  rw [← EuclideanSpace.real_norm_sq_eq (column q P), ← real_inner_self_eq_norm_sq]
  change roundInner q P P = _
  rw [projection_pairing, column_projection, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, unit_sphere p, one_pow,
    real_inner_comm (q : E5) (p : E5)]
  rw [pow_two, real_inner_comm (p : E5) (q : E5)]

private theorem radial_divergence_from_trace (p q : S4)
    (hA : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (amplitude p) q)
    (hHalf : angleAt p q < Real.pi / 2) :
    S4RoundWeightedDivergence.roundDivergence (radialField p) q =
      2 + (3 / 2 : ℝ) * (Real.cos (angleAt p q) - Real.sinc (angleAt p q)) /
        Real.sinc (angleAt p q) := by
  let X := fun i : Fin 5 => projection q (EuclideanSpace.single i (1 : ℝ))
  let P := projection q (p : E5)
  let a := amplitude p q * height p q
  let r := angleAt p q
  have hDiv : S4RoundWeightedDivergence.roundDivergence (radialField p) q =
      ∑ i : Fin 5, roundInner q
        (S4NativeProjectedConnection.projectedConnection (radialField p) q (X i)) (X i) :=
    (S4RoundWeightedDivergence.roundDivergence_exact (radialField p)).1 q
  have hTerm (i : Fin 5) :
      roundInner q (S4NativeProjectedConnection.projectedConnection (radialField p) q (X i)) (X i) =
      (mvfderiv (𝓡 4) (amplitude p) q (X i)) * roundInner q P (X i) -
        a * roundInner q (X i) (X i) := by
    rw [round_connection_of_radial_field p q hA]
    change inner ℝ (column q (_ • P - a • X i)) (column q (X i)) = _
    simp only [map_sub, map_smul, inner_sub_left, real_inner_smul_left]
    rfl
  rw [hDiv]
  simp_rw [hTerm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hn : (∑ i : Fin 5, roundInner q (X i) (X i)) = 4 := projected_trace_norm q
  rw [hn]
  by_cases hq : q = p
  · subst q
    have hp : projection p (p : E5) = 0 := projection_center p
    norm_num [P, hp, roundInner, a, center_angle]
  · have hr : 0 < r := angle_of_distinct hq
    have hπ : r < Real.pi := hHalf.trans (by linarith [Real.pi_pos])
    have hS : 0 < Real.sinc r := sinc_positive hr.le hπ
    have hSquare : (∑ i : Fin 5, (roundInner q P (X i)) ^ 2) = 1 - height p q ^ 2 :=
      projected_trace_rank_one p q
    have hRank : (∑ i : Fin 5, mvfderiv (𝓡 4) (amplitude p) q (X i) * roundInner q P (X i)) =
        amplitudeSlope r * (1 - height p q ^ 2) := by
      rw [← hSquare, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [amplitude_derivative_from_height p q hr hHalf]
      ring
    rw [hRank]
    change amplitudeSlope r * (1 - height p q ^ 2) -
        (-((2 * Real.sinc r)⁻¹) * height p q) * 4 =
      2 + (3 / 2 : ℝ) * (Real.cos r - Real.sinc r) / Real.sinc r
    rw [height_eq_cos, show 1 - Real.cos r ^ 2 = Real.sin r ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq r]]
    simp only [amplitudeSlope]
    rw [sin_eq_mul_sinc r]
    field_simp [hS.ne', hr.ne']
    ring

run_cmd recordBoundary "ACTUAL_SYMMETRIC_PROJECTED_HESSIAN_AND_FIN5_TRACE"


private theorem density_radial_derivative (x : E4)
    (hS : DifferentiableAt ℝ (fun y : E4 => Real.sinc ‖y‖) x) (hPos : 0 < Real.sinc ‖x‖) :
    (2 * Real.sinc ‖x‖ ^ 3)⁻¹ * fderiv ℝ (fun y : E4 => Real.sinc ‖y‖ ^ 3) x x =
      (3 / 2 : ℝ) * (Real.cos ‖x‖ - Real.sinc ‖x‖) / Real.sinc ‖x‖ := by
  have hDS : fderiv ℝ (fun y : E4 => Real.sinc ‖y‖) x x = Real.cos ‖x‖ - Real.sinc ‖x‖ := by
    by_cases hx : x = 0
    · subst x
      simp
    · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let line : ℝ → E4 := fun t => t • x
      have hLine : HasDerivAt line x 1 := by simpa only [line, one_smul] using
        ((hasDerivAt_id' (1 : ℝ)).smul_const x)
      have hDeriv := hS.hasFDerivAt.comp_hasDerivAt_of_eq 1 hLine (by simp [line])
      have hLineScalar : HasDerivAt (fun t : ℝ => t * ‖x‖) ‖x‖ 1 := by
        simpa only [one_mul] using (hasDerivAt_id' (1 : ℝ)).mul_const ‖x‖
      have hSlope := (sinc_derivative hr).scomp_of_eq 1 hLineScalar (by simp)
      have hGerm : (fun t => Real.sinc ‖line t‖) =ᶠ[𝓝 (1 : ℝ)]
          ((fun t => Real.sinc t) ∘ fun t : ℝ => t * ‖x‖) := by
        filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
        simp [line, norm_smul, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < t from ht)]
      have hValue := hDeriv.unique (hSlope.congr_of_eventuallyEq hGerm)
      change fderiv ℝ (fun y : E4 => Real.sinc ‖y‖) x x =
        ‖x‖ * ((Real.cos ‖x‖ - Real.sinc ‖x‖) / ‖x‖) at hValue
      rw [hValue]
      field_simp [hr.ne']
  have hPow := hS.hasFDerivAt.pow 3
  rw [hPow.fderiv]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, hDS]
  field_simp [hPos.ne']

private theorem literal_ambient_velocity (p q : S4) (v : E5) (r : ℝ)
    (hAngle : angleAt p q = r)
    (hEq : (q : E5) = Real.cos r • (p : E5) + Real.sinc r • v)
    (hSinc : 0 < Real.sinc r) :
    S4NativeProjectedConnection.ambientField (radialField p) q =
      (1 / 2 : ℝ) • ((-r * Real.sin r) • (p : E5) + Real.cos r • v) := by
  rw [radial_field_ambient p q, height_eq_cos]
  change -((2 * Real.sinc (angleAt p q))⁻¹) •
    ((p : E5) - Real.cos (angleAt p q) • (q : E5)) = _
  rw [hAngle, hEq]
  have hP :
      -((2 * Real.sinc r)⁻¹) * (1 - Real.cos r * Real.cos r) =
        (1 / 2 : ℝ) * (-r * Real.sin r) := by
    rw [show 1 - Real.cos r * Real.cos r = Real.sin r * Real.sin r by
      nlinarith [Real.sin_sq_add_cos_sq r]]
    have hs : Real.sin r = r * Real.sinc r := sin_eq_mul_sinc r
    nth_rw 1 [hs]
    field_simp [hSinc.ne']
  have hV : -(-((2 * Real.sinc r)⁻¹) * (Real.cos r * Real.sinc r)) =
      (1 / 2 : ℝ) * Real.cos r := by
    field_simp [hSinc.ne']
  rw [smul_add, smul_smul, smul_smul, sub_add_eq_sub_sub]
  nth_rw 1 [← one_smul ℝ (p : E5)]
  rw [← sub_smul, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, hP, hV,
    smul_add, smul_smul, smul_smul]

private theorem radial_line_derivative
    (p : S4) (e : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ)
    (N : E4 → S4) (expP : (ℝ ∙ (p : E5))ᗮ → S4)
    (hNSmooth : ContDiff ℝ ∞ (fun x : E4 => (N x : E5)))
    (hSame : ∀ x : E4, N x = expP (e x))
    (hVelocity : ∀ v : (ℝ ∙ (p : E5))ᗮ,
      HasDerivAt (fun t : ℝ => (expP (t • v) : E5))
        ((-‖v‖ * Real.sin ‖v‖) • (p : E5) + Real.cos ‖v‖ • (v : E5)) 1)
    (x : E4) :
    fderiv ℝ (fun z : E4 => (N z : E5)) x ((1 / 2 : ℝ) • x) =
      (1 / 2 : ℝ) • ((-‖x‖ * Real.sin ‖x‖) • (p : E5) + Real.cos ‖x‖ • ((e x : (ℝ ∙ (p : E5))ᗮ) : E5)) := by
  let line : ℝ → E4 := fun t => t • x
  have hLine : HasDerivAt line x 1 := by
    simpa only [line, one_smul] using ((hasDerivAt_id' (1 : ℝ)).smul_const x)
  have hNAt : DifferentiableAt ℝ (fun z : E4 => (N z : E5)) x :=
    (hNSmooth.differentiable (by norm_num)).differentiableAt
  have hDeriv := hNAt.hasFDerivAt.comp_hasDerivAt_of_eq 1 hLine (by simp [line])
  have hCurve : (fun t : ℝ => (N (line t) : E5)) = fun t : ℝ => (expP (t • e x) : E5) := by
    funext t
    rw [hSame, show e (line t) = t • e x from map_smul e t x]
  change HasDerivAt (fun t : ℝ => (N (line t) : E5))
    (fderiv ℝ (fun z : E4 => (N z : E5)) x x) 1 at hDeriv
  rw [hCurve] at hDeriv
  have hV := hDeriv.unique (hVelocity (e x))
  rw [map_smul, hV, e.norm_map]

run_cmd recordBoundary "ACTUAL_NORMAL_RADIAL_DENSITY_AND_VELOCITY"


private theorem native_chart_surjective (c : Bool) (y : E4) :
    Surjective (nativeTangent c y) := by
  intro v
  let Z : NativeField := fun q => projection q (column (sphereMap c y) v)
  refine ⟨S4NativeStereographicVectorCoordinates.roundChartVector c Z y, ?_⟩
  rw [(S4NativeStereographicVectorCoordinates.roundChartVector_exact c Z).2.1]
  exact projection_column _ _

private theorem physical_phase_gradient
    (p : S4) (N : E4 → S4) (c : Bool) (F : E4 → E4) (x : E4)
    (hCoord : sphereMap c (F x) = N x)
    (hNChart : (fun z : E4 => (N z : E5)) =ᶠ[𝓝 x] (fun z => sigma c (F z)))
    (hPhaseGerm : (fun z : E4 => spherePhase p (sphereMap c (F z))) =ᶠ[𝓝 x] normalPhase)
    (hF : DifferentiableAt ℝ F x) (hDet : (fderiv ℝ F x).det ≠ 0)
    (hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (spherePhase p) (sphereMap c (F x)))
    (hVelocity : S4NativeProjectedConnection.ambientField (radialField p) (N x) =
      fderiv ℝ (fun z : E4 => (N z : E5)) x ((1 / 2 : ℝ) • x))
    (hGrad : ∀ v : E4, let dN := fderiv ℝ (fun z : E4 => (N z : E5)) x
      inner ℝ (dN ((1 / 2 : ℝ) • x)) (dN v) = fderiv ℝ normalPhase x v) :
    ∀ v : TangentSpace (𝓡 4) (sphereMap c (F x)),
      roundInner (sphereMap c (F x)) (radialField p (sphereMap c (F x))) v =
      mvfderiv (𝓡 4) (spherePhase p) (sphereMap c (F x)) v := by
  let D := fderiv ℝ F x
  let A := D.toContinuousLinearEquivOfDetNeZero hDet
  have hAmbientLaw : fderiv ℝ (fun z : E4 => (N z : E5)) x =
      (ambientDerivative c (F x)).comp D :=
    hNChart.fderiv_eq.trans (((ambient_derivative c (F x)).1).comp x hF.hasFDerivAt).fderiv
  intro v
  obtain ⟨u, hu⟩ := native_chart_surjective c (F x) v
  obtain ⟨w, hw⟩ := A.surjective u
  have hw' : D w = u := hw
  rw [← hu, ← hw']
  have hCol : column (sphereMap c (F x)) (nativeTangent c (F x) (D w)) =
      fderiv ℝ (fun z : E4 => (N z : E5)) x w := by
    rw [hAmbientLaw]
    exact (native_metric c (F x) (D w) (D w)).1
  have hField : column (sphereMap c (F x)) (radialField p (sphereMap c (F x))) =
      fderiv ℝ (fun z : E4 => (N z : E5)) x ((1 / 2 : ℝ) • x) := by
    change S4NativeProjectedConnection.ambientField (radialField p) (sphereMap c (F x)) = _
    rw [hCoord]
    exact hVelocity
  have hσ : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) (F x) :=
    (sphereMap_smooth c ∞).mdifferentiableAt (by simp)
  have hPhaseChart := mvfderiv_comp_apply (F x) hφ hσ
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (F x)).symm (D w))
  rw [mvfderiv_eq_fderiv] at hPhaseChart
  change fderiv ℝ (fun y => spherePhase p (sphereMap c y)) (F x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (F x))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (F x)).symm (D w))) =
    mvfderiv (𝓡 4) (spherePhase p) (sphereMap c (F x))
      (nativeTangent c (F x) (D w)) at hPhaseChart
  rw [ContinuousLinearEquiv.apply_symm_apply] at hPhaseChart
  have hDerivative := (hφ.comp (F x) hσ).differentiableAt
  have hChain : (fderiv ℝ (fun y => spherePhase p (sphereMap c y)) (F x)).comp D =
      fderiv ℝ normalPhase x :=
    (hDerivative.hasFDerivAt.comp x hF.hasFDerivAt).fderiv.symm.trans hPhaseGerm.fderiv_eq
  change inner ℝ (column (sphereMap c (F x)) (radialField p (sphereMap c (F x))))
    (column (sphereMap c (F x)) (nativeTangent c (F x) (D w))) = _
  rw [hField, hCol, hGrad, ← hPhaseChart]
  exact congrArg (fun C : E4 →L[ℝ] ℝ => C w) hChain.symm

run_cmd recordBoundary "NATIVE_GRADIENT_VIA_EXACT_NORMAL_AND_PHYSICAL_CHAIN_RULE"


set_option linter.unusedTactic false in
theorem actual_round_heat_phase_has_its_symmetric_radial_gradient_and_exact_divergence :
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
    letI : BorelSpace S4 := S4RoundVolume.borelSpace
    let μ := S4RoundVolume.roundVolume
    ∀ p : S4,
    let V := (ℝ ∙ (p : E5))ᗮ
    ∀ (e : E4 ≃ₗᵢ[ℝ] V) (ρ : ℝ), 0 < ρ → ρ < Real.pi / 2 →
    let r := fun q : S4 => InnerProductGeometry.angle (p : E5) (q : E5)
    let φ := fun q : S4 => (r q) ^ 2 / 4
    let B := Metric.ball (0 : E4) ρ
    let C := {q : S4 | r q < ρ}
    let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
    let W := fun q : S4 =>
      -((2 * Real.sinc (r q))⁻¹) • S4NativeProjectedConnection.tangentProjection q (p : E5)
    ∃ N : E4 → S4,
      (∀ x : E4, (N x : E5) =
        Real.cos ‖x‖ • (p : E5) + Real.sinc ‖x‖ • ((e x : V) : E5)) ∧
      N 0 = p ∧ N '' B = C ∧ IsOpen C ∧
      (∀ x ∈ B, r (N x) = ‖x‖) ∧
      Measure.map N (((volume : Measure E4).restrict B).withDensity
        (fun x => ENNReal.ofReal (J x))) = μ.restrict C ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ C ∧
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4 => Bundle.TotalSpace.mk' E4 q (W q)) C ∧
      (∀ q ∈ C, ∀ v : TangentSpace (𝓡 4) q,
        roundInner q (W q) v = mvfderiv (𝓡 4) φ q v) ∧
      (∀ q ∈ C, ∀ u v : TangentSpace (𝓡 4) q,
        roundInner q u (S4NativeProjectedConnection.projectedConnection W q v) =
        roundInner q v (S4NativeProjectedConnection.projectedConnection W q u)) ∧
      ∀ x ∈ B,
        S4NativeProjectedConnection.ambientField W (N x) =
          fderiv ℝ (fun y : E4 => (N y : E5)) x ((1 / 2 : ℝ) • x) ∧
        S4RoundWeightedDivergence.roundDivergence W (N x) =
          2 + (2 * J x)⁻¹ * fderiv ℝ J x x := by
  intro μ p V e ρ hρ hHalf r φ B C J W
  have hB : IsOpen B := Metric.isOpen_ball
  have hρπ : ρ < Real.pi := hHalf.trans (by linarith [Real.pi_pos])
  obtain ⟨N, hFormula, hZero, hAngle, hMeasure, ⟨c, hCover⟩, hBranch⟩ :=
    S4NativeNormalToProjectedDiracPhase.actual_round_normal_phase_transfers_to_the_physical_stereographic_symbol p e ρ hρ hHalf
  let O := (sphereMap c) ⁻¹' C
  let T := physicalChart c
  let F := fun x : E4 => T (N x)
  obtain ⟨hO, hFSmooth, hFImage, hForward, L, hLSmooth, _, hLRight, _, _, _, _⟩ :=
    hBranch c hCover
  change ContDiffOn ℝ ∞ F B at hFSmooth
  change F '' B = O at hFImage
  change ContDiffOn ℝ ∞ L O at hLSmooth
  change ∀ y ∈ O, L y ∈ B ∧ F (L y) = y at hLRight
  have hCoord (x : E4) (hx : x ∈ B) : sphereMap c (F x) = N x := (hForward x hx).1
  have hNImage : N '' B = C := by
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hFx : F x ∈ O := hFImage ▸ mem_image_of_mem F hx
      change sphereMap c (F x) ∈ C at hFx
      rwa [hCoord x hx] at hFx
    · intro q hq
      obtain ⟨y, rfl⟩ := hCover hq
      have hy : y ∈ O := hq
      have hyImage : y ∈ F '' B := hFImage.symm ▸ hy
      obtain ⟨x, hx, hxy⟩ := hyImage
      exact ⟨x, hx, (hCoord x hx).symm.trans (congrArg (sphereMap c) hxy)⟩
  have hOpenC : IsOpen C := by
    have hAngle : Continuous r := by
      change Continuous (angleAt p)
      have hEq : angleAt p = Real.arccos ∘ height p := funext (angle_eq_arccos p)
      rw [hEq]
      exact Real.continuous_arccos.comp ((innerSL ℝ (p : E5)).continuous.comp continuous_subtype_val)
    exact isOpen_lt hAngle continuous_const
  obtain ⟨M, hMFormula, _, _, _, hMSmooth, _, _, _, hMEik⟩ :=
    S4NativeRadialGaussianEikonal.original_radial_gaussian_has_exact_round_eikonal_and_leading_transport p e ρ hρ hHalf
  have hMN : M = N := funext fun x => Subtype.ext ((hMFormula x).trans (hFormula x).symm)
  rw [hMN] at hMSmooth hMEik
  obtain ⟨_, expP, _, hExp, _, _, _, _, hSinc, hGeodesic, _⟩ :=
    S4NativeNormalExponentialAndRadialJacobian.round_sphere_normal_exponential_has_exact_radial_metric_and_jacobian p
  have hSame (x : E4) : N x = expP (e x) := by
    apply Subtype.ext
    exact (hFormula x).trans (by simpa only [e.norm_map] using (hExp (e x)).symm)
  let S : E4 → ℝ := fun x => Real.sinc ‖x‖
  have hS : ContDiff ℝ ∞ S := by
    have hPref : ContDiff ℝ ∞ (fun x : E4 => Real.sinc ‖e x‖) :=
      hSinc.comp e.toContinuousLinearEquiv.contDiff
    simpa only [S, e.norm_map] using hPref
  have hSPos (x : E4) (hx : x ∈ B) : 0 < S x := by
    have hxNorm : ‖x‖ < ρ := by simpa only [B, Metric.mem_ball, dist_zero_right] using hx
    exact sinc_positive (norm_nonneg _) (hxNorm.trans hρπ)
  let A : E4 → ℝ := fun x => -((2 * S x)⁻¹)
  have hA : ContDiffOn ℝ ∞ A B :=
    (((contDiff_const (c := (2 : ℝ))).mul hS).contDiffOn.inv
      (fun x hx => mul_ne_zero (by norm_num) (hSPos x hx).ne')).neg
  have hTSmooth : ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ T C := (native_chart_inverse c).2.mono hCover
  have hσT (q : S4) (hq : q ∈ C) : sphereMap c (T q) = q := by
    obtain ⟨y, rfl⟩ := hCover hq
    have hTσ : T (sphereMap c y) = y := (native_chart_inverse c).1 y
    rw [hTσ]
  have hTO (q : S4) (hq : q ∈ C) : T q ∈ O := by
    change sphereMap c (T q) ∈ C
    rwa [hσT q hq]
  have hBack (q : S4) (hq : q ∈ C) : r q = ‖L (T q)‖ := by
    obtain ⟨hx, hFx⟩ := hLRight (T q) (hTO q hq)
    have hNq : N (L (T q)) = q := by
      rw [← hCoord _ hx, hFx, hσT q hq]
    have h := hAngle (L (T q)) hx
    change r (N (L (T q))) = _ at h
    rwa [hNq] at h
  have hBackBall : MapsTo (L ∘ T) C B := fun q hq => (hLRight (T q) (hTO q hq)).1
  have hNCoordinates : ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (L ∘ T) C :=
    hLSmooth.contMDiffOn.comp hTSmooth hTO
  have hΦSmooth : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ C := by
    have hNormal : ContDiff ℝ ∞ normalPhase := (contDiff_norm_sq ℝ).div_const 4
    refine (hNormal.contMDiff.comp_contMDiffOn hNCoordinates).congr ?_
    intro q hq
    change (r q) ^ 2 / 4 = ‖L (T q)‖ ^ 2 / 4
    rw [hBack q hq]
  have hASmooth : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (amplitude p) C := by
    refine (hA.contMDiffOn.comp hNCoordinates hBackBall).congr ?_
    intro q hq
    change -((2 * Real.sinc (r q))⁻¹) = -((2 * Real.sinc ‖L (T q)‖)⁻¹)
    rw [hBack q hq]
  have hIncl : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) := contMDiff_coe_sphere
  have hProjSmooth : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞
      (fun q : S4 => (p : E5) - height p q • (q : E5)) :=
    contMDiff_const.sub ((height_smooth p).smul hIncl)
  have hWAmbient : ContMDiffOn (𝓡 4) 𝓘(ℝ, E5) ∞
      (S4NativeProjectedConnection.ambientField W) C :=
    (hASmooth.smul hProjSmooth.contMDiffOn).congr (fun q _ => radial_field_ambient p q)
  have hW : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (W q)) C :=
    lift_ambient_smooth_field W c hCover hWAmbient
  run_tac do liftM (recordBoundary "SAME_CAP_SMOOTH_PHASE_AND_SMOOTH_NATIVE_FIELD")
  have hNativeA (q : S4) (hq : q ∈ C) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (amplitude p) q :=
    (hASmooth.contMDiffAt (hOpenC.mem_nhds hq)).mdifferentiableAt (by simp)
  have hVelocity (x : E4) (hx : x ∈ B) :
      S4NativeProjectedConnection.ambientField W (N x) =
        fderiv ℝ (fun y : E4 => (N y : E5)) x ((1 / 2 : ℝ) • x) := by
    have hGeod := fun (v : V) => (hGeodesic v 1).1
    have hGeod' (v : V) : HasDerivAt (fun t : ℝ => (expP (t • v) : E5))
        ((-‖v‖ * Real.sin ‖v‖) • (p : E5) + Real.cos ‖v‖ • (v : E5)) 1 := by
      simpa only [one_mul] using hGeod v
    exact (literal_ambient_velocity p (N x) (e x : E5) ‖x‖
      (hAngle x hx) (hFormula x) (hSPos x hx)).trans
        (radial_line_derivative p e N expP hMSmooth hSame hGeod' x).symm
  have hGradient (q : S4) (hq : q ∈ C) :
      ∀ v : TangentSpace (𝓡 4) q, roundInner q (W q) v = mvfderiv (𝓡 4) φ q v := by
    have hqImage : q ∈ N '' B := hNImage.symm ▸ hq
    obtain ⟨x, hx, rfl⟩ := hqImage
    have hNormGerm :
        (fun y : E4 => (N y : E5)) =ᶠ[𝓝 x] (fun y => sigma c (F y)) := by
      filter_upwards [hB.mem_nhds hx] with y hy
      exact (congrArg (fun z : S4 => (z : E5)) (hCoord y hy)).symm
    have hPhaseGerm : (fun y : E4 => spherePhase p (sphereMap c (F y))) =ᶠ[𝓝 x] normalPhase := by
      filter_upwards [hB.mem_nhds hx] with y hy
      have hR : angleAt p (N y) = ‖y‖ := hAngle y hy
      simp only [spherePhase, normalPhase, hCoord y hy, hR]
    have hFAt := (hFSmooth.contDiffAt (hB.mem_nhds hx)).differentiableAt (by simp)
    have hxJ : 0 < J x := (hMEik x hx).1
    have hDet : (fderiv ℝ F x).det ≠ 0 := by
      intro h
      have hJac : conformalFactor (F x) ^ 4 * |(fderiv ℝ F x).det| = J x := (hForward x hx).2
      rw [h, abs_zero, mul_zero] at hJac
      exact hxJ.ne' hJac.symm
    have hyC : sphereMap c (F x) ∈ C := (hCoord x hx).symm ▸ hq
    have hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (spherePhase p) (sphereMap c (F x)) :=
      (hΦSmooth.contMDiffAt (hOpenC.mem_nhds hyC)).mdifferentiableAt (by simp)
    have h := physical_phase_gradient p N c F x (hCoord x hx) hNormGerm hPhaseGerm hFAt hDet hφ
      (hVelocity x hx) ((hMEik x hx).2.2.1)
    rw [hCoord x hx] at h
    exact h
  have hHessian (q : S4) (hq : q ∈ C) (u v : TangentSpace (𝓡 4) q) :
      roundInner q u (S4NativeProjectedConnection.projectedConnection W q v) =
        roundInner q v (S4NativeProjectedConnection.projectedConnection W q u) :=
    radial_hessian_symmetric p q (hNativeA q hq) (lt_trans hq hHalf) u v
  refine ⟨N, hFormula, hZero, hNImage, hOpenC, hAngle, hMeasure,
    hΦSmooth, hW, hGradient, hHessian, ?_⟩
  intro x hx
  refine ⟨hVelocity x hx, ?_⟩
  have hNx : N x ∈ C := hNImage ▸ mem_image_of_mem N hx
  have hRadial : angleAt p (N x) = ‖x‖ := hAngle x hx
  change S4RoundWeightedDivergence.roundDivergence (radialField p) (N x) = _
  rw [radial_divergence_from_trace p (N x) (hNativeA (N x) hNx) (lt_trans hNx hHalf), hRadial]
  congr 1
  exact (density_radial_derivative x ((hS.differentiable (by simp)).differentiableAt) (hSPos x hx)).symm

run_cmd recordBoundary "EXACT_NATIVE_HEAT_GRADIENT_DIVERGENCE_WHOLE_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeHeatPhaseGradientAndDivergence

