import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeLocalFrame
import KnotHolonomy.ProofExecution20261113.AdjointCoordinateDensity

noncomputable section
open Set Function MeasureTheory Manifold Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarRegularMetricHasItsActualNormalizedCell
universe u

def ExpectedWholeB2301 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let E := Model 4;
  let g := S.metricData.metric;
  S.GeometryConditions →
  ∀ p : P,
    let chart := extChartAt (𝓡 4) p;
    let x₀ := chart p;
    let q := fun z : E => chart.symm z;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let e := fun (i : Fin 4) (x : P) => LocalMetricFrame.frameField g p i x;
    let sign := if 0 < ASDGeometry.orientationForm G p (fun i => e i p) then (1 : ℝ) else -1;
    let κ := fun i : Fin 4 => if i = 0 then sign else (1 : ℝ);
    let f := fun (i : Fin 4) (x : P) => κ i • e i x;
    let Γ := fun (i j k : Fin 4) (z : E) =>
      (κ i * κ j * κ k) * LocalMetricFrame.correctionCoefficient g p i j k (q z);
    let ρ := AdjointCoordinateDensity.density G g p;
    ∃ (A : E → E →L[ℝ] E) (A₀ : E ≃L[ℝ] E),
      ContDiffOn ℝ ∞ A chart.target ∧
      (∀ (z : E), z ∈ chart.target → ∀ i : Fin 4,
        A z (b i) =
          mfderiv (𝓡 4) 𝓘(ℝ,E) (fun x : P => chart x) (q z) (f i (q z))) ∧
      A₀.toContinuousLinearMap = A x₀ ∧
      (∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, f i x⟩ : TangentBundle (𝓡 4) P)) chart.source) ∧
      (∀ (z : E), z ∈ chart.target → ∀ i j : Fin 4,
        g.tensor (q z) (f i (q z)) (f j (q z)) = if i = j then 1 else 0) ∧
      Measure.map chart (S.measure.restrict chart.source) =
        ((volume : Measure E).restrict chart.target).withDensity
          (fun z => ENNReal.ofReal (ρ z)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (U : Set E) (lo hi L : ℝ),
          IsOpen U ∧ x₀ ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ chart.target ∧
          0 < lo ∧ lo ≤ hi ∧ 0 ≤ L ∧
          (∀ z ∈ closure U, lo ≤ ρ z ∧ ρ z ≤ hi) ∧
          (∀ z ∈ closure U, ∀ i j k, |Γ i j k z| ≤ L) ∧
          (∀ z ∈ closure U, ‖A₀.symm.toContinuousLinearMap.comp (A z) -
            ContinuousLinearMap.id ℝ E‖ < ε) ∧
          (∀ z ∈ closure U, 0 < ASDGeometry.orientationForm G (q z) (fun i => f i (q z))) ∧
          ∀ (z : E), z ∈ closure U →
            ∀ β : TangentSpace (𝓡 4) (q z) [⋀^Fin 2]→L[ℝ] ℝ,
              ASDGeometry.hodgeAt G g (q z) β = β → ∀ i : Fin 6,
              β ![f (ASDGeometry.pairFirst i) (q z), f (ASDGeometry.pairSecond i) (q z)] =
                β ![f (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) (q z),
                  f (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) (q z)]


open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeFrame
  (anchoredFrameEquiv anchoredFrameEquiv_axis same_physical_hodge_in_any_orthonormal_axes
    same_physical_orientation_nonzero_in_any_axes same_anchored_orientation_sign_locally_constant)
open KnotHolonomy.ProofExecution20261113

private abbrev E4 := Model 4

private def axisSignEquiv (κ : Fin 4 → ℝ) (hκ : ∀ i, κ i * κ i = 1) :
    E4 ≃L[ℝ] E4 :=
  let L : E4 ≃ₗ[ℝ] E4 :=
    { toFun := fun x => WithLp.toLp 2 (fun i => κ i * x i)
      invFun := fun x => WithLp.toLp 2 (fun i => κ i * x i)
      left_inv := by
        intro x
        ext i
        change κ i * (κ i * x i) = x i
        rw [← mul_assoc, hκ i, one_mul]
      right_inv := by
        intro x
        ext i
        change κ i * (κ i * x i) = x i
        rw [← mul_assoc, hκ i, one_mul]
      map_add' := by
        intro x y
        ext i
        change κ i * (x i + y i) = κ i * x i + κ i * y i
        exact mul_add _ _ _
      map_smul' := by
        intro c x
        ext i
        change κ i * (c * x i) = c * (κ i * x i)
        exact mul_left_comm _ _ _ }
  L.toContinuousLinearEquiv

private theorem axisSignEquiv_axis (κ : Fin 4 → ℝ) (hκ : ∀ i, κ i * κ i = 1)
    (i : Fin 4) :
    axisSignEquiv κ hκ (EuclideanSpace.single i 1) = κ i • EuclideanSpace.single i 1 := by
  ext j
  change κ j * (EuclideanSpace.single i (1 : ℝ)) j =
    κ i * (EuclideanSpace.single i (1 : ℝ)) j
  by_cases h : j = i
  · subst j
    rfl
  · simp [h]

private theorem chartDerivative_frameAxis {P : Type u} [TopologicalSpace P]
    [ChartedSpace E4 P] [IsManifold (𝓡 4) ∞ P]
    (p : P) (z : E4) (hz : z ∈ (extChartAt (𝓡 4) p).target) (i : Fin 4) :
    mfderiv (𝓡 4) 𝓘(ℝ, E4) (fun x : P => extChartAt (𝓡 4) p x)
        ((extChartAt (𝓡 4) p).symm z) (chartFrame p z i) =
      EuclideanSpace.basisFun (Fin 4) ℝ i := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 4) hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
    (EuclideanSpace.basisFun (Fin 4) ℝ i)
  exact DFunLike.congr_fun h v

set_option linter.style.haveILetI false in
theorem the_original_scalar_regular_metric_has_its_actual_normalized_cell :
    ExpectedWholeB2301.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro E g hGeom p chart x₀ q b e sign κ f Γ ρ
  have hpSource : p ∈ chart.source := mem_extChartAt_source p
  have hx₀Target : x₀ ∈ chart.target := chart.map_source hpSource
  have hq₀ : q x₀ = p := chart.left_inv hpSource
  have hκ (i : Fin 4) : κ i * κ i = 1 := by
    have hSign : sign * sign = 1 := by dsimp [sign]; split <;> norm_num
    by_cases h : i = 0
    · simpa only [κ, ite_eq_left h] using hSign
    · simp only [κ, ite_eq_right h, mul_one]
  let diag := axisSignEquiv κ hκ
  let frame (x : P) (hx : x ∈ chart.source) : E ≃L[ℝ] TangentSpace (𝓡 4) x :=
    diag.trans (anchoredFrameEquiv g p x hx)
  have hFrame (x : P) (hx : x ∈ chart.source) (i : Fin 4) :
      frame x hx (EuclideanSpace.single i 1) = f i x := by
    change anchoredFrameEquiv g p x hx (axisSignEquiv κ hκ (EuclideanSpace.single i 1)) = _
    rw [axisSignEquiv_axis, map_smul, anchoredFrameEquiv_axis]
  let A : E → E →L[ℝ] E := fun z => ∑ i : Fin 4,
    (ContinuousLinearMap.smulRightL ℝ E E (EuclideanSpace.proj i))
      (κ i • ChartSmoothMetricFrame.frameCoeff g p z i)
  have hASmooth : ContDiffOn ℝ ∞ A chart.target := by
    apply ContDiffOn.sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ E E (EuclideanSpace.proj i)).contDiff.comp_contDiffOn
      ((ChartSmoothMetricFrame.frameCoeff_smooth g p i).const_smul (κ i))
  have hb (i : Fin 4) : b i = EuclideanSpace.single i 1 :=
    EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  have hProj (i k : Fin 4) : (EuclideanSpace.proj k : E →L[ℝ] ℝ) (b i) =
      if k = i then 1 else 0 := by
    rw [hb i]
    change (EuclideanSpace.single i (1 : ℝ)) k = _
    exact PiLp.single_apply 2 ℝ i (1 : ℝ) k
  have hAColumn (z : E) (i : Fin 4) :
      A z (b i) = κ i • ChartSmoothMetricFrame.frameCoeff g p z i := by
    simp only [A, sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [Finset.sum_eq_single i]
    · change (EuclideanSpace.proj i) (b i) •
        (κ i • ChartSmoothMetricFrame.frameCoeff g p z i) = _
      rw [hProj i i, ite_eq_left (rfl : i = i), one_smul]
    · intro k _ hki
      change (EuclideanSpace.proj k) (b i) •
        (κ k • ChartSmoothMetricFrame.frameCoeff g p z k) = 0
      rw [hProj i k, ite_eq_right hki, zero_smul]
    · simp
  let J (z : E) := mfderiv (𝓡 4) 𝓘(ℝ, E) (fun x : P => chart x) (q z)
  have hARead (z : E) (hz : z ∈ chart.target) (i : Fin 4) :
      A z (b i) = J z (f i (q z)) := by
    rw [hAColumn]
    change _ = J z (κ i • LocalMetricFrame.frameField g p i (chart.symm z))
    rw [map_smul, LocalMetricFrame.frameField_inverseChart g p z hz i]
    congr 1
    change ChartSmoothMetricFrame.frameCoeff g p z i =
      J z (∑ k : Fin 4, (ChartSmoothMetricFrame.frameCoeff g p z i) k • chartFrame p z k)
    rw [map_sum]
    simp only [map_smul, show ∀ k : Fin 4, J z (chartFrame p z k) = b k from
      fun k => chartDerivative_frameAxis p z hz k]
    simpa only [b, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (ChartSmoothMetricFrame.frameCoeff g p z i)).symm
  obtain ⟨J₀, hJ₀⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡 4) (x := p)
    (chart.map_target hx₀Target)
  let A₀ : E ≃L[ℝ] E := (frame (q x₀) (chart.map_target hx₀Target)).trans J₀
  have hA₀ : A₀.toContinuousLinearMap = A x₀ := by
    have hLinear : A₀.toContinuousLinearMap.toLinearMap = (A x₀).toLinearMap := by
      apply b.toBasis.ext
      intro i
      change J₀ (frame (q x₀) (chart.map_target hx₀Target) (b i)) = A x₀ (b i)
      have hJValue (v : TangentSpace (𝓡 4) (q x₀)) : J₀ v = J x₀ v :=
        DFunLike.congr_fun hJ₀ v
      rw [hJValue, hb i, hFrame]
      simpa only [hb i] using (hARead x₀ hx₀Target i).symm
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hLinear v
  have hSmoothFrame (i : Fin 4) :
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, f i x⟩ : TangentBundle (𝓡 4) P)) chart.source :=
    ContMDiffOn.smul_section
      (contMDiffOn_const : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ (fun _ : P => κ i) chart.source)
      (LocalMetricFrame.frameField_contMDiffOn g p i)
  have hON (z : E) (hz : z ∈ chart.target) (i j : Fin 4) :
      g.tensor (q z) (f i (q z)) (f j (q z)) = if i = j then 1 else 0 := by
    change g.tensor (q z) (κ i • e i (q z)) (κ j • e j (q z)) = _
    rw [map_smul, map_smul, smul_apply,
      LocalMetricFrame.frameField_pair g p (q z) (chart.map_target hz) i j]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, smul_eq_mul, mul_one, hκ]
    · simp only [ite_eq_right hij, smul_eq_mul, mul_zero]
  have hVolume := AdjointCoordinateDensity.metricVolume_map_density g p S.measure hGeom.volume
  refine ⟨A, A₀, hASmooth, hARead, hA₀, hSmoothFrame, hON, hVolume, ?_⟩
  intro ε hε
  let rawOrientation (x : P) : ℝ := ASDGeometry.orientationForm G x (fun i => e i x)
  let orientationSign (x : P) : ℝ := if 0 < rawOrientation x then 1 else -1
  have hSignGerm : ∀ᶠ x in 𝓝 p, orientationSign x = sign :=
    same_anchored_orientation_sign_locally_constant G g p p hpSource
  have hTargetOpen : IsOpen chart.target := isOpen_extChartAt_target p
  have hqContinuous : ContinuousAt q x₀ :=
    (continuousOn_extChartAt_symm p).continuousAt (hTargetOpen.mem_nhds hx₀Target)
  have hSignAt : ∀ᶠ z in 𝓝 x₀, orientationSign (q z) = sign := by
    have h : ∀ᶠ x in 𝓝 (q x₀), orientationSign x = sign := by
      simpa only [hq₀] using hSignGerm
    exact hqContinuous.tendsto.eventually h
  let N : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E E E) A₀.symm.toContinuousLinearMap
  let closeDefect (z : E) := ‖N (A z) - ContinuousLinearMap.id ℝ E‖
  have hCloseContinuous : ContinuousAt closeDefect x₀ :=
    (((N.continuous.continuousAt.comp
      ((hASmooth x₀ hx₀Target).contDiffAt (hTargetOpen.mem_nhds hx₀Target)).continuousAt).sub
      continuousAt_const).norm)
  have hAtZero : N (A x₀) - ContinuousLinearMap.id ℝ E = 0 := by
    rw [← hA₀]
    apply ContinuousLinearMap.ext
    intro v
    change A₀.symm (A₀ v) - v = 0
    rw [ContinuousLinearEquiv.symm_apply_apply, sub_self]
  have hCloseAt : ∀ᶠ z in 𝓝 x₀, closeDefect z < ε := by
    have h : ∀ᶠ y in 𝓝 (closeDefect x₀), y < ε :=
      Iio_mem_nhds (by simpa only [closeDefect, hAtZero, norm_zero] using hε)
    exact hCloseContinuous.tendsto.eventually h
  let good : Set E := {z | z ∈ chart.target ∧ orientationSign (q z) = sign ∧ closeDefect z < ε}
  have hGood : good ∈ 𝓝 x₀ := by
    filter_upwards [hTargetOpen.mem_nhds hx₀Target, hSignAt, hCloseAt] with z hzt hzs hzc
    exact ⟨hzt, hzs, hzc⟩
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hGood
  let U := Metric.ball x₀ (r / 2)
  have hx₀U : x₀ ∈ U := Metric.mem_ball_self (by positivity)
  have hClosureGood : closure U ⊆ good :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hBall)
  have hClosureTarget : closure U ⊆ chart.target := fun _ hz => (hClosureGood hz).1
  have hUCompact : IsCompact (closure U) := (isCompact_closedBall x₀ (r / 2)).of_isClosed_subset
    isClosed_closure Metric.closure_ball_subset_closedBall
  have hNonempty : (closure U).Nonempty := ⟨x₀, subset_closure hx₀U⟩
  have hρContinuity : ContinuousOn ρ (closure U) :=
    (AdjointCoordinateDensity.density_contDiffOn g p).continuousOn.mono hClosureTarget
  obtain ⟨loPoint, hloPoint, hlo⟩ := hUCompact.exists_isMinOn hNonempty hρContinuity
  obtain ⟨hiPoint, hhiPoint, hhi⟩ := hUCompact.exists_isMaxOn hNonempty hρContinuity
  have hloPositive : 0 < ρ loPoint := AdjointCoordinateDensity.density_pos g p loPoint
    (hClosureTarget hloPoint)
  let coefficients : E → Fin 4 → Fin 4 → Fin 4 → ℝ := fun z i j k => Γ i j k z
  have hΓSmooth : ContDiffOn ℝ ∞ coefficients (closure U) := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    apply contDiffOn_pi.mpr
    intro k
    exact ((contDiffOn_const (c := κ i * κ j * κ k)).mul
      (LocalMetricFrame.correctionCoefficient_chart_contDiffOn g p i j k)).mono hClosureTarget
  obtain ⟨LCPoint, hLCPoint, hLC⟩ := hUCompact.exists_isMaxOn hNonempty hΓSmooth.continuousOn.norm
  have hκProduct : (∏ i : Fin 4, κ i) = sign := by
    simp [κ]
  have hOrientation (z : E) (hz : z ∈ closure U) :
      0 < ASDGeometry.orientationForm G (q z) (fun i => f i (q z)) := by
    have hzSource := chart.map_target (hClosureTarget hz)
    have hn : rawOrientation (q z) ≠ 0 := by
      simpa only [rawOrientation, e, anchoredFrameEquiv_axis] using
        same_physical_orientation_nonzero_in_any_axes G (q z)
          (anchoredFrameEquiv g p (q z) hzSource)
    change 0 < ASDGeometry.orientationForm G (q z) (fun i => κ i • e i (q z))
    rw [(ASDGeometry.orientationForm G (q z)).map_smul_univ, hκProduct,
      ← (hClosureGood hz).2.1]
    change 0 < orientationSign (q z) * rawOrientation (q z)
    by_cases hPos : 0 < rawOrientation (q z)
    · simpa only [orientationSign, ite_eq_left hPos, one_mul] using hPos
    · have hNeg : rawOrientation (q z) < 0 := lt_of_le_of_ne (le_of_not_gt hPos) hn
      simpa only [orientationSign, ite_eq_right hPos, neg_one_mul] using (neg_pos.mpr hNeg)
  refine ⟨U, ρ loPoint, ρ hiPoint, ‖coefficients LCPoint‖, Metric.isOpen_ball, hx₀U,
    hUCompact, hClosureTarget, hloPositive, hlo hhiPoint, norm_nonneg _,
    (fun _ hz => ⟨hlo hz, hhi hz⟩), ?_, (fun _ hz => (hClosureGood hz).2.2),
    hOrientation, ?_⟩
  · intro z hz i j k
    calc
      |Γ i j k z| = ‖coefficients z i j k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖coefficients z i j‖ := norm_le_pi_norm (coefficients z i j) k
      _ ≤ ‖coefficients z i‖ := norm_le_pi_norm (coefficients z i) j
      _ ≤ ‖coefficients z‖ := norm_le_pi_norm (coefficients z) i
      _ ≤ ‖coefficients LCPoint‖ := hLC hz
  · intro z hz β hβ i
    let hzSource := chart.map_target (hClosureTarget hz)
    let F := frame (q z) hzSource
    have hF (j : Fin 4) : F (EuclideanSpace.single j 1) = f j (q z) :=
      hFrame (q z) hzSource j
    have hPair (i j : Fin 4) :
        g.tensor (q z) (F (EuclideanSpace.single i 1)) (F (EuclideanSpace.single j 1)) =
          if i = j then 1 else 0 := by
      simpa only [hF] using hON z (hClosureTarget hz) i j
    let v (k : Fin 6) : Fin 2 → TangentSpace (𝓡 4) (q z) :=
      ![F (EuclideanSpace.single (ASDGeometry.pairFirst k) 1),
        F (EuclideanSpace.single (ASDGeometry.pairSecond k) 1)]
    have hRead : (ASDGeometry.hodgeAt G g (q z) β) (v i) =
        (if 0 < ASDGeometry.orientationForm G (q z)
          (fun j => F (EuclideanSpace.single j 1)) then (1 : ℝ) else -1) •
          β (v (ASDGeometry.complementaryPair i)) :=
      same_physical_hodge_in_any_orthonormal_axes G g (q z) F β hPair i
    have hAxes :
        (fun j => F (EuclideanSpace.single j 1)) = (fun j => f j (q z)) :=
      funext hF
    have hReadVec (k : Fin 6) :
        v k = ![f (ASDGeometry.pairFirst k) (q z), f (ASDGeometry.pairSecond k) (q z)] := by
      change ![F (EuclideanSpace.single (ASDGeometry.pairFirst k) 1),
        F (EuclideanSpace.single (ASDGeometry.pairSecond k) 1)] = _
      rw [hF (ASDGeometry.pairFirst k), hF (ASDGeometry.pairSecond k)]
    rw [hβ, hAxes, ite_eq_left (hOrientation z hz), one_smul,
      hReadVec i, hReadVec (ASDGeometry.complementaryPair i)] at hRead
    exact hRead


end KnotHolonomy.ProofExecution20261113.OriginalScalarRegularMetricHasItsActualNormalizedCell
