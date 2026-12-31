import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisTimeProfilesHaveTheirLiteralHigherCovariantDerivatives

noncomputable section

open Set Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarHodgeCutoffsHaveTheirSameFullAxisLocalizationData

universe u

def ExpectedSameFullAxisLocalizationData : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let M := Completion.Ambient disk
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e
  let height := actualCompletedHeight disk
  let Kbody : Set M := {x | height x ≤ 3}
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2)
  let sine := fun t : ℝ => Real.sin (angle t)
  let cosine := fun t : ℝ => Real.cos (angle t)
  S.GeometryConditions →
  IsCompact Kbody ∧
  ∃ (body : M → ℝ) (endWeight : Bool → M → ℝ) (D : ℝ),
    0 < D ∧
    (∀ e, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (endWeight e)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ body ∧ HasCompactSupport body ∧ tsupport body ⊆ Kbody ∧
    (∀ e, tsupport (endWeight e) ⊆ actualFarAmbient disk e 2) ∧
    (∀ e (z : UnitS3 × Completion.PositiveTime),
      endWeight e (E e z) = sine z.2.val ∧ endWeight (!e) (E e z) = 0 ∧
      body (E e z) = cosine z.2.val) ∧
    (∀ x : M, x ∉ Set.range (E false) ∪ Set.range (E true) →
      body x = 1 ∧ ∀ e, endWeight e x = 0) ∧
    let χ : Fin 3 → M → ℝ := ![body, endWeight false, endWeight true]
    (∀ x k, 0 ≤ χ k x ∧ χ k x ≤ 1) ∧
    (∀ x, (∑ k : Fin 3, (χ k x) ^ 2) = 1) ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let F := ASDGeometry.uniformizingMap G ν C.chart
      let O := fun e => U ∩ F ⁻¹' (E e '' {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val})
      let lift := fun k => χ k ∘ F
      (∀ k, ContDiffOn ℝ ∞ (lift k) U) ∧
      (∀ x ∈ U, F x ∉ Kbody → ∀ k, fderiv ℝ (lift k) x = 0) ∧
      (∀ x ∈ U, x ∉ O false ∪ O true → ∀ k, fderiv ℝ (lift k) x = 0) ∧
      ∀ e : Bool,
        ∃ gc : SmoothMetric (n := 4) V,
          let g := S.metricData.metric
          let m := fun (x v w : V) =>
            gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
          (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ v w : V,
            m z.val v w = g.tensor (ASDAdjoint.coverPoint ν C.chart z)
              (ASDAdjoint.coverTangent ν C.chart z v) (ASDAdjoint.coverTangent ν C.chart z w)) ∧
          (∀ x ∈ O e, ∀ k v, |fderiv ℝ (lift k) x v| ≤ D * Real.sqrt (m x v v)) ∧
          ∀ x ∈ O e, ∀ frame : Fin 4 → V, (∀ i, m x (frame i) (frame i) = 1) →
            (∑ k : Fin 3, ∑ i : Fin 4, (fderiv ℝ (lift k) x (frame i)) ^ 2) ≤ 12 * D ^ 2


private theorem boundedDerivativeOfFlatProfile {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {left right : ℝ} (hleft : ∀ t ≤ 2, f t = left) (hright : ∀ t, 3 ≤ t → f t = right) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t, |deriv f t| ≤ L := by
  have hc : Continuous (fun t => |deriv f t|) := (hf.continuous_deriv (by simp)).abs
  obtain ⟨b, hb⟩ := (isCompact_Icc.image hc : IsCompact
    ((fun t : ℝ => |deriv f t|) '' Icc 2 3)).bddAbove
  refine ⟨max b 0, le_max_right _ _, ?_⟩
  intro t
  by_cases h : t ∈ Icc (2 : ℝ) 3
  · exact (hb ⟨t, h, rfl⟩).trans (le_max_left _ _)
  · have hzero : deriv f t = 0 := by
      by_cases ht : t < 2
      · have hNear : ∀ᶠ y : ℝ in 𝓝 t, y < 2 := Iio_mem_nhds ht
        have he : f =ᶠ[𝓝 t] fun _ => left := hNear.mono (fun _ hy => hleft _ hy.le)
        simpa only [deriv_const] using he.deriv_eq
      · have ht' : 3 < t := lt_of_not_ge (fun hle => h ⟨le_of_not_gt ht, hle⟩)
        have hNear : ∀ᶠ y : ℝ in 𝓝 t, 3 < y := Ioi_mem_nhds ht'
        have he : f =ᶠ[𝓝 t] fun _ => right := hNear.mono (fun _ hy => hright _ hy.le)
        simpa only [deriv_const] using he.deriv_eq
    simp [hzero]

private theorem zeroDerivativeOfConstantGerm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : V → ℝ} {x : V} {c : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ => c) : fderiv ℝ f x = 0 := by
  rw [h.fderiv_eq, fderiv_fun_const]
  rfl

private theorem derivativeBoundOnTimeProfile {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {O : Set V} {f time : V → ℝ} {φ : ℝ → ℝ} {D : ℝ}
    (hO : IsOpen O) (hTime : ContDiffOn ℝ ∞ time O) (hφ : ContDiff ℝ ∞ φ)
    (hOn : EqOn f (φ ∘ time) O) (hD : 0 ≤ D) (hBound : ∀ t, |deriv φ t| ≤ D)
    {x : V} (hx : x ∈ O) (v : V) {q : ℝ} (hUnit : (fderiv ℝ time x v) ^ 2 ≤ q) :
    |fderiv ℝ f x v| ≤ D * Real.sqrt q := by
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ O := hO.mem_nhds hx
  have he : f =ᶠ[𝓝 x] φ ∘ time := hNear.mono (fun _ hy => hOn hy)
  have ht := ((hTime x hx).contDiffAt hNear).differentiableAt (by simp)
  have hp := (hφ.differentiable (by simp)).differentiableAt (x := time x)
  rw [he.fderiv_eq, fderiv_comp x hp ht, ContinuousLinearMap.comp_apply,
    fderiv_eq_deriv_mul, abs_mul]
  exact mul_le_mul (hBound _) (Real.abs_le_sqrt hUnit) (abs_nonneg _) hD

private theorem frameSquareSumBound {D : ℝ} (hD : 0 ≤ D) (v : Fin 3 → Fin 4 → ℝ)
    (hv : ∀ k i, |v k i| ≤ D) :
    (∑ k : Fin 3, ∑ i : Fin 4, (v k i)^2) ≤ 12 * D^2 := by
  calc
    _ ≤ ∑ _k : Fin 3, ∑ _i : Fin 4, D^2 := by
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => ?_
      exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hD] using hv k i)
    _ = _ := by norm_num [nsmul_eq_mul]; ring

private def SameFullAxisTimeMetric : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  S.GeometryConditions →
  ∀ (s : Completion.Surface disk) (e : Bool),
    let C := S.atlas.charts s
    let V := Model 4
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let F := ASDGeometry.uniformizingMap G ν C.chart
    let E := ASDGeometry.openEndMap (d := disk) e
    let O := U ∩ F ⁻¹' (E '' {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val})
    let time := actualCompletedHeight disk ∘ F
    ∃ gc : SmoothMetric (n := 4) V,
      let g := S.metricData.metric
      let m := fun (x v w : V) =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ v w : V,
        m z.val v w = g.tensor (ASDAdjoint.coverPoint ν C.chart z)
          (ASDAdjoint.coverTangent ν C.chart z v) (ASDAdjoint.coverTangent ν C.chart z w)) ∧
      IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
      ∀ x ∈ O, ∀ v : V, (fderiv ℝ time x v)^2 ≤ m x v v

private theorem actualFullAxisTimeMetric : SameFullAxisTimeMetric.{u} := by
  intro K disk ν omega S G _charts _manifold hGeom s e
  obtain ⟨gc, hMetric, hOpen, hSmooth, _, hUnit, _⟩ :=
    OriginalASDFullAxisTimeProfilesHaveTheirLiteralHigherCovariantDerivatives.the_same_original_parallel_time_has_its_literal_all_order_profile_jets_on_the_full_axis
      S hGeom s e
  exact ⟨gc, hMetric, hOpen, hSmooth, fun x hx v => (hUnit x hx v v).2⟩

open private literalOriginalJudgment from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles

set_option maxHeartbeats 1200000 in
private theorem assembleFullAxisLocalization
    (ambient : literalOriginalJudgment.{u}) (axis : SameFullAxisTimeMetric.{u}) :
    ExpectedSameFullAxisLocalizationData.{u} := by
  classical
  intro K disk ν omega S G M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E height Kbody angle sine cosine hGeom
  obtain ⟨hSine, hCosine, _, _, hEarly, hLate, _, _, _, endWeight, body, hEndSmooth,
    hBodySmooth, hBodyCompact, hEndBounds, hBodyBounds, hAtEnd, hOutside, hSquare,
    hBodySupport, hEndSupport⟩ := ambient S
  obtain ⟨Lsin, _, hSinBound⟩ := boundedDerivativeOfFlatProfile hSine
    (fun t ht => (hEarly t ht).1) (fun t ht => (hLate t ht).1)
  obtain ⟨Lcos, _, hCosBound⟩ := boundedDerivativeOfFlatProfile hCosine
    (fun t ht => (hEarly t ht).2) (fun t ht => (hLate t ht).2)
  let D : ℝ := max 1 (max Lsin Lcos)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left 1 _)
  let χ : Fin 3 → M → ℝ := ![body, endWeight false, endWeight true]
  have hχBounds (x : M) (k : Fin 3) : 0 ≤ χ k x ∧ χ k x ≤ 1 := by
    fin_cases k
    · exact hBodyBounds x
    · exact hEndBounds false x
    · exact hEndBounds true x
  have hχSquares (x : M) : (∑ k : Fin 3, (χ k x)^2) = 1 := by
    simp [Fin.sum_univ_three, χ, hSquare x]
  have hCompact : IsCompact Kbody := actualCompletedHeight_sublevel_isCompact disk 3 (by norm_num)
  refine ⟨hCompact, body, endWeight, D, hD, hEndSmooth, hBodySmooth, hBodyCompact,
    hBodySupport, hEndSupport, hAtEnd, hOutside, hχBounds, hχSquares, ?_⟩
  intro s C V U F O lift
  let time : V → ℝ := height ∘ F
  let profiles (e : Bool) : Fin 3 → ℝ → ℝ :=
    if e then ![cosine, (fun _ => 0), sine] else ![cosine, sine, (fun _ => 0)]
  let lastValue (e : Bool) : Fin 3 → ℝ :=
    if e then ![(0 : ℝ), 0, 1] else ![(0 : ℝ), 1, 0]
  have hProfileSmooth (e : Bool) (k : Fin 3) : ContDiff ℝ ∞ (profiles e k) := by
    cases e <;> fin_cases k <;> first | exact hCosine | exact hSine | exact contDiff_const
  have hProfileBound (e : Bool) (k : Fin 3) (t : ℝ) : |deriv (profiles e k) t| ≤ D := by
    cases e <;> fin_cases k
    · exact (hCosBound t).trans ((le_max_right Lsin Lcos).trans (le_max_right 1 _))
    · exact (hSinBound t).trans ((le_max_left Lsin Lcos).trans (le_max_right 1 _))
    · change |deriv (fun _ : ℝ => (0 : ℝ)) t| ≤ D
      simpa only [deriv_const, abs_zero] using hD.le
    · exact (hCosBound t).trans ((le_max_right Lsin Lcos).trans (le_max_right 1 _))
    · change |deriv (fun _ : ℝ => (0 : ℝ)) t| ≤ D
      simpa only [deriv_const, abs_zero] using hD.le
    · exact (hSinBound t).trans ((le_max_left Lsin Lcos).trans (le_max_right 1 _))
  have hProfileLate (e : Bool) (k : Fin 3) (t : ℝ) (ht : 3 ≤ t) :
      profiles e k t = lastValue e k := by
    have ⟨hsin, hcos⟩ := hLate t ht
    cases e <;> fin_cases k
    · exact hcos
    · exact hsin
    · rfl
    · exact hcos
    · rfl
    · exact hsin
  let metric (e : Bool) : SmoothMetric (n := 4) V := Classical.choose (axis S hGeom s e)
  have hAxis e := Classical.choose_spec (axis S hGeom s e)
  have hOpen (e : Bool) : IsOpen (O e) := (hAxis e).2.1
  have hTime (e : Bool) : ContDiffOn ℝ ∞ time (O e) := (hAxis e).2.2.1
  have hOnProfile (e : Bool) (k : Fin 3) : EqOn (lift k) (profiles e k ∘ time) (O e) := by
    intro x hx
    obtain ⟨_, z, _, hImage⟩ := hx
    have hHeight : time x = z.2.val := by
      change actualCompletedHeight disk (F x) = _
      rw [← hImage]
      exact actualCompletedHeight_openEnd disk e z
    change χ k (F x) = profiles e k (time x)
    rw [hHeight, ← hImage]
    have ⟨hEnd, hOther, hBody⟩ := hAtEnd e z
    cases e <;> fin_cases k
    · exact hBody
    · exact hEnd
    · exact hOther
    · exact hBody
    · exact hOther
    · exact hEnd
  let far (e : Bool) : Set M := actualFarAmbient disk e 2
  let W : Set V := U ∩ F ⁻¹' (far false ∪ far true)ᶜ
  let outsideValue : Fin 3 → ℝ := ![(1 : ℝ), 0, 0]
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hF : ContinuousOn F U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hx => hx)
  have hFarClosed (e : Bool) : IsClosed (far e) := actualFarAmbient_isClosed disk e 2 (by norm_num)
  have hW : IsOpen W :=
    hF.isOpen_inter_preimage hU ((hFarClosed false).union (hFarClosed true)).isOpen_compl
  have hFarInEnd (x : V) (hx : x ∈ U) (e : Bool) (hfar : F x ∈ far e) : x ∈ O e := by
    obtain ⟨z, hDepth, hImage⟩ :=
      (actualFarAmbient_iff_end_coordinates disk e 2 (by norm_num) (F x)).mp hfar
    exact ⟨hx, z, (by linarith : 1 < z.2.val), hImage⟩
  have hOutsideW (x : V) (hx : x ∈ U) (hOut : x ∉ O false ∪ O true) : x ∈ W := by
    refine ⟨hx, ?_⟩
    intro hFar
    exact hOut (hFar.elim (fun hf => Or.inl (hFarInEnd x hx false hf))
      (fun ht => Or.inr (hFarInEnd x hx true ht)))
  have hOnOutside (k : Fin 3) : EqOn (lift k) (fun _ => outsideValue k) W := by
    intro x hx
    have hNotFar (e : Bool) : F x ∉ far e := by
      intro he
      apply hx.2
      cases e
      · exact Or.inl he
      · exact Or.inr he
    have hZero (e : Bool) : endWeight e (F x) = 0 := by
      by_contra hn
      exact hNotFar e (hEndSupport e (subset_tsupport _ (Function.mem_support.mpr hn)))
    have hBodySq : body (F x)^2 = 1 := by simpa [hZero false, hZero true] using hSquare (F x)
    have hBody : body (F x) = 1 := (sq_eq_one_iff.mp hBodySq).resolve_right (by
      have hNonneg := (hBodyBounds (F x)).1
      linarith)
    change χ k (F x) = outsideValue k
    fin_cases k
    · exact hBody
    · exact hZero false
    · exact hZero true
  have hSmooth (k : Fin 3) : ContDiffOn ℝ ∞ (lift k) U := by
    intro x hx
    have atEnd (e : Bool) (he : x ∈ O e) : ContDiffWithinAt ℝ ∞ (lift k) U x := by
      have he' := ((hProfileSmooth e k).comp_contDiffOn (hTime e)).congr (hOnProfile e k)
      exact ((he' x he).contDiffAt ((hOpen e).mem_nhds he)).contDiffWithinAt
    by_cases h : x ∈ O false ∪ O true
    · exact h.elim (atEnd false) (atEnd true)
    · have hw := hOutsideW x hx h
      have ho : ContDiffOn ℝ ∞ (lift k) W := contDiffOn_const.congr (hOnOutside k)
      exact ((ho x hw).contDiffAt (hW.mem_nhds hw)).contDiffWithinAt
  have hDerivHigh (x : V) (hx : x ∈ U) (hHigh : F x ∉ Kbody) (k : Fin 3) :
      fderiv ℝ (lift k) x = 0 := by
    have hDepth : 3 < time x := lt_of_not_ge hHigh
    obtain ⟨e, z, hFar, hImage⟩ := actual_completed_height_above_core_is_on_an_original_end
      disk 3 (by norm_num) (F x) hDepth
    have hxEnd : x ∈ O e := ⟨hx, z, (by linarith : 1 < z.2.val), hImage⟩
    have hNear := (hOpen e).mem_nhds hxEnd
    have ht := (hTime e).continuousOn.continuousAt hNear
    have hg : lift k =ᶠ[𝓝 x] fun _ => lastValue e k := by
      filter_upwards [hNear, ht (lt_mem_nhds hDepth)] with y hy hDepth'
      exact (hOnProfile e k hy).trans (hProfileLate e k (time y) hDepth'.le)
    exact zeroDerivativeOfConstantGerm hg
  have hDerivOutside (x : V) (hx : x ∈ U) (hOut : x ∉ O false ∪ O true) (k : Fin 3) :
      fderiv ℝ (lift k) x = 0 := by
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ W := hW.mem_nhds (hOutsideW x hx hOut)
    exact zeroDerivativeOfConstantGerm (hNear.mono (fun _ hy => hOnOutside k hy))
  refine ⟨hSmooth, hDerivHigh, hDerivOutside, ?_⟩
  intro e
  refine ⟨metric e, ?_⟩
  intro g m
  have hMetric := (hAxis e).1
  have hUnit := (hAxis e).2.2.2
  have hBound (x : V) (hx : x ∈ O e) (k : Fin 3) (v : V) :
      |fderiv ℝ (lift k) x v| ≤ D * Real.sqrt (m x v v) :=
    derivativeBoundOnTimeProfile (hOpen e) (hTime e) (hProfileSmooth e k)
      (hOnProfile e k) hD.le (hProfileBound e k) hx v (hUnit x hx v)
  refine ⟨hMetric, hBound, ?_⟩
  intro x hx frame hFrame
  apply frameSquareSumBound hD.le (fun k i => fderiv ℝ (lift k) x (frame i))
  intro k i
  have hh := hBound x hx k (frame i)
  rwa [hFrame i, Real.sqrt_one, mul_one] at hh

/-- The original ambient partition has smooth lifts on the entire uniformizing source.
Its differential bounds use the actual full-axis metric of each original end. -/
theorem the_same_actual_full_axis_cutoffs_supply_scalar_hodge_localization :
    ExpectedSameFullAxisLocalizationData.{u} :=
  assembleFullAxisLocalization
    OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles.same_actual_ambient_square_partition_has_exact_separated_end_time_profiles.{u}
    actualFullAxisTimeMetric.{u}

end KnotHolonomy.ProofExecution20261113.OriginalScalarHodgeCutoffsHaveTheirSameFullAxisLocalizationData
