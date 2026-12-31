import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarJetsControlTheSameThreeFullCoverDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalChartNormalizesItsActualGramAndDeck

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDParallelTimeFunctionIsSmoothAcrossTheActualFullAxis

open _root_.Topology
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1200:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2d5bb70f1f23_B1200_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
let V := Model 4;
let AX : Set V := {x | ASDGeometry.normalProjection x = 0};
∀ (U : Set V), IsOpen U →
  ∀ (Γ : V → V →L[ℝ] V →L[ℝ] V) (f : V → ℝ),
    ContDiffOn ℝ ∞ Γ U →
    ContinuousOn f U → ContDiffOn ℝ ∞ f (U \ AX) →
    (∀ a ∈ U, ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      Metric.ball a r ⊆ U ∧
      ∀ x ∈ Metric.ball a r \ AX, ‖fderiv ℝ f x‖ ≤ C) →
    (∀ x ∈ U \ AX, ∀ v w : V,
      (fderiv ℝ (fderiv ℝ f) x) v w = fderiv ℝ f x (Γ x v w)) →
    ContDiffOn ℝ ∞ f U ∧
    ∀ x ∈ U, ∀ v w : V,
      (fderiv ℝ (fderiv ℝ f) x) v w = fderiv ℝ f x (Γ x v w)

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"


private abbrev V := Model 4
private abbrev Axis : Set V := {x | ASDGeometry.normalProjection x = 0}

private theorem axis_closed : IsClosed Axis :=
  isClosed_eq ASDGeometry.normalProjection.continuous continuous_const

private theorem project_included_basis (i : Fin 2) :
    ASDGeometry.normalProjection (ASDGeometry.normalInclusion (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      EuclideanSpace.basisFun (Fin 2) ℝ i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [ASDGeometry.normalProjection,ASDGeometry.normalInclusion,
      EuclideanSpace.inner_single_left,EuclideanSpace.basisFun_apply]

/-- A linear normal coordinate transverse to the projected segment, with a normalized
direction in the actual normal plane. -/
private theorem transverse_normal (d : V) :
    ∃ (l : V →L[ℝ] ℝ) (w : V), l d = 0 ∧ l w = 1 ∧ ∀ x ∈ Axis, l x = 0 := by
  let p (i : Fin 2) : V →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp ASDGeometry.normalProjection
  let e (i : Fin 2) : V := ASDGeometry.normalInclusion (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hp (i : Fin 2) (x : V) (hx : x ∈ Axis) : p i x = 0 := by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (ASDGeometry.normalProjection x) = 0
    have hz : ASDGeometry.normalProjection x = 0 := hx
    rw [hz,map_zero]
  have he (i j : Fin 2) : p i (e j) = if i = j then 1 else 0 := by
    change (ASDGeometry.normalProjection (e j)).ofLp i = _
    rw [show ASDGeometry.normalProjection (e j) = EuclideanSpace.basisFun (Fin 2) ℝ j from
      project_included_basis j]
    by_cases h : i = j
    · subst j
      simp [EuclideanSpace.basisFun_apply]
    · simp [EuclideanSpace.basisFun_apply,h]
  by_cases h : p 0 d = 0
  · exact ⟨p 0,e 0,h,by rw [he,ite_eq_left rfl],hp 0⟩
  · refine ⟨p 1 - (p 1 d / p 0 d) • p 0,e 1,?_,?_,?_⟩
    · simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,div_mul_cancel₀ _ h,sub_self]
    · simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,he]
      norm_num
    · intro x hx
      simp only [_root_.sub_apply,_root_.smul_apply,hp _ x hx,smul_zero,sub_zero]

private theorem segment_normal_displacement (x y : V) :
    ∃ w : V, ∀ t : ℝ, 0 < t → ∀ z ∈ segment ℝ (x + t • w) (y + t • w), z ∉ Axis := by
  obtain ⟨l,u,hd,hu,hAxis⟩ := transverse_normal (y-x)
  let w : V := if 0 ≤ l x then u else -u
  have hshift (t : ℝ) (ht : 0 < t) : l x + t * l w ≠ 0 := by
    by_cases h : 0 ≤ l x
    · simp only [w,ite_eq_left h,hu,mul_one]
      exact (add_pos_of_nonneg_of_pos h ht).ne'
    · simp only [w,ite_eq_right h,map_neg,hu,mul_neg,mul_one]
      exact (show l x + -t < 0 by linarith).ne
  refine ⟨w,?_⟩
  intro t ht z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨s,_,rfl⟩ := hz
  have hdiff : y + t • w - (x + t • w) = y - x := by abel
  have hEval : l (AffineMap.lineMap (x + t • w) (y + t • w) s) = l x + t * l w := by
    rw [AffineMap.lineMap_apply_module',hdiff]
    simp only [map_add,map_smul,hd,smul_eq_mul,mul_zero,zero_add]
  exact fun h => hshift t ht (hEval.symm.trans (hAxis _ h))

run_cmd recordBoundary "THE_ACTUAL_TWO_NORMAL_COORDINATES_GIVE_SHIFTED_REGULAR_SEGMENTS"



/-- Transfer the usual convex mean-value estimate to a segment that may meet the
axis, using parallel translated segments and endpoint continuity. -/
private theorem norm_sub_le_across_axis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Set V} (hB : IsOpen B) (hConv : Convex ℝ B)
    {f : V → F} {df : V → V →L[ℝ] F} {C : ℝ}
    (hdf : ∀ z ∈ B \ Axis, HasFDerivAt f (df z) z)
    (hBound : ∀ z ∈ B \ Axis, ‖df z‖ ≤ C)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B)
    (hfx : ContinuousWithinAt f B x) (hfy : ContinuousWithinAt f B y) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  obtain ⟨w,hw⟩ := segment_normal_displacement x y
  let L : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] 0
  let hNe : L.NeBot := inferInstanceAs ((𝓝[>] (0 : ℝ)).NeBot)
  let xx (t : ℝ) := x + t • w
  let yy (t : ℝ) := y + t • w
  have hxc : Continuous xx := continuous_const.add (continuous_id.smul continuous_const)
  have hyc : Continuous yy := continuous_const.add (continuous_id.smul continuous_const)
  have hxt : Tendsto xx L (𝓝 x) := by
    simpa only [xx,zero_smul,add_zero] using
      (hxc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hyt : Tendsto yy L (𝓝 y) := by
    simpa only [yy,zero_smul,add_zero] using
      (hyc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hex : ∀ᶠ t in L, xx t ∈ B := hxt.eventually (hB.mem_nhds hx)
  have hey : ∀ᶠ t in L, yy t ∈ B := hyt.eventually (hB.mem_nhds hy)
  have hpos : ∀ᶠ t in L, 0 < t := self_mem_nhdsWithin
  have h1 : Tendsto (f ∘ xx) L (𝓝 (f x)) :=
    hfx.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xx hxt hex)
  have h2 : Tendsto (f ∘ yy) L (𝓝 (f y)) :=
    hfy.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within yy hyt hey)
  apply le_of_tendsto (hx := hNe) ((h2.sub h1).norm)
  filter_upwards [hpos,hex,hey] with t ht hxt' hyt'
  have hSub : segment ℝ (xx t) (yy t) ⊆ B \ Axis := by
    intro z hz
    exact ⟨hConv.segment_subset hxt' hyt' hz,hw t ht z hz⟩
  have hh := (convex_segment (𝕜 := ℝ) (xx t) (yy t)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hdf z (hSub hz)).hasFDerivWithinAt) (fun z hz => hBound z (hSub hz))
    (left_mem_segment ℝ (xx t) (yy t)) (right_mem_segment ℝ (xx t) (yy t))
  have hd : yy t - xx t = y - x := by
    change (y + t • w) - (x + t • w) = y - x
    abel
  exact hh.trans_eq (congrArg (fun v : V => C * ‖v‖) hd)

/-- A continuous candidate differential extends the genuine derivative on the
deleted open set. Apply the shifted estimate to the remainder after subtracting
the first-order term at the point. -/
private theorem hasFDerivAt_from_regular_points {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f : V → F} (hf : ContinuousOn f U)
    {A : V → V →L[ℝ] F} (hA : ContinuousOn A U)
    (hDer : ∀ z ∈ U \ Axis, HasFDerivAt f (A z) z) (x : V) (hx : x ∈ U) :
    HasFDerivAt f (A x) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro eps heps
  have hc : ContinuousAt A x := (hA x hx).continuousAt (hU.mem_nhds hx)
  have hAx : ∀ᶠ y in 𝓝 x, ‖A y - A x‖ < eps := by
    have hNear : ∀ᶠ y in 𝓝 x, A y ∈ Metric.ball (A x) eps :=
      hc.tendsto.eventually (Metric.ball_mem_nhds _ heps)
    simpa only [Metric.mem_ball,dist_eq_norm] using hNear
  have hUat : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have hBoth : U ∩ {y | ‖A y - A x‖ < eps} ∈ 𝓝 x := hUat.and hAx
  obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhds_iff.mp hBoth
  let B := Metric.ball x r
  let g : V → F := fun y => f y - A x y
  have hBsmall : B ⊆ U := fun y hy => (hsmall hy).1
  have hCont : ContinuousOn g B := (hf.mono hBsmall).sub (A x).continuous.continuousOn
  have hD (y : V) (hy : y ∈ B \ Axis) : HasFDerivAt g (A y - A x) y :=
    (hDer y ⟨hBsmall hy.1,hy.2⟩).sub (A x).hasFDerivAt
  have hDb (y : V) (hy : y ∈ B \ Axis) : ‖A y - A x‖ ≤ eps := (hsmall hy.1).2.le
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ B := Metric.ball_mem_nhds _ hr
  refine hNear.mono (fun y hy => ?_)
  have hxB : x ∈ B := Metric.mem_ball_self hr
  have hh := norm_sub_le_across_axis Metric.isOpen_ball (convex_ball x r) hD hDb
    hxB hy (hCont x hxB) (hCont y hy)
  have he : g y - g x = f y - f x - A x (y-x) := by
    change (f y - A x y) - (f x - A x x) = f y - f x - A x (y-x)
    rw [map_sub]
    abel
  rwa [he] at hh

run_cmd recordBoundary "SHIFTED_MEAN_VALUE_IDENTIFIES_THE_CONTINUOUS_CANDIDATE_DIFFERENTIAL"



private abbrev Covector := V →L[ℝ] ℝ
private abbrev Christoffel := V →L[ℝ] V →L[ℝ] V
private abbrev CovectorJet := V →L[ℝ] Covector

private def christoffelAction (a : Covector) (g : Christoffel) : CovectorJet :=
  ((ContinuousLinearMap.compL ℝ V V ℝ) a).comp g

private theorem contDiffOn_christoffelAction {n : ℕ∞ω} {B : Set V}
    {a : V → Covector} {g : V → Christoffel}
    (ha : ContDiffOn ℝ n a B) (hg : ContDiffOn ℝ n g B) :
    ContDiffOn ℝ n (fun x => christoffelAction (a x) (g x)) B := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  change ContDiffOn ℝ n (fun x => a x (g x v w)) B
  have hv : ContDiffOn ℝ n (fun x => g x v) B := hg.clm_apply contDiffOn_const
  have hw : ContDiffOn ℝ n (fun x => g x v w) B := hv.clm_apply contDiffOn_const
  exact ha.clm_apply hw

private theorem christoffelAction_value (a : Covector) (g : Christoffel) (v w : V) :
    christoffelAction a g v w = a (g v w) := rfl

private theorem christoffelAction_bound (a : Covector) (g : Christoffel) :
    ‖christoffelAction a g‖ ≤ ‖a‖ * ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (christoffelAction a g)
    (mul_nonneg a.opNorm_nonneg g.opNorm_nonneg)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound (christoffelAction a g v)
    (mul_nonneg (mul_nonneg a.opNorm_nonneg g.opNorm_nonneg) (norm_nonneg v))
  intro w
  rw [christoffelAction_value]
  calc
    ‖a (g v w)‖ ≤ ‖a‖ * ‖g v w‖ := a.le_opNorm _
    _ ≤ ‖a‖ * (‖g v‖ * ‖w‖) := mul_le_mul_of_nonneg_left ((g v).le_opNorm w) a.opNorm_nonneg
    _ ≤ ‖a‖ * ((‖g‖ * ‖v‖) * ‖w‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (g.le_opNorm v) (norm_nonneg w)) a.opNorm_nonneg
    _ = _ := by ring

private theorem parallel_regular_on_ball
    {B : Set V} (hB : IsOpen B) (hCv : Convex ℝ B)
    (G : V → Christoffel) (f : V → ℝ) (hG : ContDiffOn ℝ ∞ G B) (hf : ContinuousOn f B)
    (hfOff : ContDiffOn ℝ ∞ f (B \ Axis)) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hFbound : ∀ x ∈ B \ Axis, ‖fderiv ℝ f x‖ ≤ C)
    (hGbound : ∀ x ∈ B, ‖G x‖ ≤ M)
    (hEquation : ∀ x ∈ B \ Axis, ∀ v w : V,
      (fderiv ℝ (fderiv ℝ f) x) v w = fderiv ℝ f x (G x v w)) :
    ContDiffOn ℝ ∞ f B ∧
    ∀ x ∈ B, ∀ v w : V,
      (fderiv ℝ (fderiv ℝ f) x) v w = fderiv ℝ f x (G x v w) := by
  let a0 : V → Covector := fderiv ℝ f
  have hOff : IsOpen (B \ Axis) := hB.sdiff axis_closed
  have hASmooth : ContDiffOn ℝ ∞ a0 (B \ Axis) :=
    hfOff.fderiv_of_isOpen hOff (by simp)
  have hDiff (x : V) (hx : x ∈ B \ Axis) : DifferentiableAt ℝ a0 x :=
    ((hASmooth x hx).contDiffAt (hOff.mem_nhds hx)).differentiableAt (by simp)
  have hDer (x : V) (hx : x ∈ B \ Axis) :
      HasFDerivAt a0 (christoffelAction (a0 x) (G x)) x := by
    have hEq : fderiv ℝ a0 x = christoffelAction (a0 x) (G x) := by
      refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
      exact hEquation x hx v w
    rw [← hEq]
    exact (hDiff x hx).hasFDerivAt
  have hNorm (x : V) (hx : x ∈ B \ Axis) : ‖christoffelAction (a0 x) (G x)‖ ≤ C * M :=
    (christoffelAction_bound _ _).trans
      (mul_le_mul (hFbound x hx) (hGbound x hx.1) (G x).opNorm_nonneg hC)
  let K : NNReal := ⟨C*M,mul_nonneg hC hM⟩
  have hLip : LipschitzOnWith K a0 (B \ Axis) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    exact norm_sub_le_across_axis hB hCv hDer hNorm hy.1 hx.1
      (hDiff y hy).continuousAt.continuousWithinAt (hDiff x hx).continuousAt.continuousWithinAt
  obtain ⟨a,ha,haEq⟩ := hLip.extend_finite_dimension
  have cA : ContinuousOn a B := ha.continuous.continuousOn
  have hF (x : V) (hx : x ∈ B) : HasFDerivAt f (a x) x := by
    apply hasFDerivAt_from_regular_points hB hf cA _ x hx
    intro z hz
    rw [← haEq hz]
    exact (((hfOff z hz).contDiffAt (hOff.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hfEq : EqOn (fderiv ℝ f) a B := fun x hx => (hF x hx).fderiv
  let b : V → CovectorJet := fun x => christoffelAction (a x) (G x)
  have cb : ContinuousOn b B :=
    contDiffOn_zero.mp (contDiffOn_christoffelAction (contDiffOn_zero.mpr cA) (hG.of_le (by simp)))
  have hA (x : V) (hx : x ∈ B) : HasFDerivAt a (b x) x := by
    apply hasFDerivAt_from_regular_points hB cA cb _ x hx
    intro z hz
    have hzNear : ∀ᶠ y in 𝓝 z, y ∈ B \ Axis := hOff.mem_nhds hz
    have he : a =ᶠ[𝓝 z] a0 := hzNear.mono (fun y hy => (haEq hy).symm)
    have h := (hDer z hz).congr_of_eventuallyEq he
    rw [haEq hz] at h
    exact h
  have haDiff : DifferentiableOn ℝ a B := fun x hx => (hA x hx).differentiableAt.differentiableWithinAt
  have hAS : ContDiffOn ℝ ∞ a B := by
    apply contDiffOn_infty.mpr
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr cA
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hB]
      refine ⟨haDiff,by simp,?_⟩
      have hb : ContDiffOn ℝ n b B :=
        contDiffOn_christoffelAction ih (hG.of_le (by simp))
      exact hb.congr (fun x hx => (hA x hx).fderiv)
  refine ⟨(contDiffOn_infty_iff_fderiv_of_isOpen hB).mpr
    ⟨fun x hx => (hF x hx).differentiableAt.differentiableWithinAt,
      hAS.congr (fun x hx => hfEq hx)⟩,?_⟩
  intro x hx v w
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ B := hB.mem_nhds hx
  have hEq : fderiv ℝ f =ᶠ[𝓝 x] a := hNear.mono hfEq
  rw [hEq.fderiv_eq,(hA x hx).fderiv]
  exact (hfEq hx).symm ▸ christoffelAction_value (a x) (G x) v w

run_cmd recordBoundary "CONTINUOUS_COVECTOR_EXTENSION_AND_ACTUAL_CHRISTOFFEL_BOOTSTRAP"


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem same_scalar_with_the_actual_parallel_first_jet_extends_smoothly_across_the_deleted_axis : literalOriginalJudgment := by

  intro U hU Gamma f hGamma hf hfOff hBound hEquation
  have localProof (a : V) (ha : a ∈ U) :
      ∃ r > (0 : ℝ), ContDiffOn ℝ ∞ f (Metric.ball a r) ∧
        ∀ v w : V, (fderiv ℝ (fderiv ℝ f) a) v w = fderiv ℝ f a (Gamma a v w) := by
    obtain ⟨r,hr,C,hC,hSub,hCbound⟩ := hBound a ha
    let s := r/2
    have hs : 0 < s := half_pos hr
    have hClosed : Metric.closedBall a s ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hSub
    have hSU : Metric.ball a s ⊆ U := Metric.ball_subset_closedBall.trans hClosed
    have hSOff : Metric.ball a s \ Axis ⊆ U \ Axis := fun x hx => ⟨hSU hx.1,hx.2⟩
    have hGComp : ContinuousOn Gamma (Metric.closedBall a s) := (hGamma.mono hClosed).continuousOn
    have hBoundGamma : ∃ M : ℝ, ∀ x ∈ Metric.closedBall a s, ‖Gamma x‖ ≤ M :=
      (isCompact_closedBall a s).exists_bound_of_continuousOn (f := Gamma) hGComp
    obtain ⟨M,hMbound⟩ := hBoundGamma
    have hM : 0 ≤ M := (Gamma a).opNorm_nonneg.trans (hMbound a (Metric.mem_closedBall_self hs.le))
    have hGammaB (x : V) (hx : x ∈ Metric.ball a s) : ‖Gamma x‖ ≤ M :=
      hMbound x (Metric.ball_subset_closedBall hx)
    have hFder (x : V) (hx : x ∈ Metric.ball a s \ Axis) : ‖fderiv ℝ f x‖ ≤ C :=
      hCbound x ⟨Metric.ball_subset_ball (half_lt_self hr).le hx.1,hx.2⟩
    obtain ⟨hsmooth,hEss⟩ := parallel_regular_on_ball Metric.isOpen_ball (convex_ball a s)
      Gamma f (hGamma.mono hSU) (hf.mono hSU) (hfOff.mono hSOff) hC hM
      hFder hGammaB (fun x hx => hEquation x (hSOff hx))
    exact ⟨s,hs,hsmooth,hEss a (Metric.mem_ball_self hs)⟩
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨r,hr,hs,_⟩ := localProof x hx
    exact ((hs x (Metric.mem_ball_self hr)).contDiffAt (Metric.ball_mem_nhds _ hr)).contDiffWithinAt
  · intro x hx
    obtain ⟨_,_,_,he⟩ := localProof x hx
    exact he


run_cmd recordBoundary "SOURCE_EOF"
#print axioms same_scalar_with_the_actual_parallel_first_jet_extends_smoothly_across_the_deleted_axis

end KnotHolonomy.ProofExecution20261113.OriginalASDParallelTimeFunctionIsSmoothAcrossTheActualFullAxis
