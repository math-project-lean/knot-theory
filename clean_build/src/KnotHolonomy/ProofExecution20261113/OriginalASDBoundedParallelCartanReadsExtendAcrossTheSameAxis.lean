import KnotHolonomy.ProofExecution20261113.OriginalASDParallelTimeFunctionIsSmoothAcrossTheActualFullAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDIncomingEndHasItsLiteralUnitParallelCartanSection
import KnotHolonomy.ProofExecution20261113.OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBoundedParallelCartanReadsExtendAcrossTheSameAxis

open _root_.Topology
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1441:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_968714d554dc_B1441_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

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



private abbrev Color (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev End (d : ℕ) := Color d →L[ℝ] Color d
private abbrev Connection (d : ℕ) := V →L[ℝ] End d
private abbrev Direction (i : Fin 4) : V := EuclideanSpace.single i (1 : ℝ)
private abbrev deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : V → F) (x : V) : F := fderiv ℝ f x (Direction i)
private abbrev iterate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : List (Fin 4)) (f : V → F) := word.foldr deriv f

private theorem dense_off_axis {S : Set V} (hS : IsOpen S) {x : V} (hx : x ∈ S) :
    x ∈ closure (S \ Axis) := by
  obtain ⟨w,hw⟩ := segment_normal_displacement x x
  let curve (t : ℝ) := x + t • w
  have hc : Continuous curve := continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto curve (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa only [curve,zero_smul,add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hIn : ∀ᶠ t in 𝓝[>] (0 : ℝ), curve t ∈ S := ht.eventually (hS.mem_nhds hx)
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  apply mem_closure_of_tendsto ht
  filter_upwards [hIn,hPos] with t hSt hTt
  exact ⟨hSt,hw t hTt _ (left_mem_segment ℝ _ _)⟩

private theorem same_from_off_axis {F : Type*} [TopologicalSpace F] [T2Space F]
    {S : Set V} (hS : IsOpen S) {f g : V → F}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (he : EqOn f g (S \ Axis)) :
    EqOn f g S := by
  intro x hx
  have hNe : (𝓝[S \ Axis] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_off_axis hS hx)
  have h₁ := (hf x hx).mono (show S \ Axis ⊆ S from sdiff_subset)
  have h₂ := (hg x hx).mono (show S \ Axis ⊆ S from sdiff_subset)
  have hNear : ∀ᶠ z in 𝓝[S \ Axis] x, z ∈ S \ Axis := self_mem_nhdsWithin
  have he' : f =ᶠ[𝓝[S \ Axis] x] g := hNear.mono fun _ hz => he hz
  exact tendsto_nhds_unique h₁.tendsto (h₂.tendsto.congr' he'.symm)

private theorem deck_continuous (ν : ℕ) (j : ℤ) : Continuous (ASDAdjoint.deckCoordinates ν j) :=
  ASDGeometry.tangentialProjection.continuous.add
    (ASDGeometry.normalInclusion.continuous.comp
      ((KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation
        (ASDAdjoint.deckCircle ν j)).continuous.comp ASDGeometry.normalProjection.continuous))

private def parallelDerivative {d : ℕ} (B : Connection d) (a : Color d) : V →L[ℝ] Color d :=
  -(B.flip a)

private theorem parallelDerivative_bound {d : ℕ} (B : Connection d) (a : Color d) :
    ‖parallelDerivative B a‖ ≤ ‖B‖ * ‖a‖ := by
  simpa only [parallelDerivative,norm_neg,ContinuousLinearMap.opNorm_flip] using B.flip.le_opNorm a

private theorem parallelDerivative_smooth {d : ℕ} {n : ℕ∞ω} {S : Set V}
    {B : V → Connection d} {f : V → Color d}
    (hB : ContDiffOn ℝ n B S) (hf : ContDiffOn ℝ n f S) :
    ContDiffOn ℝ n (fun x => parallelDerivative (B x) (f x)) S := by
  apply contDiffOn_clm_apply.mpr
  intro v
  change ContDiffOn ℝ n (fun x => -(B x v (f x))) S
  exact ((hB.clm_apply contDiffOn_const).clm_apply hf).neg

private theorem extended_parallel_criterion {d : ℕ} {S : Set V} (hS : IsOpen S)
    (B : V → Connection d) (hB : ContDiffOn ℝ ∞ B S)
    (f ext : V → Color d) (hCont : ContinuousOn ext S)
    (hRead : EqOn ext f (S \ Axis))
    (hDer : ∀ x ∈ S \ Axis, HasFDerivAt f (parallelDerivative (B x) (f x)) x) :
    ContDiffOn ℝ ∞ ext S ∧ ∀ x ∈ S, ∀ v : V, fderiv ℝ ext x v = -(B x v (ext x)) := by
  let D : V → V →L[ℝ] Color d := fun x => parallelDerivative (B x) (ext x)
  have cD : ContinuousOn D S :=
    contDiffOn_zero.mp (parallelDerivative_smooth (hB.of_le (by simp)) (contDiffOn_zero.mpr hCont))
  have hF (x : V) (hx : x ∈ S) : HasFDerivAt ext (D x) x := by
    apply hasFDerivAt_from_regular_points hS hCont cD _ x hx
    intro z hz
    have hNear : ∀ᶠ y in 𝓝 z, y ∈ S \ Axis := (hS.sdiff axis_closed).mem_nhds hz
    have hEq : ext =ᶠ[𝓝 z] f := hNear.mono fun _ hy => hRead hy
    have h := (hDer z hz).congr_of_eventuallyEq hEq
    change HasFDerivAt ext (parallelDerivative (B z) (ext z)) z
    rw [hRead hz]
    exact h
  have hDiff : DifferentiableOn ℝ ext S := fun x hx => (hF x hx).differentiableAt.differentiableWithinAt
  have hSmooth : ContDiffOn ℝ ∞ ext S := by
    apply contDiffOn_infty.mpr
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr hCont
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hS]
      refine ⟨hDiff,by simp,?_⟩
      have hd : ContDiffOn ℝ n D S := parallelDerivative_smooth (hB.of_le (by simp)) ih
      exact hd.congr (fun x hx => (hF x hx).fderiv)
  exact ⟨hSmooth,fun x hx v => congrArg (fun L : V →L[ℝ] Color d => L v) (hF x hx).fderiv⟩

run_cmd recordBoundary "SAME_PARALLEL_EQUATION_SMOOTHNESS_AND_DENSE_AXIS_IDENTIFICATION"

private def parallelCoefficient {d : ℕ} (B : V → Connection d) :
    List (Fin 4) → V → End d
  | [] => fun _ => ContinuousLinearMap.id ℝ (Color d)
  | i :: w => fun x =>
      deriv i (parallelCoefficient B w) x -
        (parallelCoefficient B w x).comp (B x (Direction i))

private theorem parallelCoefficient_smooth {d : ℕ} {U : Set V} (hU : IsOpen U)
    {B : V → Connection d} (hB : ContDiffOn ℝ ∞ B U) (w : List (Fin 4)) :
    ContDiffOn ℝ ∞ (parallelCoefficient B w) U := by
  induction w with
  | nil => exact contDiffOn_const
  | cons i w ih =>
    have hd : ContDiffOn ℝ ∞ (deriv i (parallelCoefficient B w)) U :=
      (ih.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const
    exact hd.sub (ih.clm_comp (hB.clm_apply contDiffOn_const))

private theorem parallel_iterate {d : ℕ} {U : Set V} (hU : IsOpen U)
    {B : V → Connection d} (hB : ContDiffOn ℝ ∞ B U)
    {f : V → Color d} (hf : ContDiffOn ℝ ∞ f U)
    (he : ∀ x ∈ U, ∀ v : V, fderiv ℝ f x v = -(B x v (f x)))
    (w : List (Fin 4)) : EqOn (iterate w f) (fun x => parallelCoefficient B w x (f x)) U := by
  induction w with
  | nil =>
    intro x _
    rfl
  | cons i w ih =>
    intro x hx
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
    have hGerm : iterate w f =ᶠ[𝓝 x] (fun y => parallelCoefficient B w y (f y)) :=
      hNear.mono fun _ hy => ih hy
    have hPw : DifferentiableWithinAt ℝ (parallelCoefficient B w) U x :=
      (parallelCoefficient_smooth hU hB w).differentiableOn (by simp) x hx
    have hP : DifferentiableAt ℝ (parallelCoefficient B w) x := hPw.differentiableAt hNear
    have hF : DifferentiableAt ℝ f x :=
      ((hf.differentiableOn (by simp)) x hx).differentiableAt (hU.mem_nhds hx)
    change fderiv ℝ (iterate w f) x (Direction i) =
      (deriv i (parallelCoefficient B w) x -
        (parallelCoefficient B w x).comp (B x (Direction i))) (f x)
    rw [hGerm.fderiv_eq (𝕜 := ℝ),fderiv_clm_apply hP hF]
    simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,_root_.sub_apply,he x hx (Direction i),map_neg,deriv]
    abel

private theorem connection_bound {d : ℕ} {Q : Set V} {B : V → Connection d}
    (hQ : IsCompact Q) (hB : ContinuousOn B Q) : ∃ N : ℝ, ∀ x ∈ Q, ‖B x‖ ≤ N :=
  hQ.exists_bound_of_continuousOn (f := B) hB

private theorem fixed_order_bounds {d : ℕ} {U Q : Set V} (hU : IsOpen U)
    {B : V → Connection d} (hB : ContDiffOn ℝ ∞ B U) (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      ∀ (w : List (Fin 4)) x, x ∈ Q → ‖parallelCoefficient B w x‖ ≤ C w.length := by
  classical
  have hN (k : ℕ) : ∃ M : ℝ, ∀ x ∈ Q,
      ‖∑ a : Fin k → Fin 4, ‖parallelCoefficient B (List.ofFn a) x‖‖ ≤ M := by
    have hc : ContinuousOn (fun x => ∑ a : Fin k → Fin 4, ‖parallelCoefficient B (List.ofFn a) x‖) Q :=
      continuousOn_finsetSum _ fun a _ =>
        ((parallelCoefficient_smooth hU hB (List.ofFn a)).continuousOn.mono hQU).norm
    exact hQ.exists_bound_of_continuousOn hc
  choose M hM using hN
  refine ⟨fun k => max (M k) 0 + 1,fun k => by positivity,?_⟩
  intro w x hx
  have hs : ‖parallelCoefficient B (List.ofFn w.get) x‖ ≤
      ∑ a : Fin w.length → Fin 4, ‖parallelCoefficient B (List.ofFn a) x‖ :=
    Finset.single_le_sum (f := fun a : Fin w.length → Fin 4 =>
      ‖parallelCoefficient B (List.ofFn a) x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ w.get)
  rw [List.ofFn_get] at hs
  exact hs.trans ((le_abs_self _).trans ((hM w.length x hx).trans
    ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))))

run_cmd recordBoundary "EVERY_ORDERED_DERIVATIVE_HAS_ITS_FIXED_PARALLEL_COEFFICIENT_BOUND"

set_option linter.unusedVariables false in
theorem the_same_bounded_parallel_cover_field_extends_smoothly_across_the_original_axis :
∀ (ν d : ℕ),
  let V := Model 4;
  let A := EuclideanSpace ℝ (Fin d);
  let AX : Set V := {z | ASDGeometry.normalProjection z = 0};
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (i : Fin 4) (f : V → A) (x : V) => fderiv ℝ f x (dir i);
  let iter := fun (word : List (Fin 4)) (f : V → A) => word.foldr δ f;
  ∀ (U : Set V) (x₀ : V) (R : ℝ),
    IsOpen U → 0 < R → Metric.closedBall x₀ R ⊆ U →
    let ball := Metric.ball x₀ R;
    let off := ball \ AX;
    ∀ (B : V → V →L[ℝ] A →L[ℝ] A), ContDiffOn ℝ ∞ B U →
    ∀ M : ℝ, 0 ≤ M →
      ∃ (L : NNReal) (C : ℕ → ℝ), (∀ k, 0 < C k) ∧
      ∀ f : V → A,
        ContDiffOn ℝ ∞ f off → (∀ x ∈ off, ‖f x‖ ≤ M) →
        (∀ x ∈ off, ∀ v : V, fderiv ℝ f x v = -(B x v (f x))) →
        ∃ ext : V → A,
          LipschitzWith L ext ∧ ContDiffOn ℝ ∞ ext ball ∧ Set.EqOn ext f off ∧
          (∀ x ∈ ball, ‖ext x‖ ≤ M) ∧
          (∀ x ∈ ball, ∀ v : V, fderiv ℝ ext x v = -(B x v (ext x))) ∧
          (∀ ext' : V → A, ContinuousOn ext' ball → Set.EqOn ext' f off → Set.EqOn ext' ext ball) ∧
          (∀ (j : ℤ) (J : A ≃ₗᵢ[ℝ] A),
            MapsTo (ASDAdjoint.deckCoordinates ν j) ball ball →
            MapsTo (ASDAdjoint.deckCoordinates ν j) off off →
            Set.EqOn (f ∘ ASDAdjoint.deckCoordinates ν j) (J ∘ f) off →
            Set.EqOn (ext ∘ ASDAdjoint.deckCoordinates ν j) (J ∘ ext) ball) ∧
          ∀ word : List (Fin 4), ∀ x ∈ Metric.closedBall x₀ (R / 2),
            ‖iter word ext x‖ ≤ C word.length * M
:= by
  intro ν d V₀ A AX dir δ iter U x₀ R hU hR hClosed ball off B hB M hM
  have hBall : IsOpen ball := Metric.isOpen_ball
  have hOff : IsOpen off := hBall.sdiff axis_closed
  have hBallU : ball ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  have hHalf : Metric.closedBall x₀ (R / 2) ⊆ ball :=
    Metric.closedBall_subset_ball (half_lt_self hR)
  obtain ⟨C,hC,hCoeff⟩ := fixed_order_bounds hU hB
    (isCompact_closedBall x₀ (R / 2)) (hHalf.trans hBallU)
  have hBComp : ContinuousOn B (Metric.closedBall x₀ R) := (hB.mono hClosed).continuousOn
  obtain ⟨N,hN⟩ := connection_bound (d := d) (B := B) (isCompact_closedBall x₀ R) hBComp
  have hN₀ : 0 ≤ N := (B x₀).opNorm_nonneg.trans (hN x₀ (Metric.mem_closedBall_self hR.le))
  let K : NNReal := ⟨N * M,mul_nonneg hN₀ hM⟩
  let L : NNReal := lipschitzExtensionConstant (Color d) * K
  refine ⟨L,C,hC,?_⟩
  intro f hf hNorm hEq
  have hDiff (x : V₀) (hx : x ∈ off) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (hOff.mem_nhds hx)).differentiableAt (by simp)
  have hDer (x : V₀) (hx : x ∈ off) : HasFDerivAt f (parallelDerivative (B x) (f x)) x := by
    have he : fderiv ℝ f x = parallelDerivative (B x) (f x) :=
      ContinuousLinearMap.ext (fun v => hEq x hx v)
    rw [← he]
    exact (hDiff x hx).hasFDerivAt
  have hDb (x : V₀) (hx : x ∈ off) : ‖parallelDerivative (B x) (f x)‖ ≤ N * M :=
    (parallelDerivative_bound (B x) (f x)).trans
      (mul_le_mul (hN x (Metric.ball_subset_closedBall hx.1)) (hNorm x hx)
        (norm_nonneg _) hN₀)
  have hLip : LipschitzOnWith K f off := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    exact norm_sub_le_across_axis hBall (convex_ball x₀ R) hDer hDb
      hy.1 hx.1 (hDiff y hy).continuousAt.continuousWithinAt
      (hDiff x hx).continuousAt.continuousWithinAt
  obtain ⟨ext,he,hExt⟩ := hLip.extend_finite_dimension
  have hRead : EqOn ext f off := hExt.symm
  obtain ⟨hSmooth,hFullEq⟩ := extended_parallel_criterion hBall B
    (hB.mono hBallU) f ext he.continuous.continuousOn hRead hDer
  have hFullNorm (x : V₀) (hx : x ∈ ball) : ‖ext x‖ ≤ M := by
    have hMap : MapsTo (fun y => ‖ext y‖) off (Iic M) := by
      intro y hy
      change ‖ext y‖ ≤ M
      rw [hRead hy]
      exact hNorm y hy
    have hc : ContinuousWithinAt (fun y => ‖ext y‖) off x :=
      he.continuous.norm.continuousWithinAt
    have ht := hc.mem_closure (dense_off_axis hBall hx) hMap
    simpa only [isClosed_Iic.closure_eq,Set.mem_Iic] using ht
  refine ⟨ext,he,hSmooth,hRead,hFullNorm,hFullEq,?_,?_,?_⟩
  · intro ext' hExt' hEq'
    exact same_from_off_axis hBall hExt' he.continuous.continuousOn (hEq'.trans hRead.symm)
  · intro j J hMaps hMapsOff hDeck
    have hc₁ : ContinuousOn (ext ∘ ASDAdjoint.deckCoordinates ν j) ball :=
      he.continuous.continuousOn.comp (deck_continuous ν j).continuousOn hMaps
    have hc₂ : ContinuousOn (J ∘ ext) ball := J.continuous.comp_continuousOn he.continuous.continuousOn
    apply same_from_off_axis hBall hc₁ hc₂
    intro x hx
    exact (hRead (hMapsOff hx)).trans ((hDeck hx).trans (congrArg J (hRead hx).symm))
  · intro w x hx
    have hxB := hHalf hx
    have hRepr := parallel_iterate hBall (hB.mono hBallU) hSmooth hFullEq w
    change ‖iterate w ext x‖ ≤ C w.length * M
    rw [hRepr hxB]
    exact ((parallelCoefficient B w x).le_opNorm (ext x)).trans
      (mul_le_mul (hCoeff w x hx) (hFullNorm x hxB) (norm_nonneg (ext x)) (hC _).le)

run_cmd recordBoundary "ACTUAL_BOUNDED_PARALLEL_FIELD_AND_EVERY_ORDERED_DERIVATIVE"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDBoundedParallelCartanReadsExtendAcrossTheSameAxis
