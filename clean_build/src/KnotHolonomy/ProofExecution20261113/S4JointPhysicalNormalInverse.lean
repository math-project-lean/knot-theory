import KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
import KnotHolonomy.ProofExecution20261113.S4NativeNormalToProjectedDiracPhase
import KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

open Set Filter KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
open scoped Topology ContDiff InnerProductSpace Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4JointPhysicalNormalInverse

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B652:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4b7f96455692_B652_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B652" then
    IO.FS.withFile "B652_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev NormalAt (p : S4) := (ℝ ∙ (p : E5))ᗮ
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

private def physicalChart (c : Bool) (q : S4) : E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH q else RoundS4CyclicGeometry.chartZeroOPH q

private theorem physicalChart_left (c : Bool) : Function.LeftInverse (physicalChart c) (sphereMap c) := by
  have hCharts := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · rw [← hCharts.1]
    exact RoundS4CyclicGeometry.chartZero_inverse
  · rw [← hCharts.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_inverse

run_cmd recordBoundary "ACTUAL_STEREOGRAPHIC_NORMAL_ISOMETRY_AND_CHART"

private theorem slice_injective_and_derivative (c : Bool) (ρ : ℝ)
    (hρ : 0 < ρ) (hHalf : ρ < Real.pi / 2) (y : E4) (f : E4 → E4)
    (hValue : ∀ x ∈ Metric.ball (0 : E4) ρ,
      (sphereMap c (f x) : E5) =
        Real.cos ‖x‖ • (sphereMap c y : E5) +
          Real.sinc ‖x‖ • ((conformalFactor y)⁻¹ • ambientDerivative c y x)) :
    InjOn f (Metric.ball (0 : E4) ρ) ∧
      ∀ x ∈ Metric.ball (0 : E4) ρ, Function.Injective (fderiv ℝ f x) := by
  let p := sphereMap c y
  let B := Metric.ball (0 : E4) ρ
  let C : Set S4 := {q | InnerProductGeometry.angle (p : E5) (q : E5) < ρ}
  have hρπ : ρ < Real.pi := hHalf.trans (by linarith [Real.pi_pos])
  obtain ⟨hDim, expP, logP, hExp, _, hLog, hExpLog, _⟩ :=
    S4NativeNormalExponentialAndRadialJacobian.round_sphere_normal_exponential_has_exact_radial_metric_and_jacobian p
  let e : E4 ≃ₗᵢ[ℝ] NormalAt p := normalFrame c y hDim
  have he (x : E4) : ((e x : NormalAt p) : E5) =
      (conformalFactor y)⁻¹ • ambientDerivative c y x := normalFrame_value c y hDim x
  have hNorm (x : E4) (hx : x ∈ B) : ‖e x‖ < Real.pi := by
    rw [e.norm_map]
    exact (dist_zero_right x ▸ (Metric.mem_ball.mp hx)).trans hρπ
  have hfExp (x : E4) (hx : x ∈ B) : sphereMap c (f x) = expP (e x) := by
    apply Subtype.ext
    rw [hValue x hx, hExp, e.norm_map, he]
  have hInj : InjOn f B := by
    intro x hx x' hx' heq
    have hSame : expP (e x) = expP (e x') := by
      rw [← hfExp x hx, ← hfExp x' hx', heq]
    apply e.injective
    simpa only [(hExpLog (e x) (hNorm x hx)).2,
      (hExpLog (e x') (hNorm x' hx')).2] using congrArg logP hSame
  have hCover : C ⊆ range (sphereMap c) := by
    intro q hq
    have hqρ : InnerProductGeometry.angle (p : E5) (q : E5) < ρ := hq
    obtain ⟨_, hLen, hRight⟩ := hLog q (hqρ.trans hρπ)
    let x := e.symm (logP q)
    have hx : x ∈ B := by
      change dist x 0 < ρ
      rw [dist_zero_right, show ‖x‖ = ‖logP q‖ from e.symm.norm_map _, hLen]
      exact hqρ
    refine ⟨f x, ?_⟩
    rw [hfExp x hx, show e x = logP q from e.apply_symm_apply _, hRight]
  obtain ⟨N, hFormula, _, _, _, _, hBranch⟩ :=
    S4NativeNormalToProjectedDiracPhase.actual_round_normal_phase_transfers_to_the_physical_stereographic_symbol
      p e ρ hρ hHalf
  obtain ⟨_, _, _, _, L, _, _, _, hInverse, _⟩ := hBranch c hCover
  let g := fun x : E4 => physicalChart c (N x)
  have hSame (x : E4) (hx : x ∈ B) : f x = g x := by
    have hSphere : sphereMap c (f x) = N x := by
      apply Subtype.ext
      rw [hValue x hx, hFormula, he]
    change f x = physicalChart c (N x)
    rw [← hSphere, physicalChart_left]
  refine ⟨hInj, ?_⟩
  intro x hx
  have hGerm : f =ᶠ[𝓝 x] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with v hv
    exact hSame v hv
  rw [hGerm.fderiv_eq]
  intro a b hab
  have hInv : (fderiv ℝ L (g x)).comp (fderiv ℝ g x) = ContinuousLinearMap.id ℝ E4 :=
    hInverse x hx
  have hApply (v : E4) : fderiv ℝ L (g x) (fderiv ℝ g x v) = v :=
    congrArg (fun D : E4 →L[ℝ] E4 => D v) hInv
  exact (hApply a).symm.trans ((congrArg (fderiv ℝ L (g x)) hab).trans (hApply b))

run_cmd recordBoundary "SAME_FIXED_CENTRE_LOG_AND_B643_DERIVATIVE_INVERSE"

private theorem joint_derivative_equiv (F : Joint → E4) (z : Joint)
    (hF : DifferentiableAt ℝ F z)
    (hSlice : Function.Injective (fderiv ℝ (fun x : E4 => F (x, z.2)) z.1)) :
    ∃ A : Joint ≃L[ℝ] Joint,
      HasFDerivAt (fun w : Joint => (F w, w.2)) (A : Joint →L[ℝ] Joint) z := by
  let C := fderiv ℝ F z
  let D := C.prod (ContinuousLinearMap.snd ℝ E4 E4)
  have hDF : HasFDerivAt (fun w : Joint => (F w, w.2)) D z :=
    hF.hasFDerivAt.prodMk hasFDerivAt_snd
  have hFirst (u : E4) :
      fderiv ℝ (fun x : E4 => F (x, z.2)) z.1 u = C (u, 0) := by
    have hComp := hF.hasFDerivAt.comp z.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
    exact congrArg (fun D' : E4 →L[ℝ] E4 => D' u) hComp.fderiv
  have hD : Function.Injective D := by
    intro u v huv
    have hSecond : u.2 = v.2 := by
      change (D u).2 = (D v).2
      exact congrArg Prod.snd huv
    have hEq : u - v = (u.1 - v.1, 0) := Prod.ext rfl (sub_eq_zero.mpr hSecond)
    have hZero : D (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hCZero : C (u.1 - v.1, 0) = 0 := by
      rw [hEq] at hZero
      change (D (u.1 - v.1, 0)).1 = (0 : Joint).1
      exact congrArg Prod.fst hZero
    have hSub : u.1 - v.1 = 0 := hSlice ((hFirst (u.1 - v.1)).trans (hCZero.trans (map_zero _).symm))
    exact Prod.ext (sub_eq_zero.mp hSub) hSecond
  let A := (LinearEquiv.ofInjectiveEndo D.toLinearMap hD).toContinuousLinearEquiv
  exact ⟨A, hDF⟩

run_cmd recordBoundary "ACTUAL_INVERTIBLE_TRIANGULAR_PRODUCT_DERIVATIVE"

private theorem smooth_joint_inverse {Ω : Set Joint} {S : Joint → Joint}
    (hΩ : IsOpen Ω) (hSmooth : ContDiffOn ℝ ∞ S Ω) (hInj : InjOn S Ω)
    (hA : ∀ z ∈ Ω, ∃ A : Joint ≃L[ℝ] Joint, HasFDerivAt S (A : Joint →L[ℝ] Joint) z) :
    let O := S '' Ω
    IsOpen O ∧ ∃ L : Joint → Joint,
      ContDiffOn ℝ ∞ L O ∧ LeftInvOn L S Ω ∧ MapsTo L O Ω ∧ RightInvOn L S O ∧
      ∀ z ∈ Ω,
        (fderiv ℝ L (S z)).comp (fderiv ℝ S z) = ContinuousLinearMap.id ℝ Joint ∧
        (fderiv ℝ S z).comp (fderiv ℝ L (S z)) = ContinuousLinearMap.id ℝ Joint := by
  intro O
  let L := Function.invFunOn S Ω
  have hLeft : LeftInvOn L S Ω := hInj.leftInvOn_invFunOn
  have hSurj : SurjOn S Ω O := fun _ hw => hw
  have hMaps : MapsTo L O Ω := hSurj.mapsTo_invFunOn
  have hRight : RightInvOn L S O := hSurj.rightInvOn_invFunOn
  have hLeftGerm (z : Joint) (hz : z ∈ Ω) : L ∘ S =ᶠ[𝓝 z] id := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact hLeft hw
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by norm_num
  have hNeighborhood (z : Joint) (hz : z ∈ Ω) :
      O ∈ 𝓝 (S z) ∧ ContDiffAt ℝ ∞ L (S z) := by
    obtain ⟨A, hD⟩ := hA z hz
    have hAt := hSmooth.contDiffAt (hΩ.mem_nhds hz)
    have hStrict := hAt.hasStrictFDerivAt' hD hn
    have hOpenHere : O ∈ 𝓝 (S z) := by
      rw [← hStrict.map_nhds_eq_of_equiv]
      change S ⁻¹' O ∈ 𝓝 z
      exact mem_of_superset (hΩ.mem_nhds hz) (fun w hw => mem_image_of_mem S hw)
    have hGerm := hStrict.localInverse_unique (hLeftGerm z hz)
    exact ⟨hOpenHere, (hAt.to_localInverse hD hn).congr_of_eventuallyEq hGerm⟩
  have hO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact (hNeighborhood z hz).1
  have hL : ContDiffOn ℝ ∞ L O := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hNeighborhood z hz).2.contDiffWithinAt
  refine ⟨hO, L, hL, hLeft, hMaps, hRight, ?_⟩
  intro z hz
  have hzO : S z ∈ O := mem_image_of_mem S hz
  have hSz := ((hSmooth.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hLz := (((hNeighborhood z hz).2).differentiableAt (by norm_num)).hasFDerivAt
  have hLMap : L (S z) ∈ Ω := hMaps hzO
  have hSL := ((hSmooth.contDiffAt (hΩ.mem_nhds hLMap)).differentiableAt (by norm_num)).hasFDerivAt
  have hRightGerm : S ∘ L =ᶠ[𝓝 (S z)] id := by
    filter_upwards [hO.mem_nhds hzO] with w hw
    exact hRight hw
  constructor
  · exact (hLz.comp z hSz).fderiv.symm.trans
      ((hLeftGerm z hz).fderiv_eq.trans (fderiv_id (𝕜 := ℝ) (x := z)))
  · have hD := (hSL.comp (S z) hLz).fderiv.symm.trans
        (hRightGerm.fderiv_eq.trans (fderiv_id (𝕜 := ℝ) (x := S z)))
    simpa only [hLeft hz] using hD

run_cmd recordBoundary "OPEN_JOINT_IMAGE_AND_SMOOTH_PATCHED_INVERSE"

private theorem second_parameter_derivative
    (L : Joint → Joint) {O : Set Joint} (hO : IsOpen O) (hL : ContDiffOn ℝ ∞ L O)
    (hSecond : ∀ w ∈ O, (L w).2 = w.2) (w : Joint) (hw : w ∈ O) (v : E4) :
    fderiv ℝ L w (v, 0) = ((fderiv ℝ L w (v, 0)).1, (0 : E4)) := by
  have hGerm : (fun z : Joint => (L z).2) =ᶠ[𝓝 w] Prod.snd := by
    filter_upwards [hO.mem_nhds hw] with z hz
    exact hSecond z hz
  have hAt := ((hL.contDiffAt (hO.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
  have hCLM : (ContinuousLinearMap.snd ℝ E4 E4).comp (fderiv ℝ L w) =
      ContinuousLinearMap.snd ℝ E4 E4 :=
    hAt.snd.fderiv.symm.trans (hGerm.fderiv_eq.trans hasFDerivAt_snd.fderiv)
  exact Prod.ext rfl (congrArg (fun D : Joint →L[ℝ] E4 => D (v, 0)) hCLM)

theorem actual_joint_normal_to_stereographic_map_has_smooth_inverse :
  let Z := E4 × E4
  ∀ (c : Bool) (ρ : ℝ), 0 < ρ → ρ < Real.pi / 2 →
  ∀ (Y : Set E4), IsOpen Y →
  let B := Metric.ball (0 : E4) ρ
  let Ω := B ×ˢ Y
  let unitRead := fun (y v : E4) => (conformalFactor y)⁻¹ • ambientDerivative c y v
  let normalValue := fun (z : Z) =>
    Real.cos ‖z.1‖ • ((sphereMap c z.2 : S4) : E5) +
      Real.sinc ‖z.1‖ • unitRead z.2 z.1
  ∀ (F : Z → E4), ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ Ω, ((sphereMap c (F z) : S4) : E5) = normalValue z) →
    let S := fun z : Z => (F z, z.2)
    let O := S '' Ω
    IsOpen O ∧ ContDiffOn ℝ ∞ S Ω ∧
    ∃ L : Z → Z, ContDiffOn ℝ ∞ L O ∧
      (∀ z ∈ Ω, L (S z) = z) ∧
      (∀ w ∈ O, L w ∈ Ω ∧ S (L w) = w ∧ (L w).2 = w.2) ∧
      (∀ y ∈ Y, S (0, y) = (y, y) ∧ L (y, y) = (0, y)) ∧
      (∀ z ∈ Ω,
        (fderiv ℝ L (S z)).comp (fderiv ℝ S z) = ContinuousLinearMap.id ℝ Z ∧
        (fderiv ℝ S z).comp (fderiv ℝ L (S z)) = ContinuousLinearMap.id ℝ Z) ∧
      ∀ z ∈ Ω, ∀ v : E4,
        fderiv ℝ L (S z) (v, 0) =
          ((fderiv ℝ L (S z) (v, 0)).1, (0 : E4)) := by
  intro Z c ρ hρ hHalf Y hY B Ω unitRead normalValue F hF hValue S O
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  have hSmooth : ContDiffOn ℝ ∞ S Ω := hF.prodMk contDiff_snd.contDiffOn
  have hSlice (y : E4) (hy : y ∈ Y) :
      InjOn (fun x : E4 => F (x,y)) B ∧
        ∀ x ∈ B, Function.Injective (fderiv ℝ (fun t : E4 => F (t,y)) x) :=
    slice_injective_and_derivative c ρ hρ hHalf y (fun x => F (x,y))
      (fun x hx => hValue (x,y) ⟨hx, hy⟩)
  have hInj : InjOn S Ω := by
    rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' hEq
    have hy : y = y' := congrArg Prod.snd hEq
    subst y'
    exact Prod.ext ((hSlice y hxy.2).1 hxy.1 hxy'.1 (congrArg Prod.fst hEq)) rfl
  have hAt (z : Z) (hz : z ∈ Ω) : ∃ A : Z ≃L[ℝ] Z, HasFDerivAt S (A : Z →L[ℝ] Z) z :=
    joint_derivative_equiv F z ((hF.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num))
      ((hSlice z.2 hz.2).2 z.1 hz.1)
  obtain ⟨hO, L, hL, hLeft, hMaps, hRight, hDerivs⟩ := smooth_joint_inverse hΩ hSmooth hInj hAt
  have hSecond (w : Z) (hw : w ∈ O) : (L w).2 = w.2 := by
    change (S (L w)).2 = w.2
    exact congrArg Prod.snd (hRight hw)
  refine ⟨hO, hSmooth, L, hL, fun z hz => hLeft hz,
    fun w hw => ⟨hMaps hw, hRight hw, hSecond w hw⟩, ?_, hDerivs, ?_⟩
  · intro y hy
    have hZero : (0, y) ∈ Ω := ⟨Metric.mem_ball_self hρ, hy⟩
    have hF0 : F (0,y) = y := by
      apply (physicalChart_left c).injective
      apply Subtype.ext
      simpa [normalValue, unitRead] using hValue (0,y) hZero
    have hS0 : S (0,y) = (y,y) := Prod.ext hF0 rfl
    exact ⟨hS0, hS0 ▸ hLeft hZero⟩
  · intro z hz v
    exact second_parameter_derivative L hO hL hSecond (S z) (mem_image_of_mem S hz) v

run_cmd recordBoundary "EXACT_JOINT_INVERSE_AND_PARAMETER_DERIVATIVES_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4JointPhysicalNormalInverse
