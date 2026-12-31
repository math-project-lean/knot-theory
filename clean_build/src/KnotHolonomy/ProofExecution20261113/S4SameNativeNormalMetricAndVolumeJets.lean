import KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
import KnotHolonomy.ProofExecution20261113.S4NativeRadialGaussianEikonal

noncomputable section
open Set Filter Function Manifold Module _root_.Topology KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology BigOperators Pointwise Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeNormalMetricAndVolumeJets

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B691:{stage}:NOT_PASS {stamp}"
  IO.eprintln message
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4bebbecd29a7_B691_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B691" then
    IO.FS.withFile "B691_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private def sincCoeff (n : ℕ) : ℝ := (-1 : ℝ) ^ n / ↑((2 * n + 1).factorial)

private def sincEven : ℝ → ℝ :=
  FormalMultilinearSeries.ofScalarsSum (E := ℝ) sincCoeff

private theorem sincEven_radius :
    (FormalMultilinearSeries.ofScalars ℝ sincCoeff).radius = ⊤ := by
  let P := FormalMultilinearSeries.ofScalars ℝ sincCoeff
  apply P.radius_eq_top_of_summable_norm
  intro r
  refine ((NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable).of_nonneg_of_le ?_ ?_
  · exact fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)
  · intro n
    rw [show ‖P n‖ = ‖sincCoeff n‖ from FormalMultilinearSeries.ofScalars_norm _ _ _]
    have hfac : (↑(n.factorial) : ℝ) ≤ ↑((2 * n + 1).factorial) := by
      exact_mod_cast Nat.factorial_le (show n ≤ 2 * n + 1 by omega)
    have hn : (0 : ℝ) < ↑(n.factorial) := by exact_mod_cast Nat.factorial_pos n
    rw [sincCoeff, norm_div, norm_pow, norm_neg, norm_one, one_pow]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_left (pow_nonneg r.coe_nonneg _) hn hfac

private theorem sincEven_smooth : ContDiff ℝ ∞ sincEven := by
  have h := (FormalMultilinearSeries.ofScalars ℝ sincCoeff).analyticOnNhd
  rw [sincEven_radius, Metric.eball_top] at h
  exact h.contDiff

private theorem sincEven_zero : sincEven 0 = 1 := by
  simp [sincEven, sincCoeff]

private theorem sincEven_derivative : HasDerivAt sincEven (-(1 / 6 : ℝ)) 0 := by
  let P := FormalMultilinearSeries.ofScalars ℝ sincCoeff
  have hr : 0 < P.radius := by
    change 0 < (FormalMultilinearSeries.ofScalars ℝ sincCoeff).radius
    rw [sincEven_radius]
    exact ENNReal.zero_lt_top
  have h := (P.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt.hasDerivAt
  have hc : (P 1 fun _ => 1) = -(1 / 6 : ℝ) := by
    simp only [P, FormalMultilinearSeries.ofScalars_apply_eq]
    norm_num [sincCoeff, Nat.factorial]
  rw [hc] at h
  exact h

private theorem sincEven_squared (r : ℝ) : sincEven (r ^ 2) = Real.sinc r := by
  by_cases hr : r = 0
  · subst r
    simp [sincEven_zero]
  · apply mul_right_cancel₀ hr
    have hs : Real.sinc r * r = Real.sin r := by
      rw [Real.sinc_of_ne_zero hr, div_mul_cancel₀ _ hr]
    rw [hs, Real.sin_eq_tsum, sincEven, FormalMultilinearSeries.ofScalars_sum_eq, ← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [sincCoeff, ← pow_mul, smul_eq_mul, pow_succ]
    ring

private theorem normSquared_jets {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → ℝ) (c : ℝ) (O : Set ℝ) (hO : IsOpen O) (h0 : (0 : ℝ) ∈ O)
    (hf : ContDiffOn ℝ ∞ f O) (hc : HasDerivAt f c 0) :
    fderiv ℝ (fun x : E => f (‖x‖ ^ 2)) 0 = 0 ∧
    HasFDerivAt (fderiv ℝ (fun x : E => f (‖x‖ ^ 2)))
      ((2 * c) • innerSL ℝ (E := E)) 0 := by
  let s : E → ℝ := fun x => ‖x‖ ^ 2
  let S : E →L[ℝ] E →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ
  have hs0 : s 0 = 0 := by simp [s]
  have hs (x : E) : HasFDerivAt s (S x) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
    ext v
    simp [S, two_smul]
    rfl
  have hsO : ∀ᶠ x in 𝓝 (0 : E), s x ∈ O := by
    have hCont : Continuous s := continuous_norm.pow 2
    have hS : Tendsto s (𝓝 (0 : E)) (𝓝 (0 : ℝ)) := hs0 ▸ hCont.tendsto 0
    exact hS.eventually (hO.mem_nhds h0)
  have hF0 : fderiv ℝ (fun x : E => f (s x)) 0 = 0 := by
    have hOuter : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ c) (s (0 : E)) := by
      rw [hs0]
      exact hc.hasFDerivAt
    have h := hOuter.comp (0 : E) (hs 0)
    rw [show (fun x : E => f (s x)) = f ∘ s from rfl, h.fderiv, map_zero,
      ContinuousLinearMap.comp_zero]
  have hDeriv : DifferentiableAt ℝ (deriv f) (s (0 : E)) := by
    have hsMem : s (0 : E) ∈ O := by rwa [hs0]
    have hDerivOn : ContDiffOn ℝ ∞ (deriv f) O := by
      change ContDiffOn ℝ ∞ (fun x => (fderiv ℝ f x) (1 : ℝ)) O
      exact (hf.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
    exact (hDerivOn.contDiffAt (hO.mem_nhds hsMem)).differentiableAt (by simp)
  have hComp : DifferentiableAt ℝ (fun x : E => deriv f (s x)) (0 : E) :=
    hDeriv.comp (0 : E) (hs 0).differentiableAt
  have hProd : HasFDerivAt (fun x : E => deriv f (s x) • S x) ((2 * c) • innerSL ℝ) 0 := by
    convert hComp.hasFDerivAt.smul S.hasFDerivAt using 1
    simp [hs0, hc.deriv, S, smul_smul, mul_comm]
  have hGerm : fderiv ℝ (fun x : E => f (s x)) =ᶠ[𝓝 (0 : E)]
      (fun x : E => deriv f (s x) • S x) := by
    filter_upwards [hsO] with x hx
    have hfd := (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp : ∞ ≠ 0)
    have ht := hfd.hasDerivAt.hasFDerivAt.comp x (hs x)
    rw [show (fun y : E => f (s y)) = f ∘ s from rfl, ht.fderiv]
    ext y
    simp [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]
  exact ⟨hF0, hProd.congr_of_eventuallyEq hGerm⟩

private theorem round_volume_jets :
    let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
    let a := fun x : E4 => (Real.sqrt (J x))⁻¹
    fderiv ℝ J 0 = 0 ∧ fderiv ℝ a 0 = 0 ∧
    HasFDerivAt (fderiv ℝ J) (-(innerSL ℝ (E := E4))) 0 ∧
    HasFDerivAt (fderiv ℝ a) ((1 / 2 : ℝ) • innerSL ℝ (E := E4)) 0 := by
  intro J a
  let F := fun t : ℝ => sincEven t ^ 3
  let A := fun t : ℝ => (Real.sqrt (F t))⁻¹
  have hF0 : F 0 = 1 := by simp [F, sincEven_zero]
  have hF : ContDiff ℝ ∞ F := sincEven_smooth.pow 3
  have hF' : HasDerivAt F (-(1 / 2 : ℝ)) 0 := by
    convert sincEven_derivative.pow 3 using 1
    norm_num [sincEven_zero]
  let O := {t : ℝ | 0 < F t}
  have hO : IsOpen O := isOpen_Ioi.preimage hF.continuous
  have h0 : (0 : ℝ) ∈ O := by simp [O, hF0]
  have hA : ContDiffOn ℝ ∞ A O :=
    (hF.contDiffOn.sqrt (fun x hx => (show 0 < F x from hx).ne')).inv
      (fun x hx => (Real.sqrt_pos.mpr (show 0 < F x from hx)).ne')
  have hA' : HasDerivAt A (1 / 4 : ℝ) 0 := by
    have hRoot := hF'.sqrt (by simp [hF0])
    convert hRoot.inv (by simp [hF0]) using 1
    norm_num [hF0]
  obtain ⟨hJ0, hJ2⟩ := normSquared_jets (E := E4) F (-(1 / 2 : ℝ))
    univ isOpen_univ (mem_univ _) hF.contDiffOn hF'
  obtain ⟨hA0, hA2⟩ := normSquared_jets (E := E4) A (1 / 4 : ℝ) O hO h0 hA hA'
  have hJ : (fun x : E4 => F (‖x‖ ^ 2)) = J := by
    funext x
    simp only [F, sincEven_squared, J]
  have hAeq : (fun x : E4 => A (‖x‖ ^ 2)) = a := by
    funext x
    change (Real.sqrt (F (‖x‖ ^ 2)))⁻¹ = (Real.sqrt (J x))⁻¹
    rw [show F (‖x‖ ^ 2) = J x from congrFun hJ x]
  rw [hJ] at hJ0 hJ2
  rw [hAeq] at hA0 hA2
  have hcA : 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
  have hJMap : (2 * -(1 / 2 : ℝ)) • innerSL ℝ (E := E4) = -innerSL ℝ (E := E4) := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change (2 * -(1 / 2 : ℝ)) * inner ℝ v w = -inner ℝ v w
    ring
  exact ⟨hJ0, hA0, hJ2.congr_fderiv hJMap, by simpa only [hcA] using hA2⟩

private theorem ray_jet {f : E4 → ℝ} {B : Set E4} (hB : IsOpen B) (h0 : (0 : E4) ∈ B)
    (hf : ContDiffOn ℝ ∞ f B) (hf0 : fderiv ℝ f 0 = 0) {H : E4 →L[ℝ] E4 →L[ℝ] ℝ}
    (hf2 : HasFDerivAt (fderiv ℝ f) H 0) (v : E4) :
    deriv (fun t : ℝ => f (t • v)) 0 = 0 ∧
    deriv (deriv (fun t : ℝ => f (t • v))) 0 = H v v := by
  let line : ℝ → E4 := fun t => t • v
  have hl (t : ℝ) : HasDerivAt line v t := by
    simpa [line] using (hasDerivAt_id t).smul_const v
  have hl0 : line 0 = 0 := by simp [line]
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ B := by
    have hT := (hl 0).continuousAt.tendsto
    rw [hl0] at hT
    exact hT.eventually (hB.mem_nhds h0)
  have hFormula {t : ℝ} (ht : line t ∈ B) :
      deriv (fun s : ℝ => f (s • v)) t = fderiv ℝ f (line t) v := by
    have h := ((hf.contDiffAt (hB.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    exact (h.comp_hasDerivAt t (hl t)).deriv
  have hFirst : deriv (fun t : ℝ => f (t • v)) 0 = 0 := by
    rw [hFormula (by rwa [hl0]), hl0, hf0, zero_apply]
  let ev : (E4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hSecond : HasFDerivAt (fun x => (fderiv ℝ f x) v) (ev.comp H) (0 : E4) :=
    ev.hasFDerivAt.comp 0 hf2
  have hL : HasDerivAt (fun t : ℝ => fderiv ℝ f (line t) v) (H v v) 0 :=
    hSecond.comp_hasDerivAt_of_eq 0 (hl 0) hl0.symm
  refine ⟨hFirst, (hL.congr_of_eventuallyEq ?_).deriv⟩
  exact hNear.mono fun t ht => hFormula ht

run_cmd recordBoundary "SAME_SINC_VOLUME_AND_AMPLITUDE_HESSIANS"

private theorem determinant_smooth (G : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) :
    ContDiff ℝ ∞ (fun x => (G x).det) := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hG (σ i) i)

private theorem inverse_entry_smooth (G : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j))
    (B : Set E4) (hDet : ∀ x ∈ B, (G x).det ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ i j) B := by
  classical
  have hAdj : ContDiff ℝ ∞ (fun x => (G x).adjugate i j) := by
    simp only [Matrix.adjugate_apply]
    apply determinant_smooth
    intro k l
    by_cases hkj : k = j
    · simp only [Matrix.updateRow_apply, hkj, ite_true]
      exact contDiff_const
    · simp only [Matrix.updateRow_apply, hkj, ite_false]
      exact hG k l
  have hInv : ContDiffOn ℝ ∞ (fun x => ((G x).det)⁻¹) B :=
    (determinant_smooth G hG).contDiffOn.inv hDet
  exact (hInv.mul hAdj.contDiffOn).congr fun x _ => by
    simp [Matrix.inv_def, Ring.inverse_eq_inv, smul_eq_mul]

private theorem even_first_derivative {f : E4 → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hEven : ∀ x, f (-x) = f x) :
    fderiv ℝ f 0 = 0 := by
  have hNeg : HasFDerivAt (fun x : E4 => -x) (-ContinuousLinearMap.id ℝ E4) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : E4)).neg
  have hOuter : HasFDerivAt f (fderiv ℝ f 0) (-(0 : E4)) := by
    rw [neg_zero]
    exact hf.hasFDerivAt
  have h := hOuter.comp (0 : E4) hNeg
  have heq : (f ∘ fun x : E4 => -x) = f := funext hEven
  rw [heq] at h
  ext v
  have hv := DFunLike.congr_fun h.fderiv v
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at hv
  simp only [zero_apply]
  linarith

private theorem first_direction_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E4 → V} {B : Set E4} (hB : IsOpen B) (hf : ContDiffOn ℝ ∞ f B) (b : E4) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x b) B :=
  (hf.fderiv_of_isOpen hB (by simp)).clm_apply contDiffOn_const

private theorem second_at_center {f : E4 → ℝ} {H : E4 →L[ℝ] E4 →L[ℝ] ℝ}
    (hf : HasFDerivAt (fderiv ℝ f) H 0) (v w : E4) :
    fderiv ℝ (fun x => fderiv ℝ f x w) 0 v = H v w := by
  let ev : (E4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  exact DFunLike.congr_fun (ev.hasFDerivAt.comp 0 hf).fderiv v

set_option linter.unusedTactic false in
theorem the_actual_normal_exponential_has_the_round_metric_and_volume_jets_used_by_the_heat_coefficients :
    ∀ (p : S4),
    let V := (ℝ ∙ (p : E5))ᗮ;
    ∀ (e : E4 ≃ₗᵢ[ℝ] V) (N : E4 → S4),
    (∀ x : E4, (N x : E5) =
      Real.cos ‖x‖ • (p : E5) + Real.sinc ‖x‖ • ((e x : V) : E5)) →
    ∀ (r : ℝ), 0 < r → r < Real.pi / 2 →
    let B := Metric.ball (0 : E4) r;
    let b := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let D := fun x : E4 => fderiv ℝ (fun y : E4 => (N y : E5)) x;
    let G : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j => inner ℝ (D x (b i)) (D x (b j));
    let g := fun (i j : Fin 4) (x : E4) => G x i j;
    let gi := fun (i j : Fin 4) (x : E4) => (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G x)) i j;
    let d := fun (i : Fin 4) (f : E4 → ℝ) (x : E4) => fderiv ℝ f x (b i);
    let Γ := fun (k i j : Fin 4) (x : E4) => (1 / 2 : ℝ) * ∑ l : Fin 4,
      gi k l x * (d i (g j l) x + d j (g i l) x - d l (g i j) x);
    let J := fun x : E4 => Real.sinc ‖x‖ ^ 3;
    let a := fun x : E4 => (Real.sqrt (J x))⁻¹;
    let q := fun x : E4 => (a x)⁻¹ * (∑ i : Fin 4, ∑ j : Fin 4,
      gi i j x * (d i (d j a) x - ∑ k : Fin 4, Γ k i j x * d k a x));
    ContDiff ℝ ∞ (fun x : E4 => (N x : E5)) ∧
    (∀ v : E4, D 0 v = ((e v : V) : E5)) ∧
    (∀ i j : Fin 4, ContDiff ℝ ∞ (g i j) ∧ ContDiffOn ℝ ∞ (gi i j) B) ∧
    (∀ x ∈ B, Matrix.det (G x) = J x ^ 2 ∧ 0 < J x ∧ Real.sqrt (Matrix.det (G x)) = J x) ∧
    (∀ i j : Fin 4, g i j 0 = if i = j then 1 else 0) ∧
    (∀ i j : Fin 4, gi i j 0 = if i = j then 1 else 0) ∧
    (∀ i j h : Fin 4, d h (g i j) 0 = 0) ∧
    (∀ k i j : Fin 4, ContDiffOn ℝ ∞ (Γ k i j) B ∧ Γ k i j 0 = 0) ∧
    ContDiff ℝ ∞ J ∧ ContDiffOn ℝ ∞ a B ∧
    J 0 = 1 ∧ a 0 = 1 ∧
    (∀ v : E4, fderiv ℝ J 0 v = 0 ∧ fderiv ℝ a 0 v = 0) ∧
    (∀ v w : E4,
      ((fderiv ℝ (fun x : E4 => fderiv ℝ J x) 0) v) w = -inner ℝ v w ∧
      ((fderiv ℝ (fun x : E4 => fderiv ℝ a x) 0) v) w = (1 / 2 : ℝ) * inner ℝ v w) ∧
    (∀ i : Fin 4, deriv (fun t : ℝ => a (t • b i)) 0 = 0 ∧
      deriv (deriv (fun t : ℝ => a (t • b i))) 0 = (1 / 2 : ℝ)) ∧
    (∑ i : Fin 4, deriv (deriv (fun t : ℝ => a (t • b i))) 0) = 2 ∧
    ContDiffOn ℝ ∞ q B ∧ q 0 = 2 := by
  intro p V e N hN r hr hrπ B b D G g gi d Γ J a q
  have hB : IsOpen B := Metric.isOpen_ball
  have h0 : (0 : E4) ∈ B := Metric.mem_ball_self hr
  let coordBasis : OrthonormalBasis (Fin 4) ℝ E4 := EuclideanSpace.basisFun (Fin 4) ℝ
  have hb (i : Fin 4) : coordBasis i = b i := EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  have hbInner (i j : Fin 4) : inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
    rw [← hb, ← hb]
    exact (orthonormal_iff_ite.mp coordBasis.orthonormal) i j
  obtain ⟨_, expP, _, hExp, _, _, _, hExpSm, _, _, hExp0, _, hExpMetric, hExpDet⟩ :=
    S4NativeNormalExponentialAndRadialJacobian.round_sphere_normal_exponential_has_exact_radial_metric_and_jacobian p
  let eL : E4 →L[ℝ] V := e.toContinuousLinearEquiv.toContinuousLinearMap
  let L := fderiv ℝ (fun z : V => (expP z : E5))
  have hSame : (fun x : E4 => (N x : E5)) = (fun x : E4 => (expP (e x) : E5)) := by
    funext x
    rw [hN x, hExp (e x), e.norm_map]
  have hNSm : ContDiff ℝ ∞ (fun x : E4 => (N x : E5)) := by
    rw [hSame]
    exact hExpSm.comp eL.contDiff
  have hD (x : E4) : D x = (L (e x)).comp eL := by
    change fderiv ℝ (fun z : E4 => (N z : E5)) x = _
    rw [hSame]
    exact ((hExpSm.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
      eL.hasFDerivAt).fderiv
  have hD0 (v : E4) : D 0 v = ((e v : V) : E5) := by
    rw [hD]
    change L (e 0) (e v) = ((e v : V) : E5)
    rw [map_zero]
    exact hExp0 (e v)
  have hGram0 : G 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    change inner ℝ (D 0 (b i)) (D 0 (b j)) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
    rw [hD0, hD0, Matrix.one_apply]
    change inner ℝ (e (b i)) (e (b j)) = _
    rw [e.inner_map_map, hbInner]
  have hg0 (i j : Fin 4) : g i j 0 = if i = j then 1 else 0 := by
    change G 0 i j = _
    rw [hGram0, Matrix.one_apply]
  have hgi0 (i j : Fin 4) : gi i j 0 = if i = j then 1 else 0 := by
    change (G 0)⁻¹ i j = _
    rw [hGram0, inv_one, Matrix.one_apply]
  have hJac (x : E4) (hx : x ∈ B) :
      Matrix.det (G x) = J x ^ 2 ∧ 0 < J x ∧ Real.sqrt (Matrix.det (G x)) = J x := by
    let basis := coordBasis.map e
    have hNorm : ‖x‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
    have hRange : ‖e x‖ < Real.pi := by
      rw [e.norm_map]
      exact hNorm.trans (hrπ.trans (by linarith [Real.pi_pos]))
    have hdet := hExpDet (e x) basis hRange
    have hGram : G x = (fun i j => inner ℝ (L (e x) (basis i)) (L (e x) (basis j))) := by
      ext i j
      change inner ℝ (D x (b i)) (D x (b j)) =
        inner ℝ (L (e x) (e (coordBasis i))) (L (e x) (e (coordBasis j)))
      rw [hD, ← hb, ← hb]
      rfl
    rw [hGram]
    rw [e.norm_map] at hdet
    have hRoot : Real.sqrt (Matrix.det (G x)) = J x := by
      rw [hGram]
      exact hdet.2.2
    refine ⟨?_, hRoot ▸ (by rw [hGram]; exact hdet.2.1), hdet.2.2⟩
    rw [hdet.1]
    change Real.sinc ‖x‖ ^ 6 = (Real.sinc ‖x‖ ^ 3) ^ 2
    ring
  have hgSm (i j : Fin 4) : ContDiff ℝ ∞ (g i j) := by
    have hbSm (i : Fin 4) : ContDiff ℝ ∞ (fun x => D x (b i)) :=
      contDiffOn_univ.mp (first_direction_smooth isOpen_univ hNSm.contDiffOn (b i))
    exact (hbSm i).inner ℝ (hbSm j)
  have hgiSm (i j : Fin 4) : ContDiffOn ℝ ∞ (gi i j) B :=
    inverse_entry_smooth G hgSm B
      (fun x hx => by rw [(hJac x hx).1]; exact pow_ne_zero 2 (hJac x hx).2.1.ne') i j
  have hEven (i j : Fin 4) (x : E4) : g i j (-x) = g i j x := by
    change inner ℝ (D (-x) (b i)) (D (-x) (b j)) =
      inner ℝ (D x (b i)) (D x (b j))
    rw [hD, hD]
    change inner ℝ (L (e (-x)) (e (b i))) (L (e (-x)) (e (b j))) =
      inner ℝ (L (e x) (e (b i))) (L (e x) (e (b j)))
    rw [hExpMetric, hExpMetric]
    simp [map_neg, inner_neg_left, norm_neg, neg_div, neg_smul, smul_neg]
  have hdg0 (i j h : Fin 4) : d h (g i j) 0 = 0 := by
    change fderiv ℝ (g i j) 0 (b h) = _
    rw [even_first_derivative ((hgSm i j).differentiable (by simp)).differentiableAt (hEven i j)]
    rfl
  have hΓ (k i j : Fin 4) : ContDiffOn ℝ ∞ (Γ k i j) B ∧ Γ k i j 0 = 0 := by
    have hs (i j l : Fin 4) : ContDiffOn ℝ ∞ (d i (g j l)) B :=
      first_direction_smooth hB (hgSm j l).contDiffOn (b i)
    refine ⟨contDiffOn_const.mul (ContDiffOn.sum fun l _ =>
      (hgiSm k l).mul (((hs i j l).add (hs j i l)).sub (hs l i j))), ?_⟩
    simp [Γ, hdg0]
  run_tac do liftM (recordBoundary "ACTUAL_NORMAL_GRAM_INVERSE_AND_CHRISTOFFEL_JETS")
  obtain ⟨_, _, _, _, _, _, hJSm, haSm, hAmplitudeAtZero, _⟩ :=
    S4NativeRadialGaussianEikonal.original_radial_gaussian_has_exact_round_eikonal_and_leading_transport p e r hr hrπ
  have ha0 : a 0 = 1 := hAmplitudeAtZero
  have hJets : fderiv ℝ J 0 = 0 ∧ fderiv ℝ a 0 = 0 ∧
      HasFDerivAt (fderiv ℝ J) (-(innerSL ℝ (E := E4))) 0 ∧
      HasFDerivAt (fderiv ℝ a) ((1 / 2 : ℝ) • innerSL ℝ (E := E4)) 0 := round_volume_jets
  obtain ⟨hJd, had, hJdd, hadd⟩ := hJets
  have hJ0 : J 0 = 1 := by simp [J]
  have hvw (v w : E4) :
      ((fderiv ℝ (fun x : E4 => fderiv ℝ J x) 0) v) w = -inner ℝ v w ∧
      ((fderiv ℝ (fun x : E4 => fderiv ℝ a x) 0) v) w = (1 / 2 : ℝ) * inner ℝ v w := by
    change ((fderiv ℝ (fderiv ℝ J) 0) v) w = -inner ℝ v w ∧
      ((fderiv ℝ (fderiv ℝ a) 0) v) w = (1 / 2 : ℝ) * inner ℝ v w
    rw [hJdd.fderiv, hadd.fderiv]
    exact ⟨rfl, rfl⟩
  have hdA0 (i : Fin 4) : d i a 0 = 0 := by
    change fderiv ℝ a 0 (b i) = _
    rw [had]
    rfl
  have hSecond (i j : Fin 4) :
      d i (d j a) 0 = (1 / 2 : ℝ) * inner ℝ (b i) (b j) := by
    exact second_at_center hadd (b i) (b j)
  have hRay (i : Fin 4) : deriv (fun t : ℝ => a (t • b i)) 0 = 0 ∧
      deriv (deriv (fun t : ℝ => a (t • b i))) 0 = (1 / 2 : ℝ) := by
    obtain ⟨hFirst, hSecond⟩ := ray_jet hB h0 haSm had hadd (b i)
    refine ⟨hFirst, hSecond.trans ?_⟩
    change (1 / 2 : ℝ) * inner ℝ (b i) (b i) = 1 / 2
    rw [hbInner]
    simp
  have hTrace : (∑ i : Fin 4, deriv (deriv (fun t : ℝ => a (t • b i))) 0) = 2 := by
    simp only [fun i => (hRay i).2]
    norm_num
  have hASq (i j : Fin 4) : ContDiffOn ℝ ∞ (d i (d j a)) B :=
    first_direction_smooth hB (first_direction_smooth hB haSm (b j)) (b i)
  have hqSm : ContDiffOn ℝ ∞ q B := by
    have haInv : ContDiffOn ℝ ∞ (fun x => (a x)⁻¹) B :=
      haSm.inv (fun x hx => inv_ne_zero (Real.sqrt_pos.mpr (hJac x hx).2.1).ne')
    have hTerm (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x =>
        gi i j x * (d i (d j a) x - ∑ k : Fin 4, Γ k i j x * d k a x)) B := by
      have hSum : ContDiffOn ℝ ∞ (fun x => ∑ k : Fin 4, Γ k i j x * d k a x) B :=
        ContDiffOn.sum fun k _ => (hΓ k i j).1.mul (first_direction_smooth hB haSm (b k))
      exact (hgiSm i j).mul ((hASq i j).sub hSum)
    exact haInv.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => hTerm i j)
  have hq0 : q 0 = 2 := by
    have hEntry (i j : Fin 4) : gi i j 0 *
        (d i (d j a) 0 - ∑ k : Fin 4, Γ k i j 0 * d k a 0) =
        if i = j then (1 / 2 : ℝ) else 0 := by
      simp only [hgi0, hSecond, hbInner, hdA0, mul_zero, Finset.sum_const_zero, sub_zero]
      split_ifs <;> norm_num
    simp only [q, ha0, inv_one, one_mul, hEntry]
    norm_num [Fin.sum_univ_succ]
  run_tac do liftM (recordBoundary "ACTUAL_AMPLITUDE_TRACE_AND_POTENTIAL_CENTER")
  exact ⟨hNSm, hD0, fun i j => ⟨hgSm i j, hgiSm i j⟩, hJac, hg0, hgi0, hdg0, hΓ,
    hJSm, haSm, hJ0, ha0, fun v => by simp only [hJd, had, zero_apply, and_self],
    hvw, hRay, hTrace, hqSm, hq0⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeNormalMetricAndVolumeJets
