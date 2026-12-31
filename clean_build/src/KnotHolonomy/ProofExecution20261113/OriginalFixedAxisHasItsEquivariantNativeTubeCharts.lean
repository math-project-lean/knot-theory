import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisNormalTubeAndGaussianPhase
import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisTubeStereographicJacobian
import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts
import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisTubeHasItsSmoothRetraction

noncomputable section
open Set Function KnotHolonomy.ProofExecution20261113 Filter
open scoped BigOperators Real InnerProductSpace _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasItsEquivariantNativeTubeCharts

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B855:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B727_B728_B837_B850_PARENTS"

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev S4 := S4StereographicMetric.S4
private abbrev Axis := ↥RoundS4CyclicGeometry.axis
private abbrev W := ℝ × ℝ

private def radius (z : W) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
private def normal (z : W) : E5 :=
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) + z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5)
private def read (x : E4) : W := (x 2,x 3)
private def read5 (x : E5) : W := (x 3,x 4)
private def base (x : E4) : E2 := !₂[x 0,x 1]
private def emb (u : E2) : E4 := !₂[u 0,u 1,0,0]
private def scale (t : ℝ) (x : E4) : E4 := !₂[x 0,x 1,t * x 2,t * x 3]
private def pairComplex (z : W) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
private def z4 (x : E4) : ℂ := pairComplex (read x)
private def z5 (x : E5) : ℂ := pairComplex (read5 x)
private def power (n : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ n
private def powerPair (n : ℕ) (z : W) : W := ((power n (pairComplex z)).re,(power n (pairComplex z)).im)
private def Q (n : ℕ) (x : E4) : E4 := !₂[x 0,x 1,(power n (z4 x)).re,(power n (z4 x)).im]

private theorem radius_nonneg (z : W) : 0 ≤ radius z := Real.sqrt_nonneg _
private theorem radius_sq (z : W) : radius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
private theorem radius_continuous : Continuous radius :=
  Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

private theorem read_continuous : Continuous read :=
  (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3)

private theorem read5_continuous : Continuous read5 :=
  (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) 3).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) 4)

private theorem radius_smul (t : ℝ) (ht : 0 ≤ t) (z : W) :
    radius (t • z) = t * radius z := by
  apply (sq_eq_sq₀ (radius_nonneg _) (mul_nonneg ht (radius_nonneg _))).mp
  rw [radius_sq,mul_pow,radius_sq]
  change (t * z.1) ^ 2 + (t * z.2) ^ 2 = _
  ring

private theorem norm_pairComplex (z : W) : ‖pairComplex z‖ = radius z := by
  apply (sq_eq_sq₀ (norm_nonneg _) (radius_nonneg _)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,radius_sq]
  simp [pairComplex]
  ring

private theorem power_norm (n : ℕ) (z : ℂ) : ‖power n z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz,power]
  · rw [power,norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz),one_pow,mul_one]

private theorem power_scale (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    power n ((t : ℂ) * z) = (t : ℂ) * power n z := by
  obtain rfl | hp := ht.eq_or_lt
  · simp [power]
  · have hn : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    rw [power,power,hn,Complex.ofReal_mul,mul_div_mul_left z (‖z‖ : ℂ) ht',mul_assoc]

private theorem powerPair_complex (n : ℕ) (z : W) : pairComplex (powerPair n z) = power n (pairComplex z) :=
  Complex.re_add_im _

private theorem powerPair_radius (n : ℕ) (z : W) : radius (powerPair n z) = radius z := by
  rw [← norm_pairComplex, powerPair_complex, power_norm,norm_pairComplex]

private theorem eq5_of_coordinates {x y : E5} (h0 : x 0 = y 0)
    (h1 : x 1 = y 1) (h2 : x 2 = y 2) (hz : z5 x = z5 y) : x = y := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · simpa [z5,read5,pairComplex] using congrArg Complex.re hz
  · simpa [z5,read5,pairComplex] using congrArg Complex.im hz

private theorem radius_eq_one_of_tangent_zero (p : S4)
    (h0 : (p : E5) 0 = 0) (h1 : (p : E5) 1 = 0) (h2 : (p : E5) 2 = 0) :
    radius (read5 p) = 1 := by
  apply (sq_eq_sq₀ (radius_nonneg _) zero_le_one).mp
  have hp : ‖(p : E5)‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hSq : (1 : ℝ)^2 = (p : E5) 0 ^ 2 + (p : E5) 1 ^ 2 + (p : E5) 2 ^ 2 +
      (p : E5) 3 ^ 2 + (p : E5) 4 ^ 2 := by
    rw [← hp,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,Fin.sum_univ_four]
    simp only [show (0 : Fin 4).succ = (1 : Fin 5) from rfl,
      show (1 : Fin 4).succ = (2 : Fin 5) from rfl,
      show (2 : Fin 4).succ = (3 : Fin 5) from rfl,
      show (3 : Fin 4).succ = (4 : Fin 5) from rfl]
    ring
  rw [h0,h1,h2] at hSq
  rw [radius_sq]
  change (p : E5) 3 ^ 2 + (p : E5) 4 ^ 2 = 1 ^ 2
  linarith

private theorem sinc_positive {r : ℝ} (hr : 0 ≤ r) (hπ : r < Real.pi / 2) : 0 < Real.sinc r := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · rw [Real.sinc_of_ne_zero hr0]
    have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])) hp

private def flipL : E5 →L[ℝ] E5 :=
  ContinuousLinearMap.id ℝ E5 - (2 : ℝ) •
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
     (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).smulRight (EuclideanSpace.single 1 (1 : ℝ)))

private theorem flipL_vector (x : E5) :
    flipL x = !₂[-x 0,-x 1,x 2,x 3,x 4] := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;>
    norm_num [flipL,ContinuousLinearMap.smulRight_apply,PiLp.proj_apply,
      PiLp.single_apply,PiLp.smul_apply,smul_eq_mul] <;> ring

private theorem flipL_norm (x : E5) : ‖flipL x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,flipL_vector]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Matrix.cons_val_zero,Matrix.cons_val_succ]

private theorem flipL_involutive (x : E5) : flipL (flipL x) = x := by
  rw [flipL_vector,flipL_vector]
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp

private theorem flip_mem (p : S4) : flipL (p : E5) ∈ S4 := by
  rw [mem_sphere_zero_iff_norm,flipL_norm]
  exact mem_sphere_zero_iff_norm.mp p.property

private def flipSphere (p : S4) : S4 := ⟨flipL (p : E5),flip_mem p⟩

private theorem flipSphere_involutive (p : S4) : flipSphere (flipSphere p) = p :=
  Subtype.ext (flipL_involutive (p : E5))

private def flipHomeo : S4 ≃ₜ S4 where
  toFun := flipSphere
  invFun := flipSphere
  left_inv := flipSphere_involutive
  right_inv := flipSphere_involutive
  continuous_toFun := (flipL.continuous.comp continuous_subtype_val).subtype_mk flip_mem
  continuous_invFun := (flipL.continuous.comp continuous_subtype_val).subtype_mk flip_mem

private theorem flipSphere_smooth : ContMDiff (𝓡 4) (𝓡 4) ∞ flipSphere :=
  ContMDiff.codRestrict_sphere (n := 4) (flipL.contDiff.contMDiff.comp contMDiff_coe_sphere) flip_mem

private theorem flip_read (p : S4) : read5 (flipSphere p : E5) = read5 p := by
  change read5 (flipL (p : E5)) = read5 p
  rw [flipL_vector]
  rfl

private def flipAxis (p : Axis) : Axis :=
  ⟨flipSphere p, by
    have h : read5 (flipSphere p : E5) = read5 ((p : S4) : E5) := flip_read p
    exact ⟨(congrArg Prod.fst h).trans p.property.1,(congrArg Prod.snd h).trans p.property.2⟩⟩

private theorem flipL_normal (z : W) : flipL (normal z) = normal z := by
  rw [flipL_vector]
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> norm_num [normal,PiLp.single_apply,PiLp.smul_apply,smul_eq_mul]

private theorem flip_stereo_embedding (u : E2) :
    flipSphere (S4StereographicMetric.sphereMap false (emb u)) =
      S4StereographicMetric.sphereMap true (emb u) := by
  apply Subtype.ext
  change flipL (S4StereographicMetric.sigmaZero (emb u)) = S4StereographicMetric.sigmaInfinity (emb u)
  rw [flipL_vector]
  apply WithLp.ofLp_injective 2
  funext i
  let x := emb u
  let d := S4StereographicMetric.denominator x
  fin_cases i
  · change -((1 - ‖x‖ ^ 2) / d) = (‖x‖ ^ 2 - 1) / d
    ring
  · change -(2 * x 0 / d) = 2 * (-x 0) / d
    ring
  · rfl
  · rfl
  · rfl

private theorem flip_tube (F : Axis × W → S4)
    (hF : ∀ (y : Axis) (z : W), (F (y,z) : E5) =
      Real.cos (radius z) • ((y : S4) : E5) + Real.sinc (radius z) • normal z)
    (y : Axis) (z : W) : flipSphere (F (y,z)) = F (flipAxis y,z) := by
  apply Subtype.ext
  change flipL (F (y,z) : E5) = (F (flipAxis y,z) : E5)
  rw [hF,hF,map_add,map_smul,map_smul,flipL_normal]
  rfl

run_cmd recordBoundary "NATIVE_TWO_SIGN_STEREOGRAPHIC_FLIP"

private theorem tube_coordinates (F : Axis × W → S4)
    (hF : ∀ (y : Axis) (z : W), (F (y,z) : E5) =
      Real.cos (radius z) • ((y : S4) : E5) + Real.sinc (radius z) • normal z)
    (y : Axis) (z : W) :
    (F (y,z) : E5) 0 = Real.cos (radius z) * ((y : S4) : E5) 0 ∧
    (F (y,z) : E5) 1 = Real.cos (radius z) * ((y : S4) : E5) 1 ∧
    (F (y,z) : E5) 2 = Real.cos (radius z) * ((y : S4) : E5) 2 ∧
      z5 (F (y,z) : E5) = (Real.sinc (radius z) : ℂ) * pairComplex z := by
  rw [hF]
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [normal,PiLp.single_apply,PiLp.smul_apply,smul_eq_mul]
  · norm_num [normal,PiLp.single_apply,PiLp.smul_apply,smul_eq_mul]
  · norm_num [normal,PiLp.single_apply,PiLp.smul_apply,smul_eq_mul]
  · have h3 : ((y : S4) : E5) 3 = 0 := y.property.1
    have h4 : ((y : S4) : E5) 4 = 0 := y.property.2
    norm_num [z5,read5,pairComplex,normal,PiLp.single_apply,PiLp.smul_apply,smul_eq_mul,h3,h4]
    ring

private def rotatePair (θ : ℝ) (z : W) : W :=
  (Real.cos θ * z.1 - Real.sin θ * z.2, Real.sin θ * z.1 + Real.cos θ * z.2)

private theorem rotate_radius (θ : ℝ) (z : W) : radius (rotatePair θ z) = radius z := by
  unfold radius rotatePair
  congr 1
  linear_combination (z.1 ^ 2 + z.2 ^ 2) * Real.sin_sq_add_cos_sq θ

private theorem rotate_complex (θ : ℝ) (z : W) :
    pairComplex (rotatePair θ z) = Complex.exp ((θ : ℂ) * Complex.I) * pairComplex z := by
  change ((Real.cos θ * z.1 - Real.sin θ * z.2 : ℝ) : ℂ) +
    ((Real.sin θ * z.1 + Real.cos θ * z.2 : ℝ) : ℂ) * Complex.I =
      Complex.exp ((θ : ℂ) * Complex.I) * ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  push_cast
  linear_combination -(Complex.sin (θ : ℂ) * (z.2 : ℂ)) * Complex.I_sq

private theorem tube_power (ν : ℕ) (F : Axis × W → S4)
    (hF : ∀ (y : Axis) (z : W), (F (y,z) : E5) =
      Real.cos (radius z) • ((y : S4) : E5) + Real.sinc (radius z) • normal z)
    (q : S4 → S4) (hq : ∀ p : S4, (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
      (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p : E5) = power ν (z5 (p : E5)))
    (y : Axis) (z : W) (hz : radius z < Real.pi / 2) :
    q (F (y,z)) = F (y,powerPair ν z) := by
  have h := tube_coordinates F hF y z
  have h' := tube_coordinates F hF y (powerPair ν z)
  have hp := hq (F (y,z))
  have hr := powerPair_radius ν z
  apply Subtype.ext
  apply eq5_of_coordinates
  · rw [hp.1,h.1,h'.1,hr]
  · rw [hp.2.1,h.2.1,h'.2.1,hr]
  · rw [hp.2.2.1,h.2.2.1,h'.2.2.1,hr]
  · rw [hp.2.2.2,h.2.2.2,h'.2.2.2,hr,power_scale ν (sinc_positive (radius_nonneg z) hz).le,
      powerPair_complex]

private theorem tube_rotation (F : Axis × W → S4)
    (hF : ∀ (y : Axis) (z : W), (F (y,z) : E5) =
      Real.cos (radius z) • ((y : S4) : E5) + Real.sinc (radius z) • normal z)
    (y : Axis) (z : W) (θ : ℝ) :
    RoundS4CyclicGeometry.sphereRotate θ (F (y,z)) = F (y,rotatePair θ z) := by
  have h := tube_coordinates F hF y z
  have h' := tube_coordinates F hF y (rotatePair θ z)
  have hr := rotate_radius θ z
  apply Subtype.ext
  apply eq5_of_coordinates
  · change (F (y,z) : E5) 0 = _
    rw [h.1,h'.1,hr]
  · change (F (y,z) : E5) 1 = _
    rw [h.2.1,h'.2.1,hr]
  · change (F (y,z) : E5) 2 = _
    rw [h.2.2.1,h'.2.2.1,hr]
  · change pairComplex (rotatePair θ (read5 (F (y,z) : E5))) = _
    rw [rotate_complex,h'.2.2.2,hr,rotate_complex]
    change _ * z5 (F (y,z) : E5) = _
    rw [h.2.2.2]
    ring

private abbrev zeroChart := RoundS4CyclicGeometry.chartZeroOPH
private abbrev zeroStereo := S4StereographicMetric.sphereMap false

private theorem zero_stereo_native : RoundS4CyclicGeometry.chartZero = zeroStereo :=
  S4StereographicTransitionPositive.actual_chart_transition.1

private theorem zeroStereo_source (u : E4) : zeroStereo u ∈ zeroChart.source := by
  have hu : u ∈ zeroChart.target := by rw [RoundS4CyclicGeometry.chartZero_target]; trivial
  have h := zeroChart.map_target hu
  rw [RoundS4CyclicGeometry.chartZeroOPH_inverse_literal,zero_stereo_native] at h
  exact h

private theorem zeroStereo_left (p : S4) (hp : p ∈ zeroChart.source) : zeroStereo (zeroChart p) = p := by
  rw [← zero_stereo_native,← RoundS4CyclicGeometry.chartZeroOPH_inverse_literal]
  exact zeroChart.left_inv hp

private theorem euclidean_inverse_germ (f : E4 → E4) {x : E4}
    (h : ContDiffAt ℝ ∞ f x) (hdet : (fderiv ℝ f x).det ≠ 0) :
    ∃ r : E4 → E4, r (f x) = x ∧ ContDiffAt ℝ ∞ r (f x) ∧
      (∀ᶠ y in 𝓝 (f x), f (r y) = y) := by
  have hD : HasFDerivAt f (fderiv ℝ f x) x := (h.differentiableAt (by simp)).hasFDerivAt
  let e := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hdet
  have he : HasFDerivAt f (e : E4 →L[ℝ] E4) x := by
    unfold e
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hD
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨h.localInverse he hinf,h.localInverse_apply_image he hinf,h.to_localInverse he hinf,
    (h.hasStrictFDerivAt' he hinf).eventually_right_inverse⟩

private theorem smooth_zero_tube_inverse (G : E4 → S4) (D : Set E4) (hD : IsOpen D)
    (hSmooth : ContDiffOn ℝ ∞ (zeroChart ∘ G) D)
    (hInj : Set.InjOn (zeroChart ∘ G) D)
    (hHit : ∀ x ∈ D, zeroStereo (zeroChart (G x)) = G x)
    (hDet : ∀ x ∈ D, (fderiv ℝ (zeroChart ∘ G) x).det ≠ 0) :
    ∃ R : S4 → E4, ContMDiffOn (𝓡 4) 𝓘(ℝ,E4) ∞ R (G '' D) ∧
      (∀ x ∈ D, R (G x) = x) ∧ (∀ p ∈ G '' D, R p ∈ D ∧ G (R p) = p) := by
  classical
  let R : S4 → E4 := fun p => if hp : p ∈ G '' D then Classical.choose hp else 0
  have hRight (p : S4) (hp : p ∈ G '' D) : R p ∈ D ∧ G (R p) = p := by
    unfold R
    rw [dite_eq_left hp]
    exact Classical.choose_spec hp
  have hLeft (x : E4) (hx : x ∈ D) : R (G x) = x := by
    obtain ⟨hm,he⟩ := hRight (G x) ⟨x,hx,rfl⟩
    exact hInj hm hx (congrArg (fun p : S4 => zeroChart p) he)
  refine ⟨R,?_,hLeft,hRight⟩
  rintro p ⟨x,hx,rfl⟩
  have hChartAt := hSmooth.contDiffAt (hD.mem_nhds hx)
  obtain ⟨r,hr0,hrSmooth,hr⟩ := euclidean_inverse_germ (zeroChart ∘ G) hChartAt (hDet x hx)
  have hpSource : G x ∈ zeroChart.source :=
    (hHit x hx) ▸ zeroStereo_source (zeroChart (G x))
  have hChart : ContMDiffAt (𝓡 4) 𝓘(ℝ,E4) ∞ zeroChart (G x) :=
    RoundS4CyclicGeometry.chartZeroOPH_smooth.contMDiffAt (zeroChart.open_source.mem_nhds hpSource)
  have hR : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ r (zeroChart (G x)) := hrSmooth.contMDiffAt
  let localR : S4 → E4 := r ∘ zeroChart
  have hLocal : ContMDiffAt (𝓡 4) 𝓘(ℝ,E4) ∞ localR (G x) := hR.comp (G x) hChart
  have hAtD : localR (G x) ∈ D := by
    change r ((zeroChart ∘ G) x) ∈ D
    rw [hr0]
    exact hx
  have hDnear : ∀ᶠ p in 𝓝 (G x), localR p ∈ D :=
    hLocal.continuousAt.eventually (hD.eventually_mem hAtD)
  have hEqNear : ∀ᶠ p in 𝓝 (G x), zeroChart (G (localR p)) = zeroChart p :=
    hChart.continuousAt.eventually hr
  refine (hLocal.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hDnear,hEqNear,zeroChart.open_source.eventually_mem hpSource] with p hpD hpE hpSource'
  have hpG : G (localR p) = p := calc
    _ = zeroStereo (zeroChart (G (localR p))) := (hHit _ hpD).symm
    _ = zeroStereo (zeroChart p) := congrArg zeroStereo hpE
    _ = p := zeroStereo_left p hpSource'
  exact (congrArg R hpG).symm.trans (hLeft _ hpD)

private def hole : Set S4 := {p | (p : E5) 1 = 0 ∧ (p : E5) 2 = 0 ∧ (p : E5) 0 ≤ 0}

private theorem hole_closed : IsClosed hole := by
  have h (i : Fin 5) : Continuous (fun p : S4 => (p : E5) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) i).comp continuous_subtype_val
  exact (isClosed_eq (h 1) continuous_const).inter
    ((isClosed_eq (h 2) continuous_const).inter (isClosed_le (h 0) continuous_const))

private theorem tubeCover (a b : E4 → S4) (D : Set E4) (ε : ℝ)
    (hZero : a '' D = {p : S4 | radius (read5 p) < Real.sin ε} \ hole)
    (hFlip : ∀ x, b x = flipSphere (a x)) :
    {p : S4 | radius (read5 p) < Real.sin ε} = a '' D ∪ b '' D := by
  have hSameRadius (p : S4) : radius (read5 (flipSphere p : E5)) = radius (read5 p) :=
    congrArg radius (flip_read p)
  ext p
  constructor
  · intro hp
    by_cases hh : p ∈ hole
    · right
      have hNo : flipSphere p ∉ hole := by
        intro hf
        have h0 : (p : E5) 0 = 0 := by
          have hSign : -(p : E5) 0 ≤ 0 := by
            have hh0 : (flipSphere p : E5) 0 ≤ 0 := hf.2.2
            change flipL (p : E5) 0 ≤ 0 at hh0
            rw [flipL_vector] at hh0
            exact hh0
          exact le_antisymm hh.2.2 (neg_nonpos.mp hSign)
        have hOne := radius_eq_one_of_tangent_zero p h0 hh.1 hh.2.1
        have hLess : radius (read5 p) < Real.sin ε := hp
        rw [hOne] at hLess
        exact (not_lt_of_ge (Real.sin_le_one ε)) hLess
      have hFlipMem : flipSphere p ∈ a '' D := by
        rw [hZero]
        refine ⟨?_,hNo⟩
        change radius (read5 (flipSphere p : E5)) < Real.sin ε
        rw [hSameRadius]
        exact hp
      obtain ⟨x,hx,he⟩ := hFlipMem
      exact ⟨x,hx,(hFlip x).trans ((congrArg flipSphere he).trans (flipSphere_involutive p))⟩
    · left
      rw [hZero]
      exact ⟨hp,hh⟩
  · rintro (ha | hb)
    · rw [hZero] at ha
      exact ha.1
    · obtain ⟨x,hx,rfl⟩ := hb
      have ha : a x ∈ a '' D := ⟨x,hx,rfl⟩
      rw [hZero] at ha
      change radius (read5 (b x : E5)) < Real.sin ε
      rw [hFlip,hSameRadius]
      exact ha.1

run_cmd recordBoundary "TUBE_EQUIVARIANCE_INVERSE_AND_COVER_HELPERS"

theorem the_original_fixed_axis_has_its_equivariant_native_tube_charts :
let E2 := EuclideanSpace ℝ (Fin 2);
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let S := S4StereographicMetric.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let W := ℝ × ℝ;
let radius := fun z : W => Real.sqrt (z.1^2 + z.2^2);
let normal := fun (z : W) =>
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
    z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5);
let normalRead := fun (p : S) => ((p : E5) 3, (p : E5) 4);
let basePart := fun (p : S) => (p : E5) - normal (normalRead p);
let T : Set S := {p | basePart p ≠ 0};
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let z5 := fun x : E5 => (x 3 : ℂ) + (x 4 : ℂ) * Complex.I;
let power := fun (ν : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν;
let Q := fun (ν : ℕ) (x : E4) =>
  (!₂[x 0,x 1,(power ν (z4 x)).re,(power ν (z4 x)).im] : E4);
let emb := fun u : E2 => (!₂[u 0,u 1,0,0] : E4);
let base := fun x : E4 => (!₂[x 0,x 1] : E2);
let scale := fun (t : ℝ) (x : E4) => (!₂[x 0,x 1,t * x 2,t * x 3] : E4);
let readNormal := fun x : E4 => (x 2,x 3);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  ∃ (q : ContinuousMap S S) (hT : IsOpen T),
    let Tube : TopologicalSpace.Opens S := ⟨T,hT⟩;
    ∃ (axisProj : Tube → S) (F : Axis × W → S) (axisChart : Bool → E2 → Axis),
      IsOpenMap q ∧ Surjective q ∧
      (∀ p : S, (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
        (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p : E5) = power ν (z5 (p : E5))) ∧
      ContMDiff (𝓡 4) (𝓡 4) ∞ axisProj ∧
      (∀ p : Tube, axisProj p ∈ RoundS4CyclicGeometry.axis ∧
        (axisProj p : E5) = ‖basePart p.val‖⁻¹ • basePart p.val) ∧
      (∀ (y : Axis) (z : W), (F (y,z) : E5) = Real.cos (radius z) • ((y : S) : E5) +
        Real.sinc (radius z) • normal z) ∧
      (∀ (c : Bool) (u : E2), (axisChart c u : S) = S4StereographicMetric.sphereMap c (emb u)) ∧
      let G := fun (c : Bool) (x : E4) => F (axisChart c (base x),readNormal x);
      (∀ c : Bool, ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ (G c)) ∧
      (∀ (c : Bool) (x : E4), radius (readNormal x) < Real.pi / 2 →
        q (G c x) = G c (Q ν x) ∧
        ∀ θ : ℝ, RoundS4CyclicGeometry.sphereRotate θ (G c x) =
          G c (RoundS4CyclicGeometry.normalRotate θ x)) ∧
      ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
        let D : Set E4 := {x | radius (readNormal x) < ε};
        let V : Set S := {p | radius (normalRead p) < Real.sin ε};
        IsOpen D ∧ V = G false '' D ∪ G true '' D ∧
        ∃ R : Bool → S → E4,
          ∀ c : Bool,
            IsOpen (G c '' D) ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (R c) (G c '' D) ∧
            (∀ x ∈ D, R c (G c x) = x ∧ ∃ hx : G c x ∈ T,
              axisProj ⟨G c x,hx⟩ = (axisChart c (base x) : S)) ∧
            (∀ p ∈ G c '' D, R c p ∈ D ∧ G c (R c p) = p) ∧
            (∀ x ∈ D, ∀ t : ℝ, t ∈ Set.Icc 0 1 →
              scale t x ∈ D ∧
              G c (scale t x) = F (axisChart c (base x),t • readNormal x)) := by
  intro E2' E4' E5' S Axis' W' rad normV normalRead basePart T z4' z5' pow qLocal emb' base' scale' readNormal ν ell hPos hLt
  obtain ⟨Q4,Q5,_,q,_,_,_,_,_,hQ5,_,_,_,hq5,_,_,hqOpen,hqSurj,_⟩ :=
    OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts.the_original_sphere_angular_quotient_commutes_with_its_two_native_charts
      ν ell hPos hLt
  have hq (p : S4) : (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
      (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p : E5) = power ν (z5 (p : E5)) := by
    rw [hq5 p]
    exact ⟨(hQ5 p).1,(hQ5 p).2.1,(hQ5 p).2.2.1,(hQ5 p).2.2.2.1⟩
  obtain ⟨hT,axisProj,hAxisSmooth,hAxisRead,_,_,hProjTube⟩ :=
    OriginalFixedAxisTubeHasItsSmoothRetraction.the_original_fixed_axis_tube_has_its_smooth_retraction
  obtain ⟨_,F,_,hF,_,_,hTube⟩ :=
    S4ActualFixedAxisNormalTubeAndGaussianPhase.the_original_fixed_axis_has_its_actual_normal_tube_and_phase
  obtain ⟨a0,ha0,_,_,_,hSmooth0,_,hJacobian⟩ :=
    S4ActualFixedAxisTubeStereographicJacobian.actual_fixed_tube_chart_has_the_round_cos_squared_sinc_jacobian F hF
  let axisChart : Bool → E2 → Axis := fun c u => if c then flipAxis (a0 u) else a0 u
  have hAxis (c : Bool) (u : E2) : (axisChart c u : S4) = S4StereographicMetric.sphereMap c (emb u) := by
    cases c
    · exact ha0 u
    · change flipSphere (a0 u : S4) = S4StereographicMetric.sphereMap true (emb u)
      have ht : (a0 u : S4) = S4StereographicMetric.sphereMap false (emb u) := ha0 u
      exact (congrArg flipSphere ht).trans (flip_stereo_embedding u)
  refine ⟨q,hT,axisProj,F,axisChart,hqOpen,hqSurj,hq,hAxisSmooth,hAxisRead,hF,hAxis,?_⟩
  intro G
  have hFlipG (x : E4) : G true x = flipSphere (G false x) := (flip_tube F hF (a0 (base x)) (read x)).symm
  have hMD0 : ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ (G false) :=
    ContMDiff.codRestrict_sphere (n := 4) hSmooth0.contMDiff (fun x => (G false x).property)
  refine ⟨?_,?_,?_⟩
  · intro c
    cases c
    · exact hMD0
    · have he : G true = flipSphere ∘ G false := funext hFlipG
      rw [he]
      exact flipSphere_smooth.comp hMD0
  · intro c x hx
    refine ⟨?_,?_⟩
    · exact tube_power ν F hF q hq (axisChart c (base x)) (read x) hx
    · intro θ
      exact tube_rotation F hF (axisChart c (base x)) (read x) θ
  intro ε hε hπ D V
  obtain ⟨hD,hChart,hInj,hHit,hImage,_,hDensity⟩ := hJacobian ε hε hπ
  have hImg0 : G false '' D = V \ hole := hImage
  obtain ⟨_,hV,_,_,_,_,_⟩ := hTube ε hε hπ
  have hOpen0 : IsOpen (G false '' D) := hImg0.symm ▸ (hV.sdiff hole_closed : IsOpen (V \ hole))
  have hImg1 : G true '' D = flipSphere '' (G false '' D) := by
    rw [← Set.image_comp]
    exact congrArg (fun f : E4 → S4 => f '' D) (funext hFlipG)
  have hOpen1 : IsOpen (G true '' D) := by
    rw [hImg1]
    exact flipHomeo.isOpenMap _ hOpen0
  have hDet (x : E4) (hx : x ∈ D) : (fderiv ℝ (zeroChart ∘ G false) x).det ≠ 0 := by
    have hCos : 0 < Real.cos (radius (read x)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [radius_nonneg (read x),Real.pi_pos],hx.trans hπ⟩
    have hSinc := sinc_positive (radius_nonneg (read x)) (hx.trans hπ)
    have hStereo := S4StereographicMetric.conformalFactor_positive (emb (base x))
    have hJac := (hDensity x hx).2.2
    change (S4StereographicMetric.conformalFactor (zeroChart (G false x)))^4 *
      |(fderiv ℝ (zeroChart ∘ G false) x).det| =
        (Real.cos (radius (read x)))^2 * (S4StereographicMetric.conformalFactor (emb (base x)))^2 *
          Real.sinc (radius (read x)) at hJac
    intro h0
    rw [h0,abs_zero,mul_zero] at hJac
    exact (ne_of_gt (mul_pos (mul_pos (pow_pos hCos 2) (pow_pos hStereo 2)) hSinc)) hJac.symm
  obtain ⟨R0,hR0,hL0,hI0⟩ := smooth_zero_tube_inverse (G false) D hD hChart hInj hHit hDet
  let R : Bool → S4 → E4 := fun c p => if c then R0 (flipSphere p) else R0 p
  have hMaps : Set.MapsTo flipSphere (G true '' D) (G false '' D) := by
    rintro p ⟨x,hx,rfl⟩
    refine ⟨x,hx,?_⟩
    rw [hFlipG,flipSphere_involutive]
  have hR (c : Bool) : ContMDiffOn (𝓡 4) 𝓘(ℝ,E4) ∞ (R c) (G c '' D) := by
    cases c
    · exact hR0
    · exact hR0.comp flipSphere_smooth.contMDiffOn hMaps
  have hLeft (c : Bool) (x : E4) (hx : x ∈ D) : R c (G c x) = x := by
    cases c
    · exact hL0 x hx
    · change R0 (flipSphere (G true x)) = x
      rw [hFlipG,flipSphere_involutive]
      exact hL0 x hx
  have hRight (c : Bool) (p : S4) (hp : p ∈ G c '' D) : R c p ∈ D ∧ G c (R c p) = p := by
    obtain ⟨x,hx,rfl⟩ := hp
    rw [hLeft c x hx]
    exact ⟨hx,rfl⟩
  have hCover : V = G false '' D ∪ G true '' D := tubeCover (G false) (G true) D ε hImg0 hFlipG
  obtain ⟨incl,e,hForward,hBack,_⟩ := hProjTube ε hε hπ
  have hProj (c : Bool) (x : E4) (hx : x ∈ D) :
      ∃ hp : G c x ∈ T, axisProj ⟨G c x,hp⟩ = (axisChart c (base x) : S4) := by
    let a : {w : Axis × W | radius w.2 < ε} := ⟨(axisChart c (base x),read x),hx⟩
    have hSame : (e a : S4) = G c x := Subtype.ext ((hForward a).trans (hF _ _).symm)
    have hp : G c x ∈ T := hSame ▸ incl (e a).property
    refine ⟨hp,?_⟩
    have he := hBack (e a)
    have hAxisInv := congrArg (fun v : {w : Axis × W | radius w.2 < ε} =>
      (v.1.1 : S4)) (e.symm_apply_apply a)
    have hp' : (⟨G c x,hp⟩ : (⟨T,hT⟩ : TopologicalSpace.Opens S4)) =
        ⟨(e a : S4),incl (e a).property⟩ := Subtype.ext hSame.symm
    rw [hp']
    exact he.trans hAxisInv
  refine ⟨hD,hCover,R,?_⟩
  intro c
  refine ⟨?_,hR c,fun x hx => ⟨hLeft c x hx,hProj c x hx⟩,hRight c,?_⟩
  · cases c
    · exact hOpen0
    · exact hOpen1
  · intro x hx t ht
    refine ⟨?_,rfl⟩
    change radius (t • read x) < ε
    rw [radius_smul t ht.1]
    have hle : t * radius (read x) ≤ radius (read x) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (radius_nonneg (read x))
    exact hle.trans_lt hx

run_cmd recordBoundary "ACTUAL_PAIRED_CHARTS_RETRACTION_AND_RADIAL_SCALING"

end KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasItsEquivariantNativeTubeCharts
