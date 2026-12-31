import KnotHolonomy.ProofExecution20261113.OriginalFourBallBoundaryFlux
import KnotHolonomy.ProofExecution20261113.S4OriginalRoundVolumeInItsTwoOrientedFourBalls
import KnotHolonomy.ProofExecution20261113.OriginalChernSimonsGaugeTransitionTransgression

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped ENNReal BigOperators ContDiff InnerProductSpace _root_.Topology Interval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.TwoOriginalFourBallStokesIntegralsHaveTheirCommonOrientedEquator

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B795:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8650eae3735d_B795_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

private abbrev E := S4StereographicMetric.E4
private abbrev Ball := Metric.closedBall (0 : E) 1
private abbrev Sphere := ↥(Metric.sphere (0 : E) 1)
private abbrev area : Measure Sphere := (volume : Measure E).toSphere
private abbrev Form4 := Fin 4 → Fin 4 → Fin 4 → E → ℂ

private def signedCoefficient (C : Form4) (i : Fin 4) : E → ℂ :=
  (![C 1 2 3, (fun x => -C 0 2 3 x), C 0 1 3, (fun x => -C 0 1 2 x)] :
    Fin 4 → E → ℂ) i

private def exteriorDerivative (C : Form4) (x : E) : ℂ :=
  fderiv ℝ (C 1 2 3) x (S4StereographicMetric.basis 0) -
    fderiv ℝ (C 0 2 3) x (S4StereographicMetric.basis 1) +
    fderiv ℝ (C 0 1 3) x (S4StereographicMetric.basis 2) -
    fderiv ℝ (C 0 1 2) x (S4StereographicMetric.basis 3)

private def boundaryFlux (C : Form4) (u : Sphere) : ℂ :=
  ((u : E) 0 : ℂ) * C 1 2 3 u - ((u : E) 1 : ℂ) * C 0 2 3 u +
    ((u : E) 2 : ℂ) * C 0 1 3 u - ((u : E) 3 : ℂ) * C 0 1 2 u

private theorem signed_derivatives (C : Form4) (x : E) :
    (∑ i, fderiv ℝ (signedCoefficient C i) x (S4StereographicMetric.basis i)) =
      exteriorDerivative C x := by
  rw [Fin.sum_univ_four]
  change fderiv ℝ (C 1 2 3) x (S4StereographicMetric.basis 0) +
      fderiv ℝ (-(C 0 2 3)) x (S4StereographicMetric.basis 1) +
      fderiv ℝ (C 0 1 3) x (S4StereographicMetric.basis 2) +
      fderiv ℝ (-(C 0 1 2)) x (S4StereographicMetric.basis 3) =
    exteriorDerivative C x
  simp only [fderiv_neg, neg_apply, exteriorDerivative]
  abel

private theorem component_stokes {O : Set E} (C : Form4) (P : ℂ →L[ℝ] ℝ)
    (hO : IsOpen O) (hBall : Ball ⊆ O) (hC : ∀ i j k, ContDiffOn ℝ ∞ (C i j k) O) :
    IntegrableOn (fun x => P (exteriorDerivative C x)) Ball (volume : Measure E) ∧
    Integrable (fun u => P (boundaryFlux C u)) area ∧
    (∫ x in Ball, P (exteriorDerivative C x) ∂(volume : Measure E)) =
      ∫ u, P (boundaryFlux C u) ∂area := by
  let V (x : E) : E := WithLp.toLp 2 (fun i => P (signedCoefficient C i x))
  have hSigned (i : Fin 4) : ContDiffOn ℝ ∞ (signedCoefficient C i) O := by
    fin_cases i
    · exact hC 1 2 3
    · exact (hC 0 2 3).neg
    · exact hC 0 1 3
    · exact (hC 0 1 2).neg
  have hV : ContDiffOn ℝ 1 V O := by
    refine (contDiffOn_piLp 2).mpr ?_
    intro i
    exact (P.contDiff.comp_contDiffOn (hSigned i)).of_le (by simp)
  obtain ⟨hDivInt,hFluxInt,hEquality⟩ :=
    OriginalFourBallBoundaryFlux.the_original_four_ball_divergence_is_its_positive_boundary_flux.2
      O V hO hBall hV
  let div (x : E) : ℝ := ∑ i : Fin 4, inner ℝ (fderiv ℝ V x (S4StereographicMetric.basis i))
    (S4StereographicMetric.basis i)
  have hDiv (x : E) (hx : x ∈ Ball) : div x = P (exteriorDerivative C x) := by
    have hxO := hBall hx
    have hdV : DifferentiableAt ℝ V x :=
      ((hV.contDiffAt (hO.mem_nhds hxO))).differentiableAt (by norm_num)
    rw [← signed_derivatives C x, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    let b := S4StereographicMetric.basis i
    let project : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i
    have hdSigned : DifferentiableAt ℝ (signedCoefficient C i) x :=
      ((hSigned i).contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp)
    have hp := project.hasFDerivAt.comp x hdV.hasFDerivAt
    have hP := P.hasFDerivAt.comp x hdSigned.hasFDerivAt
    calc
      inner ℝ (fderiv ℝ V x b) b = (fderiv ℝ V x b) i := by
        simp [b, S4StereographicMetric.basis, EuclideanSpace.inner_single_right]
      _ = fderiv ℝ (fun y => P (signedCoefficient C i y)) x b :=
        (DFunLike.congr_fun hp.fderiv b).symm
      _ = P (fderiv ℝ (signedCoefficient C i) x b) := DFunLike.congr_fun hP.fderiv b
  have hFlux (u : Sphere) : inner ℝ (V (u : E)) (u : E) = P (boundaryFlux C u) := by
    have hSum : inner ℝ (V (u : E)) (u : E) =
        ∑ i : Fin 4, (u : E) i * P (signedCoefficient C i u) := by
      simp [V, PiLp.inner_apply, RCLike.inner_apply]
    rw [hSum, Fin.sum_univ_four]
    simp only [boundaryFlux, ← Complex.real_smul, map_add, map_sub, map_smul, smul_eq_mul]
    change (u : E) 0 * P (C 1 2 3 u) + (u : E) 1 * P (-C 0 2 3 u) +
        (u : E) 2 * P (C 0 1 3 u) + (u : E) 3 * P (-C 0 1 2 u) = _
    simp only [map_neg]
    ring
  have hAE : div =ᵐ[(volume : Measure E).restrict Ball] fun x => P (exteriorDerivative C x) := by
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
    exact hDiv x hx
  have hFluxEq : (fun u : Sphere => inner ℝ (V (u : E)) (u : E)) =
      fun u => P (boundaryFlux C u) := funext hFlux
  change Integrable div ((volume : Measure E).restrict Ball) at hDivInt
  change (∫ x in Ball, div x ∂(volume : Measure E)) =
      ∫ u : Sphere, inner ℝ (V (u : E)) (u : E) ∂area at hEquality
  rw [hFluxEq] at hFluxInt hEquality
  exact ⟨hDivInt.congr hAE, hFluxInt, (integral_congr_ae hAE).symm.trans hEquality⟩

private theorem integrable_from_components {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ}
    (hre : Integrable (fun x => Complex.reCLM (f x)) μ)
    (him : Integrable (fun x => Complex.imCLM (f x)) μ) : Integrable f μ := by
  have hr : Integrable (fun x => ((f x).re : ℂ)) μ := hre.ofReal
  have hi : Integrable (fun x => ((f x).im : ℂ)) μ := him.ofReal
  exact (hr.add (hi.mul_const Complex.I)).congr (Eventually.of_forall fun x => Complex.re_add_im (f x))

private theorem complex_stokes {O : Set E} (C : Form4)
    (hO : IsOpen O) (hBall : Ball ⊆ O) (hC : ∀ i j k, ContDiffOn ℝ ∞ (C i j k) O) :
    IntegrableOn (exteriorDerivative C) Ball (volume : Measure E) ∧
    Integrable (boundaryFlux C) area ∧
    (∫ x in Ball, exteriorDerivative C x ∂(volume : Measure E)) = ∫ u, boundaryFlux C u ∂area := by
  obtain ⟨hdr,hfr,her⟩ := component_stokes C Complex.reCLM hO hBall hC
  obtain ⟨hdi,hfi,hei⟩ := component_stokes C Complex.imCLM hO hBall hC
  have hd : Integrable (exteriorDerivative C) ((volume : Measure E).restrict Ball) :=
    integrable_from_components hdr hdi
  have hf : Integrable (boundaryFlux C) area := integrable_from_components hfr hfi
  refine ⟨hd,hf,?_⟩
  apply Complex.ext
  · exact (Complex.reCLM.integral_comp_comm hd).symm.trans
      (her.trans (Complex.reCLM.integral_comp_comm hf))
  · exact (Complex.imCLM.integral_comp_comm hd).symm.trans
      (hei.trans (Complex.imCLM.integral_comp_comm hf))

run_cmd recordBoundary "REAL_AND_IMAGINARY_STOKES_ON_THE_ACTUAL_UNIT_BALL"

private abbrev R : E ≃ₗᵢ[ℝ] E := RoundS4CyclicGeometry.reflectionIsometry

private theorem reflection_actual (x : E) : R x = S4StereographicMetric.reflection x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [R, RoundS4CyclicGeometry.reflectionIsometry, RoundS4CyclicGeometry.reflectFirst,
    S4StereographicMetric.reflection, PiLp.toLp_apply]

private theorem reflection_involutive : Function.Involutive R := fun x => R.symm_apply_apply x

private def sphereReflection (u : Sphere) : Sphere :=
  ⟨R (u : E), by
    rw [Metric.mem_sphere, dist_zero_right, R.norm_map]
    simpa only [Metric.mem_sphere, dist_zero_right] using u.property⟩

private theorem sphereReflection_involutive : Function.Involutive sphereReflection := by
  intro u
  apply Subtype.ext
  exact reflection_involutive (u : E)

private theorem sphereReflection_continuous : Continuous sphereReflection :=
  (R.continuous.comp continuous_subtype_val).subtype_mk _

private def reflectedSphere : Sphere ≃ᵐ Sphere :=
  MeasurableEquiv.ofInvolutive sphereReflection sphereReflection_involutive
    sphereReflection_continuous.measurable

open scoped Pointwise in
private theorem reflected_sphere_cone (t : Set Sphere) :
    R ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' t : Set E)) =
      Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereReflection ⁻¹' t) : Set E) := by
  ext x
  constructor
  · change R x ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' t : Set E) → _
    rintro ⟨r,hr,_,⟨u,hu,rfl⟩,h⟩
    refine ⟨r,hr,(sphereReflection u : E),⟨sphereReflection u,?_,rfl⟩,?_⟩
    · change sphereReflection (sphereReflection u) ∈ t
      rw [sphereReflection_involutive]
      exact hu
    · calc
        r • (sphereReflection u : E) = R (r • (u : E)) := (R.map_smul r (u : E)).symm
        _ = R (R x) := congrArg R h
        _ = x := reflection_involutive x
  · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
    change R (r • (u : E)) ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' t : Set E)
    exact ⟨r,hr,R (u : E),⟨sphereReflection u,hu,rfl⟩,(R.map_smul r (u : E)).symm⟩

open scoped Pointwise in
private theorem sphereReflection_preserving : MeasurePreserving reflectedSphere area area := by
  refine ⟨reflectedSphere.measurable,?_⟩
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply reflectedSphere.measurable ht,
    Measure.toSphere_apply' _ (reflectedSphere.measurable ht), Measure.toSphere_apply' _ ht]
  change (_ : ℝ≥0∞) * (volume : Measure E)
      (Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereReflection ⁻¹' t) : Set E)) = _
  rw [← reflected_sphere_cone]
  have hR : MeasurePreserving R (volume : Measure E) volume := R.measurePreserving
  rw [hR.measure_preimage_emb R.toHomeomorph.measurableEmbedding]

private def reflectionSign (i : Fin 4) : ℂ := if i = 0 then -1 else 1

private def reflectedForm (C : Form4) (i j k : Fin 4) (x : E) : ℂ :=
  reflectionSign i * reflectionSign j * reflectionSign k * C i j k (S4StereographicMetric.reflection x)

private theorem reflected_flux (C : Form4) (u : Sphere) :
    boundaryFlux (reflectedForm C) u = -boundaryFlux C (reflectedSphere u) := by
  have hPhysical : (reflectedSphere u : E) = S4StereographicMetric.reflection (u : E) :=
    reflection_actual (u : E)
  simp only [boundaryFlux, reflectedForm, hPhysical]
  norm_num [reflectionSign, S4StereographicMetric.reflection, PiLp.toLp_apply, Complex.ofReal_neg]
  ring

run_cmd recordBoundary "MEASURE_PRESERVING_EQUATOR_REFLECTION_AND_NEGATIVE_FLUX"
run_cmd recordBoundary "ORIGINAL_PUBLIC_TYPE_BEGIN"

set_option linter.unusedTactic false in
theorem the_two_original_four_ball_integrals_have_their_common_oriented_equator :
let E4 := S4StereographicMetric.E4;
let D := Metric.closedBall (0 : E4) 1;
let S := ↥(Metric.sphere (0 : E4) 1);
let σ := (volume : Measure E4).toSphere;
let b := S4StereographicMetric.basis;
let reflect := S4StereographicMetric.reflection;
let sign := fun i : Fin 4 => if i = 0 then (-1 : ℂ) else (1 : ℂ);
let Form := Fin 4 → Fin 4 → Fin 4 → E4 → ℂ;
let flux := fun (C : Form) (u : S) =>
  ((u : E4) 0 : ℂ) * C 1 2 3 u - ((u : E4) 1 : ℂ) * C 0 2 3 u +
    ((u : E4) 2 : ℂ) * C 0 1 3 u - ((u : E4) 3 : ℂ) * C 0 1 2 u;
let pull := fun (C : Form) (i j k : Fin 4) (x : E4) =>
  sign i * sign j * sign k * C i j k (reflect x);
let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
let dC := fun (C : Form) (x : E4) =>
  dc 0 (C 1 2 3) x - dc 1 (C 0 2 3) x + dc 2 (C 0 1 3) x - dc 3 (C 0 1 2) x;
∀ (Ozero Oinfty : Set E4) (Czero Cinfty : Form),
  IsOpen Ozero → IsOpen Oinfty → D ⊆ Ozero → D ⊆ Oinfty →
  (∀ i j k : Fin 4, ContDiffOn ℝ ∞ (Czero i j k) Ozero) →
  (∀ i j k : Fin 4, ContDiffOn ℝ ∞ (Cinfty i j k) Oinfty) →
  IntegrableOn (dC Czero) D (volume : Measure E4) ∧
  IntegrableOn (dC Cinfty) D (volume : Measure E4) ∧
  Integrable (flux Czero) σ ∧ Integrable (flux (pull Cinfty)) σ ∧
  (∫ x in D, dC Czero x ∂(volume : Measure E4)) +
    (∫ x in D, dC Cinfty x ∂(volume : Measure E4)) =
      ∫ u : S, (flux Czero u - flux (pull Cinfty) u) ∂σ
:= by
  intro E4 D S σ b reflect sign Form flux pull dc dC Ozero Oinfty Czero Cinfty
    hOzero hOinfty hDzero hDinfty hCzero hCinfty
  obtain ⟨hdZero,hfZero,hEqZero⟩ := complex_stokes Czero hOzero hDzero hCzero
  obtain ⟨hdInfty,hfInfty,hEqInfty⟩ := complex_stokes Cinfty hOinfty hDinfty hCinfty
  have hPull : flux (pull Cinfty) = fun u => -flux Cinfty (reflectedSphere u) :=
    funext (reflected_flux Cinfty)
  have hfPull : Integrable (flux (pull Cinfty)) σ := by
    rw [hPull]
    exact (sphereReflection_preserving.integrable_comp_of_integrable hfInfty).neg
  have hPullIntegral : (∫ u : S, flux (pull Cinfty) u ∂σ) = -(∫ u : S, flux Cinfty u ∂σ) := by
    rw [hPull, integral_neg, sphereReflection_preserving.integral_comp' (flux Cinfty)]
  refine ⟨hdZero,hdInfty,hfZero,hfPull,?_⟩
  change (∫ x in D, exteriorDerivative Czero x ∂(volume : Measure E)) +
      (∫ x in D, exteriorDerivative Cinfty x ∂(volume : Measure E)) =
    ∫ u : Sphere, (boundaryFlux Czero u - boundaryFlux (reflectedForm Cinfty) u) ∂area
  change (∫ u : Sphere, boundaryFlux (reflectedForm Cinfty) u ∂area) =
    -(∫ u : Sphere, boundaryFlux Cinfty u ∂area) at hPullIntegral
  have hfReflected : Integrable (boundaryFlux (reflectedForm Cinfty)) area := hfPull
  rw [hEqZero,hEqInfty,integral_sub hfZero hfReflected,hPullIntegral,sub_neg_eq_add]

run_cmd recordBoundary "ORIGINAL_TWO_BALLS_COMMON_ORIENTED_BOUNDARY_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.TwoOriginalFourBallStokesIntegralsHaveTheirCommonOrientedEquator
