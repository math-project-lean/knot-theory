import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import KnotHolonomy.ProofExecution20261113.OriginalThinNormalAxisHasZeroRelativeTransgressionFlux
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

noncomputable section
open Set Filter MeasureTheory Function KnotHolonomy.ProofExecution20261113
open scoped BigOperators _root_.Topology ContDiff ENNReal
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalSphereRelativeStokesAcrossTheActualThinAxis

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B846:{stage}:NOT_PASS {stamp}"
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8a5ed22d4a8a_B846_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev X := S4StereographicMetric.E4
private abbrev Sphere := S4StereographicMetric.S4
private abbrev Form3 := X [⋀^Fin 3]→L[ℝ] ℂ
private abbrev b := S4StereographicMetric.basis
private abbrev σ := S4StereographicMetric.sphereMap
private abbrev weight := S4StereographicMetric.conformalDensity
private abbrev τ := S4StereographicTransitionPositive.transition
private abbrev μ : Measure Sphere := S4RoundVolume.roundVolume
private abbrev ν : Measure X := volume
private def normal (x : X) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def offAxis : Set X := {x : X | normal x ≠ 0}
private def coord (i : Fin 4) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i
private def coeff (T : Form3) : Fin 4 → ℂ :=
  ![T ![b 1,b 2,b 3], -T ![b 0,b 2,b 3], T ![b 0,b 1,b 3], -T ![b 0,b 1,b 2]]

private theorem normal_continuous : Continuous normal := by
  have h (i : Fin 4) : Continuous (fun x : X => x i) := (coord i).continuous
  unfold normal
  fun_prop

private theorem open_offAxis : IsOpen offAxis := isOpen_ne_fun normal_continuous continuous_const

private theorem offAxis_nonzero {x : X} (hx : x ∈ offAxis) : x ≠ 0 := by
  intro h
  subst x
  simp [offAxis, normal] at hx

private theorem ae_offAxis : ∀ᵐ x ∂ν, x ∈ offAxis := by
  let L := (coord 3).toLinearMap
  have hNe : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hmem : b 3 ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    have hz : L (b 3) = 0 := LinearMap.mem_ker.mp hmem
    have hu : L (b 3) = 1 := by
      change (b 3) 3 = 1
      simp [S4StereographicMetric.basis]
    exact one_ne_zero (hu.symm.trans hz)
  have hsub : offAxisᶜ ⊆ (LinearMap.ker L : Set X) := by
    intro x hx
    have h0 : normal x = 0 := not_not.mp hx
    apply LinearMap.mem_ker.mpr
    change x 3 = 0
    simpa [normal] using congrArg Complex.im h0
  change ν offAxisᶜ = 0
  exact measure_mono_null hsub (Measure.addHaar_submodule ν _ hNe)

private theorem offAxis_ae_univ : offAxis =ᵐ[ν] (univ : Set X) := by
  filter_upwards [ae_offAxis] with x hx
  simp [hx]

private def sphereFirst (p : Sphere) : ℝ := (p : S4StereographicMetric.E5) 0
private def sphereCut (c : Bool) (p : Sphere) : ℝ :=
  if c then 1 - Real.smoothTransition (sphereFirst p + 1 / 2) else
    Real.smoothTransition (sphereFirst p + 1 / 2)
private def cut (c : Bool) (x : X) : ℝ := sphereCut c (σ c x)

private theorem sphere_cut_sum (p : Sphere) : sphereCut false p + sphereCut true p = 1 := by
  simp [sphereCut]

private theorem sphere_cut_continuous (c : Bool) : Continuous (sphereCut c) := by
  have h₀ : Continuous sphereFirst :=
    ((PiLp.proj 2 (fun _ : Fin 5 => ℝ) 0 : S4StereographicMetric.E5 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
  have h : Continuous (fun p : Sphere => Real.smoothTransition (sphereFirst p + 1 / 2)) :=
    Real.smoothTransition.continuous.comp (h₀.add continuous_const)
  cases c
  · exact h
  · exact continuous_const.sub h

private theorem sphere_cut_norm_le (c : Bool) (p : Sphere) : ‖sphereCut c p‖ ≤ 1 := by
  have h₀ := Real.smoothTransition.nonneg (sphereFirst p + 1 / 2)
  have h₁ := Real.smoothTransition.le_one (sphereFirst p + 1 / 2)
  cases c
  · simpa only [sphereCut, Bool.false_eq_true, ite_false, Real.norm_of_nonneg h₀] using h₁
  · change ‖1 - Real.smoothTransition (sphereFirst p + 1 / 2)‖ ≤ 1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
    linarith

private theorem first_formula_zero (x : X) :
    sphereFirst (σ false x) = (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := rfl

private theorem first_formula_infty (x : X) :
    sphereFirst (σ true x) = (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) := rfl

private theorem cut_smooth (c : Bool) : ContDiff ℝ ∞ (cut c) := by
  have hf : ContDiff ℝ ∞ (fun x : X => sphereFirst (σ c x)) := by
    have hn : ContDiff ℝ ∞ (fun x : X => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    have hd : ContDiff ℝ ∞ (fun x : X => 1 + ‖x‖ ^ 2) := contDiff_const.add hn
    have hpos (x : X) : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
    cases c
    · simp only [first_formula_zero]
      exact (contDiff_const.sub hn).div hd hpos
    · simp only [first_formula_infty]
      exact (hn.sub contDiff_const).div hd hpos
  have hc : ContDiff ℝ ∞ (fun x : X => Real.smoothTransition (sphereFirst (σ c x) + 1 / 2)) :=
    Real.smoothTransition.contDiff.comp (hf.add contDiff_const)
  cases c
  · exact hc
  · exact contDiff_const.sub hc

private theorem cut_outside (c : Bool) (x : X) (hx : 2 ≤ ‖x‖) : cut c x = 0 := by
  have hsq : 4 ≤ ‖x‖ ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (norm_nonneg x)]
  have hp : 0 < 1 + ‖x‖ ^ 2 := by positivity
  cases c
  · change Real.smoothTransition (sphereFirst (σ false x) + 1 / 2) = 0
    rw [first_formula_zero]
    apply Real.smoothTransition.zero_of_nonpos
    have h : (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) ≤ -(1 / 2) :=
      (div_le_iff₀ hp).2 (by linarith)
    linarith
  · change 1 - Real.smoothTransition (sphereFirst (σ true x) + 1 / 2) = 0
    rw [first_formula_infty, Real.smoothTransition.one_of_one_le]
    · exact sub_self 1
    · have h : (1 / 2 : ℝ) ≤ (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) :=
        (le_div_iff₀ hp).2 (by linarith)
      linarith

private abbrev K₂ : Set X := Metric.closedBall (0 : X) 2

private theorem cut_germ_outside (c : Bool) {x : X} (hx : x ∉ K₂) :
    cut c =ᶠ[𝓝 x] (fun _ => 0) := by
  have ht : 2 < ‖x‖ := by
    simp only [K₂, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx
  have hn : ContinuousAt (fun y : X => ‖y‖) x := continuous_norm.continuousAt
  filter_upwards [hn (Ioi_mem_nhds ht)] with y hy
  exact cut_outside c y (le_of_lt hy)

private theorem sigma_continuous (c : Bool) : Continuous (σ c) :=
  (S4StereographicMetric.sphereMap_smooth c ∞).continuous

private abbrev weighted : Measure X := ν.withDensity S4RoundVolume.density

private theorem lintegral_weighted (c : Bool) (g : Sphere → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, g p ∂μ) = ∫⁻ x, g (σ c x) ∂weighted := by
  have hcomp : Measurable (fun x => g (σ c x)) := hg.comp (sigma_continuous c).measurable
  have h := MeasureTheory.lintegral_withDensity_eq_lintegral_mul ν
    S4RoundVolume.density_measurable hcomp
  rw [h]
  calc
    _ = ∫⁻ x, g (σ c x) * S4RoundVolume.density x ∂ν := by
      cases c
      · exact S4RoundVolume.roundVolume_lintegral_zero g hg
      · exact S4RoundVolume.roundVolume_lintegral_infinity g hg
    _ = _ := lintegral_congr fun _ => mul_comm _ _

private theorem round_inverse_push (c : Bool) : μ = Measure.map (σ c) weighted := by
  apply Measure.ext
  intro U hU
  let g : Sphere → ℝ≥0∞ := U.indicator 1
  have hg : Measurable g := measurable_const.indicator hU
  have h := lintegral_weighted c g hg
  rw [← MeasureTheory.lintegral_map hg (sigma_continuous c).measurable] at h
  simpa only [g, lintegral_indicator_one hU] using h

private theorem density_toReal (x : X) : (S4RoundVolume.density x).toReal = weight x := by
  rw [S4RoundVolume.density, ENNReal.toReal_ofReal (by positivity)]
  rfl

private theorem chart_cut_integral (c : Bool) (g : Sphere → ℂ) (hg : Integrable g μ) :
    Integrable (fun x : X => weight x • (cut c x • g (σ c x))) ν ∧
    (∫ p, sphereCut c p • g p ∂μ) = ∫ x, weight x • (cut c x • g (σ c x)) ∂ν := by
  let G : Sphere → ℂ := fun p => sphereCut c p • g p
  have hG : Integrable G μ :=
    hg.bdd_smul 1 (sphere_cut_continuous c).aestronglyMeasurable
      (Eventually.of_forall (sphere_cut_norm_le c))
  have he : μ = Measure.map (σ c) weighted := round_inverse_push c
  have hGI : Integrable G (Measure.map (σ c) weighted) := he ▸ hG
  have hs : AEMeasurable (σ c) weighted := (sigma_continuous c).measurable.aemeasurable
  have hGC : Integrable (G ∘ σ c) weighted :=
    (integrable_map_measure hGI.aestronglyMeasurable hs).1 hGI
  have hfinite : ∀ᵐ x ∂ν, S4RoundVolume.density x < (⊤ : ℝ≥0∞) :=
    Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  refine ⟨?_, ?_⟩
  · have hI := (integrable_withDensity_iff_integrable_smul₀'
        S4RoundVolume.density_measurable.aemeasurable hfinite).1 hGC
    simpa only [density_toReal, Function.comp_def, G, cut] using hI
  · change (∫ p, G p ∂μ) = _
    rw [he, integral_map hs hGI.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul S4RoundVolume.density_measurable hfinite]
    simp only [density_toReal, G, cut]

run_cmd recordBoundary "ACTUAL_SPHERE_CUTOFF_AND_TWO_ROUND_PUSHFORWARDS"

private theorem transition_mem {x : X} (hx : x ∈ offAxis) : τ x ∈ offAxis := by
  have hx₀ := offAxis_nonzero hx
  have hcoords : normal (τ x) = (((‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) * normal x := by
    change normal ((‖x‖ ^ 2)⁻¹ • RoundS4CyclicGeometry.reflectFirst x) = _
    unfold normal
    change (((((‖x‖ ^ 2)⁻¹ : ℝ) * x 2 : ℝ)) : ℂ) +
      (((((‖x‖ ^ 2)⁻¹ : ℝ) * x 3 : ℝ)) : ℂ) * Complex.I = _
    push_cast
    ring
  change normal (τ x) ≠ 0
  rw [hcoords]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hx₀)))) hx

private theorem transition_invol {x : X} (hx : x ∈ offAxis) : τ (τ x) = x :=
  (S4StereographicTransitionPositive.actual_chart_transition.2.2.2 x (offAxis_nonzero hx)).2.2.2

private theorem transition_inj : InjOn τ offAxis := by
  intro x hx y hy he
  exact (transition_invol hx).symm.trans ((congrArg τ he).trans (transition_invol hy))

private theorem transition_image : τ '' offAxis = offAxis := by
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact transition_mem hx
  · intro x hx
    exact ⟨τ x, transition_mem hx, transition_invol hx⟩

private theorem transition_same_point {x : X} (hx : x ∈ offAxis) : σ true (τ x) = σ false x := by
  obtain ⟨h₀, h₁, _, _⟩ := S4StereographicTransitionPositive.actual_chart_transition
  change S4StereographicMetric.sphereMap true (τ x) = S4StereographicMetric.sphereMap false x
  rw [← h₀, ← h₁]
  exact RoundS4CyclicGeometry.chart_overlap x (offAxis_nonzero hx)

private theorem cutoff_opposite_derivative {x : X} (hx : x ∈ offAxis) (v : X) :
    fderiv ℝ (cut false) x v = -(fderiv ℝ (cut true) (τ x) (fderiv ℝ τ x v)) := by
  have he : (fun y => cut false y + cut true (τ y)) =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [open_offAxis.mem_nhds hx] with y hy
    change sphereCut false (σ false y) + sphereCut true (σ true (τ y)) = 1
    rw [transition_same_point hy]
    exact sphere_cut_sum _
  have hd₀ : DifferentiableAt ℝ (cut false) x := (cut_smooth false).differentiable (by simp) x
  have hd₁ : DifferentiableAt ℝ (cut true) (τ x) := (cut_smooth true).differentiable (by simp) (τ x)
  have hτ := (S4StereographicTransitionPositive.transition_derivative_positive x (offAxis_nonzero hx)).1
  have hd := (hd₀.hasFDerivAt.add (hd₁.hasFDerivAt.comp x hτ)).fderiv
  have hz : fderiv ℝ (fun y => cut false y + cut true (τ y)) x = 0 := by
    rw [he.fderiv_eq]
    simp
  have hzero : (fderiv ℝ (cut false) x + (fderiv ℝ (cut true) (τ x)).comp (fderiv ℝ τ x)) = 0 :=
    hd.symm.trans hz
  have h := congrArg (fun L : X →L[ℝ] ℝ => L v) hzero
  change fderiv ℝ (cut false) x v + fderiv ℝ (cut true) (τ x) (fderiv ℝ τ x v) = 0 at h
  linarith

private def exteriorProduct (L : X →L[ℝ] ℝ) (T : Form3) : X [⋀^Fin 4]→ₗ[ℝ] ℂ :=
  AlternatingMap.alternatizeUncurryFin (L.toLinearMap.smulRight T.toAlternatingMap)

private theorem exteriorProduct_apply (L : X →L[ℝ] ℝ) (T : Form3) (v : Fin 4 → X) :
    exteriorProduct L T v = ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • (L (v i) • T (i.removeNth v)) :=
  AlternatingMap.alternatizeUncurryFin_apply _ _

private theorem exteriorProduct_basis (L : X →L[ℝ] ℝ) (T : Form3) :
    exteriorProduct L T b = ∑ i : Fin 4, L (b i) • coeff T i := by
  rw [exteriorProduct_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hb₀ : (0 : Fin 4).removeNth b = ![b 1,b 2,b 3] := by
    funext j; fin_cases j <;> rfl
  have hb₁ : (1 : Fin 4).removeNth b = ![b 0,b 2,b 3] := by
    funext j; fin_cases j <;> rfl
  have hb₂ : (2 : Fin 4).removeNth b = ![b 0,b 1,b 3] := by
    funext j; fin_cases j <;> rfl
  have hb₃ : (3 : Fin 4).removeNth b = ![b 0,b 1,b 2] := by
    funext j; fin_cases j <;> rfl
  fin_cases i <;> norm_num [coeff, hb₀, hb₁, hb₂, hb₃, smul_neg]

private theorem top_form_det (F : X [⋀^Fin 4]→ₗ[ℝ] ℂ) (D : X →L[ℝ] X) :
    F (fun i => D (b i)) = D.det • F b := by
  classical
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have he : (e : Fin 4 → X) = b := by
    funext i
    exact EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  have hf : F = e.det.smulRight (F e) := by
    refine e.ext_alternating fun i hi => ?_
    let s : Equiv.Perm (Fin 4) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change F (e ∘ s) = e.det (e ∘ s) • F e
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  have h (v : Fin 4 → X) : F v = e.det v • F e :=
    DFunLike.congr_fun hf v
  rw [← he, h (fun i => D (e i))]
  change (e.det (D.toLinearMap ∘ e)) • F e = _
  rw [e.det_comp, Module.Basis.det_self, mul_one]

private theorem transition_det_positive {x : X} (hx : x ∈ offAxis) : 0 < (fderiv ℝ τ x).det := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let D := fderiv ℝ τ x
  have h := S4StereographicTransitionPositive.transition_derivative_positive x (offAxis_nonzero hx)
  have he (j : Fin 4) : e j = b j := EuclideanSpace.basisFun_apply (Fin 4) ℝ j
  have hm : LinearMap.toMatrix e e D.toLinearMap = S4StereographicTransitionPositive.jacobian x := by
    ext i j
    rw [LinearMap.toMatrix_apply, h.2.2.1 i j, he j]
    exact EuclideanSpace.basisFun_repr (Fin 4) ℝ (D (b j)) i
  change 0 < D.toLinearMap.det
  rw [← LinearMap.det_toMatrix e, hm]
  exact h.2.2.2.2

private def crossTerm (T : Bool → X → Form3) (c : Bool) (x : X) : ℂ :=
  ∑ i : Fin 4, fderiv ℝ (cut c) x (b i) • coeff (T c x) i

private theorem cross_transition (T : Bool → X → Form3)
    (hT : ∀ x ∈ offAxis, ∀ v : Fin 3 → X, T false x v =
      T true (τ x) (fun i => fderiv ℝ τ x (v i)))
    {x : X} (hx : x ∈ offAxis) :
    crossTerm T false x = -(|(fderiv ℝ τ x).det| • crossTerm T true (τ x)) := by
  let D := fderiv ℝ τ x
  let L₀ := fderiv ℝ (cut false) x
  let L₁ := fderiv ℝ (cut true) (τ x)
  have h : exteriorProduct L₀ (T false x) b =
      -exteriorProduct L₁ (T true (τ x)) (fun i => D (b i)) := by
    rw [exteriorProduct_apply, exteriorProduct_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hc : L₀ (b i) = -L₁ (D (b i)) := cutoff_opposite_derivative hx _
    rw [hc, hT x hx, neg_smul, smul_neg]
    rfl
  rw [top_form_det, exteriorProduct_basis, exteriorProduct_basis] at h
  change crossTerm T false x = -(D.det • crossTerm T true (τ x)) at h
  rw [abs_of_pos (transition_det_positive hx)]
  exact h

private theorem cross_integrals_cancel (T : Bool → X → Form3)
    (hT : ∀ x ∈ offAxis, ∀ v : Fin 3 → X, T false x v =
      T true (τ x) (fun i => fderiv ℝ τ x (v i))) :
    (∫ x, crossTerm T false x ∂ν) = -(∫ x, crossTerm T true x ∂ν) := by
  have hJ : (∫ x in offAxis, crossTerm T true x ∂ν) =
      ∫ x in offAxis, |(fderiv ℝ τ x).det| • crossTerm T true (τ x) ∂ν := by
    have h := integral_image_eq_integral_abs_det_fderiv_smul ν open_offAxis.measurableSet
      (fun x hx => ((S4StereographicTransitionPositive.transition_derivative_positive x
        (offAxis_nonzero hx)).1).hasFDerivWithinAt)
      transition_inj (crossTerm T true)
    rw [transition_image] at h
    exact h
  have hEq : (∫ x in offAxis, crossTerm T false x ∂ν) =
      ∫ x in offAxis, -(|(fderiv ℝ τ x).det| • crossTerm T true (τ x)) ∂ν :=
    setIntegral_congr_fun open_offAxis.measurableSet (fun _ hx => cross_transition T hT hx)
  rw [integral_neg, ← hJ] at hEq
  rw [setIntegral_congr_set offAxis_ae_univ, setIntegral_congr_set offAxis_ae_univ,
    setIntegral_univ, setIntegral_univ] at hEq
  exact hEq

run_cmd recordBoundary "ACTUAL_POSITIVE_TRANSITION_CANCELS_EXTERIOR_CROSS_TERMS"

private theorem continuous_coefficient (T : X → Form3) (i : Fin 4)
    (hs : ContDiffOn ℝ ∞ (fun x => coeff (T x) i) offAxis)
    (hb : ∀ R > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : X) R,
      ‖coeff (T x) i‖ ≤ C * ‖normal x‖) :
    Continuous (fun x => coeff (T x) i) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ offAxis
  · exact hs.continuousOn.continuousAt (open_offAxis.mem_nhds hx)
  · have hz : normal x = 0 := not_not.mp hx
    let R := ‖x‖ + 1
    have hxball : x ∈ Metric.ball (0 : X) R := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [R]
      linarith
    obtain ⟨C, _, hC⟩ := hb R (by dsimp [R]; positivity)
    have hVal : coeff (T x) i = 0 := by
      apply norm_le_zero_iff.mp
      simpa [hz] using hC x (Metric.ball_subset_closedBall hxball)
    change Tendsto (fun y => coeff (T y) i) (𝓝 x) (𝓝 (coeff (T x) i))
    rw [hVal]
    apply squeeze_zero_norm'
    · filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with y hy
      exact hC y (Metric.ball_subset_closedBall hy)
    · have h : ContinuousAt (fun y => C * ‖normal y‖) x :=
        continuousAt_const.mul normal_continuous.continuousAt.norm
      simpa [hz] using h.tendsto

private theorem cut_derivative_zero_outside (c : Bool) {x : X} (hx : x ∉ K₂) :
    fderiv ℝ (cut c) x = 0 := by
  rw [(cut_germ_outside c hx).fderiv_eq]
  simp

private theorem cross_integrable (T : Bool → X → Form3) (c : Bool)
    (hT : ∀ i : Fin 4, Continuous (fun x => coeff (T c x) i)) :
    Integrable (crossTerm T c) ν := by
  have hc : Continuous (crossTerm T c) := by
    unfold crossTerm
    apply continuous_finsetSum
    intro i _
    have hD : Continuous (fun x => fderiv ℝ (cut c) x (b i)) :=
      ((cut_smooth c).continuous_fderiv (by simp)).clm_apply continuous_const
    exact hD.smul (hT i)
  apply hc.integrable_of_hasCompactSupport
  apply (isCompact_closedBall (0 : X) 2).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hn
  apply hx
  simp only [crossTerm, cut_derivative_zero_outside c hn, zero_apply, zero_smul,
    Finset.sum_const_zero]

private def cutCoefficient (T : Bool → X → Form3) (c : Bool) (i : Fin 4) (x : X) : ℂ :=
  cut c x • coeff (T c x) i

private def localDensity (g : Sphere → ℂ) (c : Bool) (x : X) : ℂ :=
  weight x • (cut c x • g (σ c x))

private theorem cutoff_derivative_sum (T : Bool → X → Form3) (g : Sphere → ℂ) (c : Bool)
    (hT : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun x => coeff (T c x) i) offAxis)
    (hD : ∀ x ∈ offAxis,
      (∑ i : Fin 4, fderiv ℝ (fun y => coeff (T c y) i) x (b i)) = weight x • g (σ c x))
    (x : X) (hx : x ∈ offAxis) :
    localDensity g c x + crossTerm T c x = ∑ i : Fin 4, fderiv ℝ (cutCoefficient T c i) x (b i) := by
  have hi (i : Fin 4) :
      fderiv ℝ (cutCoefficient T c i) x (b i) =
        cut c x • fderiv ℝ (fun y => coeff (T c y) i) x (b i) +
          fderiv ℝ (cut c) x (b i) • coeff (T c x) i := by
    have ha : DifferentiableAt ℝ (cut c) x := (cut_smooth c).differentiable (by simp) x
    have hb : DifferentiableAt ℝ (fun y => coeff (T c y) i) x :=
      ((hT i).differentiableOn (by simp) x hx).differentiableAt (open_offAxis.mem_nhds hx)
    have hp := (ha.hasFDerivAt.smul hb.hasFDerivAt).fderiv
    exact congrArg (fun L : X →L[ℝ] ℂ => L (b i)) hp
  simp only [hi, Finset.sum_add_distrib, ← Finset.smul_sum, hD x hx, localDensity, crossTerm]
  rw [smul_comm (weight x) (cut c x)]

private theorem cut_growth (T : Bool → X → Form3) (c : Bool) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ (i : Fin 4) x, x ∈ K₂ → ‖coeff (T c x) i‖ ≤ C * ‖normal x‖) :
    ∀ (i : Fin 4) x, ‖cutCoefficient T c i x‖ ≤ C * ‖normal x‖ := by
  intro i x
  by_cases hx : x ∈ K₂
  · unfold cutCoefficient
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sphere_cut_norm_le c (σ c x))).trans (hT i x hx)
  · have h0 := cut_outside c x (by
      have hn : 2 < ‖x‖ := by
        simpa only [K₂, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      exact hn.le)
    simp only [cutCoefficient, h0, zero_smul, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)

private theorem local_stokes (T : Bool → X → Form3) (g : Sphere → ℂ) (c : Bool)
    (hT : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun x => coeff (T c x) i) offAxis)
    (hB : ∃ C ≥ (0 : ℝ), ∀ (i : Fin 4) x, x ∈ K₂ → ‖coeff (T c x) i‖ ≤ C * ‖normal x‖)
    (hD : ∀ x ∈ offAxis,
      (∑ i : Fin 4, fderiv ℝ (fun y => coeff (T c y) i) x (b i)) = weight x • g (σ c x))
    (hi : Integrable (localDensity g c) ν) (he : Integrable (crossTerm T c) ν) :
    (∫ x, localDensity g c x ∂ν) + (∫ x, crossTerm T c x ∂ν) = 0 := by
  have hp (i : Fin 4) :
      ContDiffOn ℝ ∞ (cutCoefficient T c i) offAxis ∧ support (cutCoefficient T c i) ⊆ K₂ := by
    refine ⟨(cut_smooth c).contDiffOn.smul (hT i), ?_⟩
    intro x hx
    by_contra hn
    apply hx
    have hn' : 2 < ‖x‖ := by
      simpa only [K₂, Metric.mem_closedBall, dist_zero_right, not_le] using hn
    simp only [cutCoefficient, cut_outside c x hn'.le, zero_smul]
  obtain ⟨C, hC, hB'⟩ := hB
  let G : X → ℂ := fun x => localDensity g c x + crossTerm T c x
  have hG : Integrable G ν := hi.add he
  have hSum x (hx : x ∈ offAxis) :
      G x = ∑ i : Fin 4, fderiv ℝ (cutCoefficient T c i) x (b i) :=
    cutoff_derivative_sum T g c hT hD x hx
  have h := OriginalThinNormalAxisHasZeroRelativeTransgressionFlux.the_original_thin_normal_axis_has_zero_relative_transgression_flux
    K₂ (cutCoefficient T c) G (isCompact_closedBall (0 : X) 2)
    hp ⟨C, hC, cut_growth T c hC hB'⟩ hG hSum
  have hI : (∫ x, G x ∂ν) = 0 := h.2.2
  rw [← integral_add hi he]
  exact hI

run_cmd recordBoundary "ACTUAL_B841_TWO_CHART_CUTOFF_STOKES"

theorem the_original_sphere_relative_stokes_holds_across_the_actual_thin_axis :
let E4 := S4StereographicMetric.E4;
let S := S4StereographicMetric.S4;
letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let b := S4StereographicMetric.basis;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let O := {x : E4 | z4 x ≠ 0};
let J := S4StereographicTransitionPositive.transition;
let weight := S4StereographicMetric.conformalDensity;
let coeff := fun (T : E4 [⋀^Fin 3]→L[ℝ] ℂ) =>
  (![T ![b 1,b 2,b 3],-T ![b 0,b 2,b 3],T ![b 0,b 1,b 3],-T ![b 0,b 1,b 2]] :
    Fin 4 → ℂ);
∀ (T : Bool → E4 → E4 [⋀^Fin 3]→L[ℝ] ℂ) (density : S → ℂ),
  Integrable density μ →
  (∀ (c : Bool) (i : Fin 4), ContDiffOn ℝ ∞ (fun x => coeff (T c x) i) O) →
  (∀ (c : Bool) (R : ℝ), 0 < R → ∃ C ≥ (0 : ℝ), ∀ (i : Fin 4) x,
    x ∈ Metric.closedBall (0 : E4) R → ‖coeff (T c x) i‖ ≤ C * ‖z4 x‖) →
  (∀ x ∈ O, ∀ v : Fin 3 → E4, T false x v =
    T true (J x) (fun i => fderiv ℝ J x (v i))) →
  (∀ (c : Bool) x, x ∈ O →
    (∑ i : Fin 4, fderiv ℝ (fun y => coeff (T c y) i) x (b i)) =
      weight x • density (S4StereographicMetric.sphereMap c x)) →
  (∫ p, density p ∂μ) = 0
:= by
  intro E4 S μ b z4 O J weight coeff T density hInt hT hB hJ hDiv
  change (∫ p, density p ∂(S4RoundVolume.roundVolume : Measure Sphere)) = 0
  have hIntC (c : Bool) : Integrable (fun p : Sphere => sphereCut c p • density p) μ :=
    hInt.bdd_smul 1 (sphere_cut_continuous c).aestronglyMeasurable
      (Eventually.of_forall (sphere_cut_norm_le c))
  have hE (c : Bool) : Integrable (crossTerm T c) ν := by
    apply cross_integrable
    intro i
    apply continuous_coefficient (T c) i (hT c i)
    intro R hR
    obtain ⟨C, hC, hb⟩ := hB c R hR
    exact ⟨C, hC, hb i⟩
  have hL (c : Bool) :
      (∫ p, sphereCut c p • density p ∂μ) + (∫ x, crossTerm T c x ∂ν) = 0 := by
    obtain ⟨hI, hEq⟩ := chart_cut_integral c density hInt
    rw [hEq]
    exact local_stokes T density c (hT c) (hB c 2 (by norm_num)) (hDiv c) hI (hE c)
  have hCancel := cross_integrals_cancel T hJ
  have hSum : (∫ p, sphereCut false p • density p ∂μ) + (∫ p, sphereCut true p • density p ∂μ) = 0 := by
    have hl₀ := hL false
    have hl₁ := hL true
    rw [hCancel] at hl₀
    linear_combination hl₀ + hl₁
  rw [← integral_add (hIntC false) (hIntC true)] at hSum
  calc
    _ = ∫ p, sphereCut false p • density p + sphereCut true p • density p ∂μ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [← add_smul, sphere_cut_sum, one_smul]
    _ = _ := hSum

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalSphereRelativeStokesAcrossTheActualThinAxis
