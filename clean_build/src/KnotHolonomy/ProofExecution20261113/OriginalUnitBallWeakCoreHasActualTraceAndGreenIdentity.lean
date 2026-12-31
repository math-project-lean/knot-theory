import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.PiL2
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualOutwardFluxAndTraceBound

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10500000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakCoreHasActualTraceAndGreenIdentity

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B951:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B947_AND_PINNED_HILBERT_MEASURES"

open scoped InnerProductSpace

private abbrev X := S4StereographicMetric.E4
private abbrev B := Metric.ball (0 : X) 1
private abbrev K := Metric.closedBall (0 : X) 1
private abbrev S := ↥(Metric.sphere (0 : X) 1)
private abbrev μ : Measure X := (volume : Measure X).restrict B
private abbrev σ : Measure S := (volume : Measure X).toSphere
private abbrev b := S4StereographicMetric.basis
private abbrev F := Lp ℝ 2 μ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev M := Lp ℝ 2 σ
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ f x (b i)
private abbrev normal (u : X → ℝ) (θ : S) := fderiv ℝ u (θ : X) (θ : X)
private def lap (u : X → ℝ) (x : X) : ℝ :=
  ∑ i : Fin 4, fderiv ℝ (d u i) x (b i)

private def Rep (a : A) (f : X → ℝ) : Prop :=
  ((a 0 : F) : X → ℝ) =ᵐ[μ] f ∧
  ∀ i : Fin 4, ((a i.succ : F) : X → ℝ) =ᵐ[μ] d f i

private def Smooth : Set A := {a | ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧ Rep a f}

private def Test : Submodule ℝ (X → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : X => (0 : ℝ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  smul_mem' := by
    intro c f hf
    exact (show ContDiff ℝ ∞ f from hf).const_smul c

private theorem testSmooth (f : Test) : ContDiff ℝ ∞ (f : X → ℝ) :=
  f.property

private theorem sphere_mem_ball (θ : S) : (θ : X) ∈ K := by
  exact Metric.sphere_subset_closedBall θ.property

private theorem sphere_continuous {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : ContinuousOn f K) : Continuous (fun θ : S => f (θ : X)) :=
  continuousOn_univ.mp (hf.comp continuous_subtype_val.continuousOn
    (fun θ _ => sphere_mem_ball θ))

private theorem sphere_memLp {f : S → ℝ} (hf : Continuous f) : MemLp f 2 σ := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : X) 1)
  exact hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem ball_memLp {f : X → ℝ} (hf : ContinuousOn f K) : MemLp f 2 μ := by
  let _ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn hf
  apply (memLp_const C).mono' ((hf.mono Metric.ball_subset_closedBall).aestronglyMeasurable
    Metric.isOpen_ball.measurableSet)
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

private theorem d_cont {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    Continuous (d f i) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private def smoothJet (f : Test) : A :=
  WithLp.toLp 2 (Fin.cases
    ((ball_memLp (testSmooth f).continuous.continuousOn).toLp (f : X → ℝ))
    (fun i => (ball_memLp (d_cont (testSmooth f) i).continuousOn).toLp (d (f : X → ℝ) i)))

private theorem smoothJet_rep (f : Test) : Rep (smoothJet f) (f : X → ℝ) := by
  constructor
  · exact (ball_memLp (testSmooth f).continuous.continuousOn).coeFn_toLp
  · intro i
    exact (ball_memLp (d_cont (testSmooth f) i).continuousOn).coeFn_toLp

private theorem rep_unique {a c : A} {f : X → ℝ} (ha : Rep a f) (hc : Rep c f) : a = c := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ha.1.trans hc.1.symm
  · exact (ha.2 j).trans (hc.2 j).symm

private theorem rep_add {a c : A} {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : Rep a f) (hc : Rep c g) : Rep (a + c) (fun x => f x + g x) := by
  constructor
  · filter_upwards [Lp.coeFn_add (a 0) (c 0), ha.1, hc.1] with x h h₁ h₂
    change ((a 0 + c 0 : F) : X → ℝ) x = _
    change ((a 0 + c 0 : F) : X → ℝ) x = (a 0 : F) x + (c 0 : F) x at h
    exact h.trans (congrArg₂ (· + ·) h₁ h₂)
  · intro i
    filter_upwards [Lp.coeFn_add (a i.succ) (c i.succ), ha.2 i, hc.2 i] with x h h₁ h₂
    change ((a i.succ + c i.succ : F) : X → ℝ) x = _
    change ((a i.succ + c i.succ : F) : X → ℝ) x = (a i.succ : F) x + (c i.succ : F) x at h
    rw [h, h₁, h₂]
    unfold d
    rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x), add_apply]

private theorem rep_smul {a : A} {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (ha : Rep a f)
    (c : ℝ) : Rep (c • a) (fun x => c • f x) := by
  constructor
  · filter_upwards [Lp.coeFn_smul c (a 0), ha.1] with x h h₁
    change ((c • a 0 : F) : X → ℝ) x = _
    change ((c • a 0 : F) : X → ℝ) x = c • (a 0 : F) x at h
    exact h.trans (congrArg (c • ·) h₁)
  · intro i
    filter_upwards [Lp.coeFn_smul c (a i.succ), ha.2 i] with x h h₁
    change ((c • a i.succ : F) : X → ℝ) x = _
    change ((c • a i.succ : F) : X → ℝ) x = c • (a i.succ : F) x at h
    rw [h, h₁]
    unfold d
    rw [fderiv_fun_const_smul (hf.differentiable (by simp) x) c, smul_apply]

private def jetMap : Test →ₗ[ℝ] A where
  toFun := smoothJet
  map_add' f g := rep_unique (smoothJet_rep (f+g))
    (rep_add (testSmooth f) (testSmooth g) (smoothJet_rep f) (smoothJet_rep g))
  map_smul' c f := rep_unique (smoothJet_rep (c • f))
    (rep_smul (testSmooth f) (smoothJet_rep f) c)

private theorem jet_range : Set.range jetMap = Smooth := by
  ext a
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(f : X → ℝ), testSmooth f, smoothJet_rep f⟩
  · rintro ⟨f,hf,hr⟩
    exact ⟨⟨f,hf⟩, rep_unique (smoothJet_rep ⟨f,hf⟩) hr⟩

private def denseJet (H : Submodule ℝ A) (hH : (H : Set A) = closure Smooth) : Test →ₗ[ℝ] H :=
  jetMap.codRestrict H (fun f => by
    change jetMap f ∈ (H : Set A)
    rw [hH]
    exact subset_closure ⟨(f : X → ℝ), testSmooth f, smoothJet_rep f⟩)

private theorem dense_jet_range (H : Submodule ℝ A) (hH : (H : Set A) = closure Smooth) :
    DenseRange (denseJet H hH) := by
  intro v
  apply closure_subtype.mpr
  have hImg : ((↑) : H → A) '' Set.range (denseJet H hH) = Set.range jetMap := by
    rw [← range_comp]
    rfl
  rw [hImg, jet_range, ← hH]
  exact v.property

private def sphereValue (f : Test) : M :=
  (sphere_memLp (sphere_continuous (testSmooth f).continuous.continuousOn)).toLp
    (fun θ : S => (f : X → ℝ) (θ : X))

private theorem sphereValue_read (f : Test) :
    ((sphereValue f : M) : S → ℝ) =ᵐ[σ] (fun θ : S => (f : X → ℝ) (θ : X)) :=
  MemLp.coeFn_toLp _

private def sphereValueMap : Test →ₗ[ℝ] M where
  toFun := sphereValue
  map_add' f g := by
    apply Lp.ext
    filter_upwards [sphereValue_read (f+g), sphereValue_read f, sphereValue_read g,
      Lp.coeFn_add (sphereValue f) (sphereValue g)] with θ hfg hf hg hsum
    change sphereValue (f+g) θ = (sphereValue f + sphereValue g : M) θ
    rw [show (sphereValue f + sphereValue g : M) θ = sphereValue f θ + sphereValue g θ from hsum]
    rw [hf, hg]
    exact hfg
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [sphereValue_read (c • f), sphereValue_read f,
      Lp.coeFn_smul c (sphereValue f)] with θ hcf hf hsmul
    change sphereValue (c • f) θ = (c • sphereValue f : M) θ
    rw [show (c • sphereValue f : M) θ = c • sphereValue f θ from hsmul, hf]
    exact hcf

private theorem lp_norm_sq {Y : Type*} [MeasurableSpace Y] {η : Measure Y} (f : Lp ℝ 2 η) :
    ‖f‖ ^ 2 = ∫ x, (f x)^2 ∂η := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change f x * f x = (f x)^2
    rw [pow_two]

private theorem jet_norm_sq {a : A} {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (ha : Rep a f) :
    ‖a‖ ^ 2 = ∫ x, f x ^ 2 + ∑ i : Fin 4, (d f i x)^2 ∂μ := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  have h0 : ‖a 0‖ ^ 2 = ∫ x, (f x)^2 ∂μ := by
    rw [lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [ha.1] with x hx
    rw [hx]
  have hi (i : Fin 4) : ‖a i.succ‖ ^ 2 = ∫ x, (d f i x)^2 ∂μ := by
    rw [lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [ha.2 i] with x hx
    rw [hx]
  rw [h0]
  simp_rw [hi]
  have hInt (i : Fin 4) : Integrable (fun x => (d f i x)^2) μ :=
    (ball_memLp (d_cont hf i).continuousOn).integrable_sq
  symm
  rw [integral_add (ball_memLp hf.continuous.continuousOn).integrable_sq (integrable_finsetSum _ (fun i _ => hInt i))]
  rw [integral_finsetSum _ (fun i _ => hInt i)]

private theorem trace_core_sq (f : Test) : ‖sphereValueMap f‖ ^ 2 ≤ 32 * ‖jetMap f‖ ^ 2 := by
  change ‖sphereValue f‖ ^ 2 ≤ 32 * ‖smoothJet f‖ ^ 2
  rw [lp_norm_sq, jet_norm_sq (testSmooth f) (smoothJet_rep f)]
  have hRead : (∫ θ, (sphereValue f θ)^2 ∂σ) = ∫ θ : S, (f : X → ℝ) (θ : X) ^ 2 ∂σ := by
    apply integral_congr_ae
    filter_upwards [sphereValue_read f] with θ hθ
    rw [hθ]
  rw [hRead]
  exact ((OriginalUnitBallHasItsActualOutwardFluxAndTraceBound.the_actual_unit_ball_flux_and_L2_trace_use_the_same_sphere_measure.2.2.2)
    univ isOpen_univ (subset_univ K)).2 (f : X → ℝ)
      ((testSmooth f).of_le (by simp)).contDiffOn |>.2.2

private theorem trace_core_bound (H : Submodule ℝ A) (hH : (H : Set A) = closure Smooth) (f : Test) :
    ‖sphereValueMap f‖ ≤ Real.sqrt 32 * ‖denseJet H hH f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)]
  exact trace_core_sq f

private def trace (H : Submodule ℝ A) (hH : (H : Set A) = closure Smooth) : H →L[ℝ] M :=
  sphereValueMap.extendOfNorm (denseJet H hH)

private theorem trace_sq (H : Submodule ℝ A) (hH : (H : Set A) = closure Smooth) (v : H) :
    ‖trace H hH v‖ ^ 2 ≤ 32 * ‖v‖ ^ 2 := by
  have h := LinearMap.norm_extendOfNorm_apply_le (dense_jet_range H hH) (Real.sqrt 32)
    (trace_core_bound H hH) v
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)] at hsq
  exact hsq

private theorem trace_read (H : Submodule ℝ A) (hH : (H : Set A) = closure Smooth) (v : H)
    (f : X → ℝ) (hf : ContDiff ℝ ∞ f) (hr : Rep v.val f) :
    ((trace H hH v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : X)) := by
  let g : Test := ⟨f,hf⟩
  have hv : denseJet H hH g = v :=
    Subtype.ext (rep_unique (smoothJet_rep g) hr)
  rw [← hv, trace, LinearMap.extendOfNorm_eq (dense_jet_range H hH) ⟨Real.sqrt 32, trace_core_bound H hH⟩]
  exact sphereValue_read g

private theorem d_smooth_on {U : Set X} {u : X → ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (i : Fin 4) : ContDiffOn ℝ 1 (d u i) U :=
  (hu.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const

private theorem normal_cont {U : Set X} {u : X → ℝ} (hU : IsOpen U)
    (hK : K ⊆ U) (hu : ContDiffOn ℝ 2 u U) : Continuous (normal u) :=
  (sphere_continuous ((hu.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hK)).clm_apply
    continuous_subtype_val

private theorem lap_cont_on {U : Set X} {u : X → ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) : ContinuousOn (lap u) U := by
  unfold lap
  exact continuousOn_finsetSum _ fun i _ =>
    ((d_smooth_on hU hu i).continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply
      continuousOn_const

private theorem inner_basis (i j : Fin 4) : inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
  have ho := (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal
  simpa only [EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
    (orthonormal_iff_ite.mp ho i j)

private theorem normal_expansion (u : X → ℝ) (θ : S) :
    ∑ i : Fin 4, inner ℝ (b i) (θ : X) * d u i (θ : X) = normal u θ := by
  let q := EuclideanSpace.basisFun (Fin 4) ℝ
  have hQ : ∑ i : Fin 4, inner ℝ (b i) (θ : X) • b i = (θ : X) := by
    simpa only [q, EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
      q.sum_repr' (θ : X)
  have h := congrArg (fun z : X => fderiv ℝ u (θ : X) z) hQ
  simpa only [map_sum, map_smul, smul_eq_mul, d, normal] using h

private theorem classical_green {U : Set X} {u f : X → ℝ} (hU : IsOpen U)
    (hK : K ⊆ U) (hu : ContDiffOn ℝ 2 u U) (hf : ContDiff ℝ ∞ f) :
    (∑ i : Fin 4, ∫ x, d u i x * d f i x ∂μ) =
      (∫ θ : S, normal u θ * f (θ : X) ∂σ) - (∫ x, lap u x * f x ∂μ) := by
  let g (i : Fin 4) (x : X) := f x * d u i x
  let W (x : X) := ∑ i : Fin 4, g i x • b i
  have hg (i : Fin 4) : ContDiffOn ℝ 1 (g i) U :=
    ((hf.of_le (by simp)).contDiffOn).mul (d_smooth_on hU hu i)
  have hW : ContDiffOn ℝ 1 W U :=
    ContDiffOn.sum fun i _ => (hg i).smul contDiffOn_const
  have hDiv (x : X) (hx : x ∈ U) :
      (∑ j : Fin 4, inner ℝ (fderiv ℝ W x (b j)) (b j)) =
        (lap u x * f x) + ∑ i : Fin 4, d u i x * d f i x := by
    have hDiffG (i : Fin 4) : DifferentiableAt ℝ (g i) x :=
      ((hg i x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hD : fderiv ℝ W x = ∑ i : Fin 4, (fderiv ℝ (g i) x).smulRight (b i) :=
      (HasFDerivAt.fun_sum (u := Finset.univ)
        (fun i _ => (hDiffG i).hasFDerivAt.smul_const (b i))).fderiv
    have hDiag (j : Fin 4) : inner ℝ (fderiv ℝ W x (b j)) (b j) = fderiv ℝ (g j) x (b j) := by
      rw [hD]
      simp only [sum_apply, sum_inner, ContinuousLinearMap.smulRight_apply,
        real_inner_smul_left, inner_basis, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']
    simp_rw [hDiag]
    rw [lap, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hDi : DifferentiableAt ℝ (d u i) x :=
      ((d_smooth_on hU hu i x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    change fderiv ℝ (fun z => f z * d u i z) x (b i) = _
    rw [fderiv_fun_mul (hf.differentiable (by simp) x) hDi]
    simp only [add_apply, smul_apply, smul_eq_mul, d]
    ring
  have hFlux (θ : S) : inner ℝ (W (θ : X)) (θ : X) = normal u θ * f (θ : X) := by
    rw [← normal_expansion u θ, Finset.sum_mul]
    simp only [W, sum_inner, real_inner_smul_left, g]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hGreen := ((OriginalUnitBallHasItsActualOutwardFluxAndTraceBound.the_actual_unit_ball_flux_and_L2_trace_use_the_same_sphere_measure.2.2.2)
    U hU hK).1 W hW |>.2.2
  have hDivInt :
      (∫ x, ∑ j : Fin 4, inner ℝ (fderiv ℝ W x (b j)) (b j) ∂μ) =
        ∫ x, lap u x * f x + ∑ i : Fin 4, d u i x * d f i x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hDiv x (hK (Metric.ball_subset_closedBall hx))
  have hGrad (i : Fin 4) : Integrable (fun x => d u i x * d f i x) μ :=
    (ball_memLp ((d_smooth_on hU hu i).continuousOn.mono hK)).integrable_mul
      (ball_memLp (d_cont hf i).continuousOn)
  have hLap : Integrable (fun x => lap u x * f x) μ :=
    (ball_memLp ((lap_cont_on hU hu).mono hK)).integrable_mul
      (ball_memLp hf.continuous.continuousOn)
  have hFluxInt :
      (∫ θ : S, inner ℝ (W (θ : X)) (θ : X) ∂σ) =
        ∫ θ : S, normal u θ * f (θ : X) ∂σ :=
    integral_congr_ae (Eventually.of_forall hFlux)
  change (∫ x, ∑ j : Fin 4, inner ℝ (fderiv ℝ W x (b j)) (b j) ∂μ) =
      ∫ θ : S, inner ℝ (W (θ : X)) (θ : X) ∂σ at hGreen
  rw [hDivInt, hFluxInt, integral_add hLap (integrable_finsetSum _ (fun i _ => hGrad i)),
    integral_finsetSum _ (fun i _ => hGrad i)] at hGreen
  linarith

private theorem integral_pair_ae {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω}
    {a b c : Ω → ℝ} (h : b =ᵐ[η] c) :
    (∫ x, a x * b x ∂η) = ∫ x, a x * c x ∂η :=
  integral_congr_ae (h.mono fun x hx => congrArg (a x * ·) hx)

private theorem lp_pairing {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω}
    {a : Ω → ℝ} (ha : MemLp a 2 η) (v : Lp ℝ 2 η) :
    innerSL ℝ (ha.toLp a) v = ∫ x, a x * v x ∂η := by
  change inner ℝ (ha.toLp a) v = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp] with x hx
  change v x * ha.toLp a x = a x * v x
  rw [hx, mul_comm]

private theorem pairing_continuous {Ω Y : Type*} [MeasurableSpace Ω] {η : Measure Ω}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : Ω → ℝ} (ha : MemLp a 2 η)
    (C : Y →L[ℝ] Lp ℝ 2 η) :
    Continuous (fun v : Y => ∫ x, a x * C v x ∂η) :=
  ((innerSL ℝ (ha.toLp a)).comp C).continuous.congr (lp_pairing ha <| C ·)

private theorem weak_green (H : Submodule ℝ A) (hH : (H : Set A) = closure Smooth)
    (U : Set X) (hU : IsOpen U) (hK : K ⊆ U) (u : X → ℝ) (hu : ContDiffOn ℝ 2 u U)
    (v : H) :
    Integrable (fun θ : S => normal u θ * trace H hH v θ) σ ∧
    Integrable (fun x => lap u x * (v.val 0 : F) x) μ ∧
    (∀ i : Fin 4, Integrable (fun x => d u i x * (v.val i.succ : F) x) μ) ∧
    (∑ i : Fin 4, ∫ x, d u i x * (v.val i.succ : F) x ∂μ) =
      (∫ θ : S, normal u θ * trace H hH v θ ∂σ) -
        (∫ x, lap u x * (v.val 0 : F) x ∂μ) := by
  have hN := sphere_memLp (normal_cont hU hK hu)
  have hL := ball_memLp ((lap_cont_on hU hu).mono hK)
  have hG (i : Fin 4) := ball_memLp ((d_smooth_on hU hu i).continuousOn.mono hK)
  refine ⟨hN.integrable_mul (Lp.memLp _), hL.integrable_mul (Lp.memLp _),
    fun i => (hG i).integrable_mul (Lp.memLp _), ?_⟩
  let C (i : Fin 5) : H →L[ℝ] F := (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 5 => F) i).comp H.subtypeL
  let grad (i : Fin 4) (z : H) := ∫ x, d u i x * C i.succ z x ∂μ
  let bd (z : H) := ∫ θ : S, normal u θ * trace H hH z θ ∂σ
  let bulk (z : H) := ∫ x, lap u x * C 0 z x ∂μ
  let lhs (z : H) := ∑ i : Fin 4, grad i z
  let rhs (z : H) := bd z - bulk z
  have hLeft : Continuous lhs :=
    continuous_finsetSum _ fun i _ => pairing_continuous (hG i) (C i.succ)
  have hRight : Continuous rhs :=
    (pairing_continuous hN (trace H hH)).sub (pairing_continuous hL (C 0))
  have hCore : lhs ∘ denseJet H hH = rhs ∘ denseJet H hH := by
    funext f
    let j := denseJet H hH f
    have hRep : Rep j.val (f : X → ℝ) := smoothJet_rep f
    have hTrace := trace_read H hH j (f : X → ℝ) (testSmooth f) hRep
    have hGrad i : grad i j = ∫ x, d u i x * d (f : X → ℝ) i x ∂μ :=
      integral_pair_ae (hRep.2 i)
    have hBd : bd j = ∫ θ : S, normal u θ * (f : X → ℝ) (θ : X) ∂σ :=
      integral_pair_ae hTrace
    have hBulk : bulk j = ∫ x, lap u x * (f : X → ℝ) x ∂μ :=
      integral_pair_ae hRep.1
    change lhs j = rhs j
    unfold lhs rhs
    simp_rw [hGrad, hBd, hBulk]
    exact classical_green hU hK hu (testSmooth f)
  exact congrFun ((dense_jet_range H hH).equalizer hLeft hRight hCore) v

run_cmd recordBoundary "SAME_SMOOTH_CORE_TRACE_AND_CLASSICAL_GREEN"

theorem the_same_unit_ball_H1_core_has_actual_trace_and_first_green_identity :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let b := S4StereographicMetric.basis;
  let F := Lp ℝ 2 μ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let K := Metric.closedBall (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let σ : Measure S := (volume : Measure E4).toSphere;
  let M := Lp ℝ 2 σ;
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  ∀ H : Submodule ℝ A, (H : Set A) = closure Smooth →
    ∃ trace : H →L[ℝ] M,
      (∀ v : H, ‖trace v‖ ^ 2 ≤ 32 * ‖v‖ ^ 2) ∧
      (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
        ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
        (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
        ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
      ∀ (U : Set E4), IsOpen U → K ⊆ U →
        ∀ (u : E4 → ℝ), ContDiffOn ℝ 2 u U →
          ∀ v : H,
            Integrable (fun θ : S => normal u θ * (trace v : M) θ) σ ∧
            Integrable (fun x : E4 => lap u x * (v.val 0 : F) x) μ ∧
            (∀ i : Fin 4, Integrable (fun x : E4 => d u i x * (v.val i.succ : F) x) μ) ∧
            (∑ i : Fin 4, ∫ x : E4, d u i x * (v.val i.succ : F) x ∂μ) =
              (∫ θ : S, normal u θ * (trace v : M) θ ∂σ) -
                (∫ x : E4, lap u x * (v.val 0 : F) x ∂μ) := by
  intro E4 B μ b F A d Smooth K S σ M normal lap H hH
  exact ⟨trace H hH, trace_sq H hH, fun v f hf h0 hd => trace_read H hH v f hf ⟨h0,hd⟩,
    weak_green H hH⟩

run_cmd recordBoundary "SAME_HILBERT_TRACE_AND_WEAK_GREEN"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakCoreHasActualTraceAndGreenIdentity
