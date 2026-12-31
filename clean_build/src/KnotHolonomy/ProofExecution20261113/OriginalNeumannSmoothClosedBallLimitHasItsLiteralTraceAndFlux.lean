import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakCoreHasActualTraceAndGreenIdentity

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNeumannSmoothClosedBallLimitHasItsLiteralTraceAndFlux

open scoped BigOperators InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1023:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B951_AND_SAME_SMOOTH_JET"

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

run_cmd recordBoundary "SAME_TRACE_DENSITY_AND_L2_LIMITS"

private abbrev dK (f : X → ℝ) (i : Fin 4) (x : X) := fderivWithin ℝ f K x (b i)
private abbrev normalK (u : X → ℝ) (θ : S) := fderivWithin ℝ u K (θ : X) (θ : X)
private def lapK (u : X → ℝ) (x : X) : ℝ :=
  ∑ i : Fin 4, fderivWithin ℝ (dK u i) K x (b i)

private def coreJet (H : Submodule ℝ A) (hH : (H : Set A) = closure Smooth) (f : Test) : H :=
  ⟨smoothJet f, by
    change smoothJet f ∈ (H : Set A)
    rw [hH]
    exact subset_closure ⟨f, testSmooth f, smoothJet_rep f⟩⟩

private def SmoothTrace (H : Submodule ℝ A) (trace : H →L[ℝ] M) : Prop :=
  ∀ (v : H) (g : X → ℝ), ContDiff ℝ ∞ g → Rep v.val g →
    (trace v : S → ℝ) =ᵐ[σ] fun θ : S => g (θ : X)

private theorem trace_unique (H : Submodule ℝ A) (hH : (H : Set A) = closure Smooth)
    {τ trace : H →L[ℝ] M} (hτ : SmoothTrace H τ) (hTrace : SmoothTrace H trace) :
    τ = trace := by
  let Q : Set H := {v | v.val ∈ Smooth}
  have hQ : Dense Q := by
    intro v
    apply closure_subtype.mpr
    have he : ((↑) : H → A) '' Q = Smooth := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        have hxH : x ∈ (H : Set A) := by rw [hH]; exact subset_closure hx
        exact ⟨⟨x, hxH⟩, hx, rfl⟩
    rw [he, ← hH]
    exact v.property
  let C : Set H := {v | τ v = trace v}
  have hC : IsClosed C := isClosed_eq τ.continuous trace.continuous
  have hQC : Q ⊆ C := by
    intro v hv
    obtain ⟨g, hg, hr⟩ := (show v.val ∈ Smooth from hv)
    change τ v = trace v
    exact Lp.ext ((hτ v g hg hr).trans (hTrace v g hg hr).symm)
  exact ContinuousLinearMap.ext fun v => closure_minimal hQC hC (hQ v)

private theorem lp_of_uniform {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {U : Set Y} {g : ℕ → Y → ℝ} {f : Y → ℝ}
    {G : ℕ → Lp ℝ 2 ν} {p : Lp ℝ 2 ν}
    (hG : ∀ n, (G n : Y → ℝ) =ᵐ[ν] g n) (hp : (p : Y → ℝ) =ᵐ[ν] f)
    (hs : ∀ᵐ x ∂ν, x ∈ U) (hC : TendstoUniformlyOn g f atTop U) :
    Tendsto G atTop (𝓝 p) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c : ℝ := (measureUnivNNReal ν : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹
  let δ := ε / (c + 1)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hC δ hδ] with n hn
  rw [dist_eq_norm]
  have hb : ‖G n - p‖ ≤ c * δ := by
    apply Lp.norm_le_of_ae_bound hδ.le
    filter_upwards [Lp.coeFn_sub (G n) p, hG n, hp, hs] with x hsub hg hf hx
    rw [hsub]
    change ‖(G n) x - p x‖ ≤ δ
    rw [hg, hf]
    have hx' := hn x hx
    rw [dist_comm, dist_eq_norm] at hx'
    exact hx'.le
  refine hb.trans_lt ?_
  have hmul : δ * (c + 1) = ε := by dsimp only [δ]; exact div_mul_cancel₀ _ (by positivity)
  nlinarith

private instance finite_ball : IsFiniteMeasure μ := ⟨by
  rw [Measure.restrict_apply_univ]
  exact measure_ball_lt_top⟩

private theorem ball_ae_K : ∀ᵐ x ∂μ, x ∈ K :=
  (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx =>
    Metric.ball_subset_closedBall hx

private theorem on_sphere_uniform {g : ℕ → X → ℝ} {f : X → ℝ}
    (h : TendstoUniformlyOn g f atTop K) :
    TendstoUniformlyOn (fun n (θ : S) => g n θ) (fun θ : S => f θ) atTop univ := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn θ _
  exact hn θ (sphere_mem_ball θ)

private theorem jet_tends (H : Submodule ℝ A) {j : ℕ → H} {a : H}
    (h0 : Tendsto (fun n => (j n).val 0) atTop (𝓝 (a.val 0)))
    (h1 : ∀ i : Fin 4, Tendsto (fun n => (j n).val i.succ) atTop (𝓝 (a.val i.succ))) :
    Tendsto j atTop (𝓝 a) := by
  have h : Tendsto (fun n i => (j n).val i) atTop (𝓝 fun i => a.val i) :=
    tendsto_pi_nhds.mpr (Fin.cases h0 h1)
  have hTo : Continuous (WithLp.toLp 2 : (Fin 5 → F) → A) := PiLp.continuous_toLp 2 (fun _ : Fin 5 => F)
  exact tendsto_subtype_rng.mpr ((hTo.tendsto _).comp h)

private theorem normal_cont {f : X → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (normal f) :=
  (hf.continuous_fderiv (by simp) |>.comp continuous_subtype_val).clm_apply continuous_subtype_val

private theorem normalK_cont {u : X → ℝ} (hu : ContDiffOn ℝ ∞ u K) :
    Continuous (normalK u) := by
  have hnonempty : (interior K).Nonempty := ⟨0, by
    rw [K, interior_closedBall (0 : X) (by norm_num : (1 : ℝ) ≠ 0)]
    exact Metric.mem_ball_self (by norm_num)⟩
  have huK : UniqueDiffOn ℝ K := uniqueDiffOn_convex (convex_closedBall (0 : X) 1) hnonempty
  exact (sphere_continuous (hu.continuousOn_fderivWithin huK (by simp))).clm_apply
    continuous_subtype_val

private theorem lap_cont {f : X → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (lap f) := by
  unfold lap
  apply continuous_finsetSum
  intro i _
  have hdi : ContDiff ℝ ∞ (d f i) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (hdi.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem eval_basis (D : X →L[ℝ] ℝ) (x : X) :
    (∑ i : Fin 4, inner ℝ (b i) x * D (b i)) = D x := by
  let q := EuclideanSpace.basisFun (Fin 4) ℝ
  have hQ : ∑ i : Fin 4, inner ℝ (b i) x • b i = x := by
    simpa only [q, EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
      q.sum_repr' x
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg D hQ

private theorem sphere_basis_coeff (i : Fin 4) (θ : S) : ‖inner ℝ (b i) (θ : X)‖ ≤ 1 := by
  have hb : ‖b i‖ = 1 := by
    simpa only [EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one i
  have hθ : ‖(θ : X)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
  simpa only [hb, hθ, one_mul] using norm_inner_le_norm (𝕜 := ℝ) (b i) (θ : X)

private theorem normal_uniform {u : X → ℝ} {f : ℕ → X → ℝ}
    (hD : ∀ i : Fin 4, TendstoUniformlyOn (fun n => d (f n) i) (dK u i) atTop K) :
    TendstoUniformlyOn (fun n => normal (f n)) (normalK u) atTop univ := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have heach (i : Fin 4) := Metric.tendstoUniformlyOn_iff.mp (hD i) (ε / 5) (by positivity)
  filter_upwards [eventually_all.mpr heach] with n hn θ _
  have hFormula : normal (f n) θ - normalK u θ =
      ∑ i : Fin 4, inner ℝ (b i) (θ : X) * (d (f n) i θ - dK u i θ) := by
    change fderiv ℝ (f n) (θ : X) (θ : X) - fderivWithin ℝ u K (θ : X) (θ : X) = _
    rw [← eval_basis (fderiv ℝ (f n) (θ : X)) (θ : X),
      ← eval_basis (fderivWithin ℝ u K (θ : X)) (θ : X), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm
  rw [dist_comm, dist_eq_norm, hFormula]
  calc
    _ ≤ ∑ i : Fin 4, ‖inner ℝ (b i) (θ : X) * (d (f n) i θ - dK u i θ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ε / 5 := by
      apply Finset.sum_le_sum
      intro i _
      have h := hn i θ (sphere_mem_ball θ)
      rw [dist_comm, dist_eq_norm] at h
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sphere_basis_coeff i θ)).trans h.le
    _ < ε := by simp; linarith

private theorem integral_eq_inner {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {l r : Lp ℝ 2 ν} {f g : Y → ℝ}
    (hl : (l : Y → ℝ) =ᵐ[ν] f) (hr : (r : Y → ℝ) =ᵐ[ν] g) :
    (∫ x, f x * g x ∂ν) = inner ℝ l r := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hl, hr] with x hL hR
  change f x * g x = r x * l x
  rw [hL, hR, mul_comm]

private theorem pairing_tends {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {l : ℕ → Lp ℝ 2 ν} {p : Lp ℝ 2 ν} (h : Tendsto l atTop (𝓝 p))
    (q : Lp ℝ 2 ν) :
    Tendsto (fun n => inner ℝ (l n) q) atTop (𝓝 (inner ℝ p q)) := by
  have hc : Continuous (fun r : Lp ℝ 2 ν => inner ℝ r q) := continuous_id.inner continuous_const
  exact (hc.tendsto p).comp h

private theorem flux_vanishes {H : Submodule ℝ A} (hH : (H : Set A) = closure Smooth)
    {trace : H →L[ℝ] M} (hTrace : SmoothTrace H trace) {u h : X → ℝ}
    {f : ℕ → X → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hh : ContDiff ℝ ∞ h)
    (hUC : Continuous (normalK u))
    (hN : TendstoUniformlyOn (fun n => normal (f n)) (normalK u) atTop univ)
    {residual : M}
    (hr : (residual : S → ℝ) =ᵐ[σ] (fun θ : S => normalK u θ - h (θ : X)))
    (hZero : ∀ v : H, inner ℝ residual (trace v) = 0) :
    ∀ θ : S, normalK u θ = h (θ : X) := by
  let g (n : ℕ) (x : X) := fderiv ℝ (f n) x x - h x
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    (((hf n).fderiv_right (by simp)).clm_apply contDiff_id).sub hh
  let v n : H := coreJet H hH ⟨g n, hg n⟩
  have hv (n : ℕ) : (trace (v n) : S → ℝ) =ᵐ[σ]
      fun θ : S => normal (f n) θ - h (θ : X) :=
    hTrace (v n) (g n) (hg n) (smoothJet_rep ⟨g n, hg n⟩)
  have hLim : Tendsto (fun n => trace (v n)) atTop (𝓝 residual) := by
    refine lp_of_uniform hv hr (Eventually.of_forall fun _ => mem_univ _) ?_
    rw [Metric.tendstoUniformlyOn_iff] at hN ⊢
    intro ε hε
    filter_upwards [hN ε hε] with n hn θ hθ
    rw [dist_sub_right]
    exact hn θ hθ
  have hc : Continuous (fun q : M => inner ℝ residual q) := continuous_const.inner continuous_id
  have hL : Tendsto (fun n => inner ℝ residual (trace (v n))) atTop
      (𝓝 (inner ℝ residual residual)) := (hc.tendsto residual).comp hLim
  have hz : inner ℝ residual residual = 0 :=
    tendsto_nhds_unique hL (by simpa only [hZero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  have hR : residual = 0 := inner_self_eq_zero.mp hz
  rw [hR] at hr
  have hAE : (fun θ : S => normalK u θ - h (θ : X)) =ᵐ[σ] fun _ => 0 :=
    hr.symm.trans (Lp.coeFn_zero ℝ 2 σ)
  have hEq := MeasureTheory.Measure.eq_of_ae_eq hAE
    (hUC.sub (hh.continuous.comp continuous_subtype_val)) continuous_const
  exact fun θ => sub_eq_zero.mp (congrFun hEq θ)

set_option linter.unusedVariables false in
theorem same_weak_neumann_value_has_its_exact_closed_ball_trace_and_pointwise_normal :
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
  let dK := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u K x (b i);
  let normalK := fun (u : E4 → ℝ) (θ : S) => fderivWithin ℝ u K (θ : E4) (θ : E4);
  let lapK := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dK u i) K x (b i);
  ∀ (H : Submodule ℝ A) (trace : H →L[ℝ] M),
    (H : Set A) = closure Smooth →
    (∀ (v : H) (g : E4 → ℝ), ContDiff ℝ ∞ g →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] g →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d g i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => g (θ : E4))) →
    ∀ (a : H) (body : F) (flux : M) (h : E4 → ℝ),
      ContDiff ℝ ∞ h →
      (flux : S → ℝ) =ᵐ[σ] (fun θ : S => h (θ : E4)) →
      (∀ v : H,
        (∑ i : Fin 4, ∫ x : E4, (a.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
          (∫ θ : S, flux θ * trace v θ ∂σ) - (∫ x : E4, body x * (v.val 0 : F) x ∂μ)) →
    ∀ (u : E4 → ℝ) (f : ℕ → E4 → ℝ), ContDiffOn ℝ ∞ u K →
      ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
      (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dK u i) →
      (body : E4 → ℝ) =ᵐ[μ] lapK u →
      (∀ n, ContDiff ℝ ∞ (f n)) →
      TendstoUniformlyOn f u atTop K →
      (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (f n) i) (dK u i) atTop K) →
      TendstoUniformlyOn (fun n => lap (f n)) (lapK u) atTop K →
      ((trace a : M) : S → ℝ) =ᵐ[σ] (fun θ : S => u (θ : E4)) ∧
      ∀ θ : S, normalK u θ = h (θ : E4) := by
  dsimp only
  intro H trace hH hTrace a body flux h hh hFlux hWeak u f hu hA0 hAD hBody hf hFu hD hL
  have hTrace' : SmoothTrace H trace :=
    fun v g hg hr => hTrace v g hg hr.1 hr.2
  obtain ⟨τ, _, hτ, hGreen⟩ :=
    OriginalUnitBallWeakCoreHasActualTraceAndGreenIdentity.the_same_unit_ball_H1_core_has_actual_trace_and_first_green_identity H hH
  have hτ' : SmoothTrace H τ := fun v g hg hr => hτ v g hg hr.1 hr.2
  have heq := trace_unique H hH hτ' hTrace'
  subst τ
  let j (n : ℕ) : H := coreJet H hH ⟨f n, hf n⟩
  have hj (n : ℕ) : Rep (j n).val (f n) := smoothJet_rep ⟨f n, hf n⟩
  have hj0 : Tendsto (fun n => (j n).val 0) atTop (𝓝 (a.val 0)) :=
    lp_of_uniform (fun n => (hj n).1) hA0 ball_ae_K hFu
  have hjD (i : Fin 4) : Tendsto (fun n => (j n).val i.succ) atTop (𝓝 (a.val i.succ)) :=
    lp_of_uniform (fun n => (hj n).2 i) (hAD i) ball_ae_K (hD i)
  have hjLim : Tendsto j atTop (𝓝 a) := jet_tends H hj0 hjD
  have hU : MemLp (fun θ : S => u (θ : X)) 2 σ :=
    sphere_memLp (sphere_continuous hu.continuousOn)
  let U0 : M := hU.toLp _
  have hU0 : (U0 : S → ℝ) =ᵐ[σ] fun θ : S => u (θ : X) := hU.coeFn_toLp
  have hT : Tendsto (fun n => trace (j n)) atTop (𝓝 U0) :=
    lp_of_uniform (fun n => hTrace' (j n) (f n) (hf n) (hj n)) hU0
      (Eventually.of_forall fun _ => mem_univ _) (on_sphere_uniform hFu)
  have hT0 : trace a = U0 := tendsto_nhds_unique ((trace.continuous.tendsto a).comp hjLim) hT
  refine ⟨hT0 ▸ hU0, ?_⟩
  have hUC := normalK_cont hu
  have hNM : MemLp (normalK u) 2 σ := sphere_memLp hUC
  let N0 : M := hNM.toLp _
  have hN0 : (N0 : S → ℝ) =ᵐ[σ] normalK u := hNM.coeFn_toLp
  let N (n : ℕ) : M := (sphere_memLp (normal_cont (hf n))).toLp _
  have hN (n : ℕ) : (N n : S → ℝ) =ᵐ[σ] normal (f n) :=
    (sphere_memLp (normal_cont (hf n))).coeFn_toLp
  have hNU : TendstoUniformlyOn (fun n => normal (f n)) (normalK u) atTop univ := normal_uniform hD
  have hNlim : Tendsto N atTop (𝓝 N0) :=
    lp_of_uniform hN hN0 (Eventually.of_forall fun _ => mem_univ _) hNU
  let L (n : ℕ) : F := (ball_memLp ((lap_cont (hf n)).continuousOn)).toLp _
  have hLrep (n : ℕ) : (L n : X → ℝ) =ᵐ[μ] lap (f n) :=
    (ball_memLp ((lap_cont (hf n)).continuousOn)).coeFn_toLp
  have hLlim : Tendsto L atTop (𝓝 body) := lp_of_uniform hLrep hBody ball_ae_K hL
  have hPass (v : H) :
      (∑ i : Fin 4, inner ℝ (a.val i.succ) (v.val i.succ)) =
        inner ℝ N0 (trace v) - inner ℝ body (v.val 0) := by
    have hn (n : ℕ) :
        (∑ i : Fin 4, inner ℝ ((j n).val i.succ) (v.val i.succ)) =
          inner ℝ (N n) (trace v) - inner ℝ (L n) (v.val 0) := by
      have hGreenN := (hGreen univ isOpen_univ (subset_univ _) (f n)
        (((hf n).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn) v).2.2.2
      have hgi (i : Fin 4) :
          (∫ x : X, d (f n) i x * (v.val i.succ : F) x ∂μ) =
            inner ℝ ((j n).val i.succ) (v.val i.succ) :=
        integral_eq_inner ((hj n).2 i) EventuallyEq.rfl
      have hbi : (∫ θ : S, normal (f n) θ * trace v θ ∂σ) = inner ℝ (N n) (trace v) :=
        integral_eq_inner (hN n) EventuallyEq.rfl
      have hli : (∫ x : X, lap (f n) x * (v.val 0 : F) x ∂μ) = inner ℝ (L n) (v.val 0) :=
        integral_eq_inner (hLrep n) EventuallyEq.rfl
      change (∑ i : Fin 4, ∫ x : X, d (f n) i x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, normal (f n) θ * trace v θ ∂σ) -
          (∫ x : X, lap (f n) x * (v.val 0 : F) x ∂μ) at hGreenN
      simpa only [hgi, hbi, hli] using hGreenN
    have hGrad := tendsto_finsetSum (Finset.univ : Finset (Fin 4))
      (fun i _ => pairing_tends (hjD i) (v.val i.succ))
    have hRight := (pairing_tends hNlim (trace v)).sub (pairing_tends hLlim (v.val 0))
    exact tendsto_nhds_unique hGrad (hRight.congr' (Eventually.of_forall fun n => (hn n).symm))
  let residual := N0 - flux
  have hZero (v : H) : inner ℝ residual (trace v) = 0 := by
    have hgi (i : Fin 4) :
        (∫ x : X, (a.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
          inner ℝ (a.val i.succ) (v.val i.succ) :=
      integral_eq_inner EventuallyEq.rfl EventuallyEq.rfl
    have hbi : (∫ θ : S, flux θ * trace v θ ∂σ) = inner ℝ flux (trace v) :=
      integral_eq_inner EventuallyEq.rfl EventuallyEq.rfl
    have hli : (∫ x : X, body x * (v.val 0 : F) x ∂μ) = inner ℝ body (v.val 0) :=
      integral_eq_inner EventuallyEq.rfl EventuallyEq.rfl
    have hw := hWeak v
    simp only [hgi, hbi, hli] at hw
    have hp := hPass v
    dsimp only [residual]
    rw [inner_sub_left]
    linarith
  have hr : (residual : S → ℝ) =ᵐ[σ] fun θ : S => normalK u θ - h (θ : X) := by
    filter_upwards [Lp.coeFn_sub N0 flux, hN0, hFlux] with θ hsub hNo hHo
    change (N0 - flux) θ = _
    rw [hsub]
    change N0 θ - flux θ = _
    rw [hNo, hHo]
  exact flux_vanishes hH hTrace' hf hh hUC hNU hr hZero

run_cmd recordBoundary "SAME_TRACE_AND_POINTWISE_SPHERE_FLUX"

end KnotHolonomy.ProofExecution20261113.OriginalNeumannSmoothClosedBallLimitHasItsLiteralTraceAndFlux
