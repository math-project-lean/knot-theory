import KnotHolonomy.ProofExecution20261113.SpatialCubeNormalizedPrimitiveHasItsActualUniformBound
import KnotHolonomy.ProofExecution20261113.SpatialClosedSmoothedCoordinatesHaveTheirActualSegmentPrimitive
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal BigOperators Topology
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialClosedMollifierLimitsHaveTheirActualContinuousPrimitive

def ExpectedWholeB2415 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  ∀ r : ℝ, 0 < r →
    let Q := {x : E | ∀ i : Fin 3, x i ∈ Icc (-r) r}
    let ν := μ.restrict Q
    ∀ (O W A : Set E), IsOpen O → Convex ℝ O → (0 : E) ∈ O →
      IsOpen W → W ⊆ O → Q ⊆ W → IsOpen A → A ⊆ Q →
      ∀ (χ ξ : E → ℝ),
        ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O → (∀ x ∈ W, χ x = 1) →
        ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ Q → (∀ x ∈ A, ξ x = 1) →
        ∀ (u : Lp E 2 ν) (U : ℕ → E → E) (s : ℕ → Lp E 2 ν)
          (h : ℕ → Fin 3 → Lp ℝ 2 ν),
          (∀ n, ContDiff ℝ ∞ (U n)) →
          (∀ n x, x ∈ O → ∀ i j : Fin 3,
            D i (fun z => U n z j) x = D j (fun z => U n z i) x) →
          (∀ n, (fun x => s n x) =ᵐ[ν] U n) →
          Tendsto s atTop (𝓝 u) →
          (∀ n i, (fun x => h n i x) =ᵐ[ν] D i (fun z => U n z i)) →
          (∀ i, CauchySeq (fun n => h n i)) →
          let primitive := fun (n : ℕ) (x : E) =>
            χ x * (∫ t in (0 : ℝ)..1, ∑ i : Fin 3, U n (t • x) i * x i)
          let mean := fun n => (∫ z in Q, primitive n z ∂μ) / (μ Q).toReal
          let normalized := fun (n : ℕ) (x : E) => primitive n x - mean n
          ∃ f : E → ℝ,
            ContinuousOn f A ∧ TendstoUniformlyOn normalized f atTop A ∧
            (∀ x ∉ A, f x = 0) ∧
            ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ A →
              ∀ i : Fin 3,
                Integrable (fun x => f x * D i φ x) ν ∧
                Integrable (fun x => u x i * φ x) ν ∧
                (∫ x, f x * D i φ x ∂ν) = -(∫ x, u x i * φ x ∂ν)

open SpatialCubeNormalizedPrimitiveHasItsActualUniformBound (the_spatial_cube_normalized_primitive_has_its_actual_uniform_bound)
open SpatialClosedSmoothedCoordinatesHaveTheirActualSegmentPrimitive (spatial_closed_smoothed_coordinates_have_their_actual_segment_primitive)

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev directional (i : Fin 3) (f : E3 → ℝ) (x : E3) :=
  fderiv ℝ f x (basis3 i)

private abbrev cube (r : ℝ) : Set E3 := {x | ∀ i : Fin 3, x i ∈ Icc (-r) r}

private theorem cube_compact (r : ℝ) : IsCompact (cube r) := by
  let S := Set.pi (univ : Set (Fin 3)) fun _ => Icc (-r) r
  have hS : IsCompact S := isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc)
  have hImage : (fun v : Fin 3 → ℝ => (WithLp.toLp 2 v : E3)) '' S = cube r := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact fun i => hv i (mem_univ i)
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
  rw [← hImage]
  exact hS.image (PiLp.continuous_toLp 2 _)

private theorem directional_smooth {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (directional i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem directional_sub {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    directional i (f - g) = directional i f - directional i g := by
  funext x
  change fderiv ℝ (f - g) x (basis3 i) =
    fderiv ℝ f x (basis3 i) - fderiv ℝ g x (basis3 i)
  rw [fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x), _root_.sub_apply]

private theorem lp_norm_sq_integral {μ : Measure E3} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  calc
    _ = ⟪f, f⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, ⟪f x, f x⟫_ℝ ∂μ := L2.inner_def _ _
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

private theorem lp_coordinate_energy {ν : Measure E3} (v : Lp E3 2 ν) :
    (∑ i : Fin 3, ∫ x, ‖v x i‖ ^ 2 ∂ν) = ‖v‖ ^ 2 := by
  have hInt (i : Fin 3) : Integrable (fun x => ‖v x i‖ ^ 2) ν := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp v).integrable_sq
    change Integrable (fun x => (v x i) ^ 2) ν at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  rw [lp_norm_sq_integral, ← integral_finsetSum _ (fun i _ => hInt i)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    simp only [EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs])

private theorem sqrt_sum_sq_le_sum (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Real.sqrt (∑ i, a i ^ 2) ≤ ∑ i, a i := by
  refine (Real.sqrt_le_iff).2 ⟨Finset.sum_nonneg (fun i _ => ha i), ?_⟩
  simp only [Fin.sum_univ_three]
  nlinarith only [mul_nonneg (ha 0) (ha 1), mul_nonneg (ha 0) (ha 2), mul_nonneg (ha 1) (ha 2)]

private theorem uniform_cauchy_of_lp_control {ν : Measure E3} {A : Set E3}
    {v : ℕ → E3 → ℝ} {s : ℕ → Lp E3 2 ν} {h : ℕ → Fin 3 → Lp ℝ 2 ν}
    (hs : CauchySeq s) (hh : ∀ i, CauchySeq (fun n => h n i)) {C : ℝ}
    (hBound : ∀ n m x, x ∈ A →
      ‖v n x - v m x‖ ≤ C * (‖s n - s m‖ + ∑ i, ‖h n i - h m i‖)) :
    UniformCauchySeqOn v atTop A := by
  have hs' : Tendsto (fun p : ℕ × ℕ => ‖s p.1 - s p.2‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp hs
  have hh' (i : Fin 3) :
      Tendsto (fun p : ℕ × ℕ => ‖h p.1 i - h p.2 i‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp (hh i)
  have hSum : Tendsto (fun p : ℕ × ℕ => ∑ i, ‖h p.1 i - h p.2 i‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hh' i)
  have hTotal : Tendsto (fun p : ℕ × ℕ => C * (‖s p.1 - s p.2‖ + ∑ i, ‖h p.1 i - h p.2 i‖))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hs'.add hSum).const_mul C
  apply Metric.uniformCauchySeqOn_iff.2
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hTotal).2 ε hε)
  refine ⟨max N.1 N.2, fun n hn m hm x hx => ?_⟩
  rw [dist_eq_norm]
  exact (hBound n m x hx).trans_lt
    (hN (n,m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩)

private theorem exists_uniform_limit_zero_outside {A : Set E3} {v : ℕ → E3 → ℝ}
    (h : UniformCauchySeqOn v atTop A) :
    ∃ f : E3 → ℝ, TendstoUniformlyOn v f atTop A ∧ (∀ x ∉ A, f x = 0) := by
  classical
  have hExists (x : E3) (hx : x ∈ A) :
      ∃ b : ℝ, Tendsto (fun n => v n x) atTop (𝓝 b) :=
    cauchySeq_tendsto_of_complete (h.cauchySeq hx)
  let f (x : E3) := if hx : x ∈ A then Classical.choose (hExists x hx) else 0
  refine ⟨f, h.tendstoUniformlyOn_of_tendsto ?_, ?_⟩
  · intro x hx
    change Tendsto (fun n => v n x) atTop (𝓝 (if hx : x ∈ A then Classical.choose (hExists x hx) else 0))
    rw [dite_eq_left hx]
    exact Classical.choose_spec (hExists x hx)
  · intro x hx
    exact dite_eq_right hx

private theorem scalar_ibp_on_cube {Q : Set E3} {v φ : E3 → ℝ}
    (hv : ContDiff ℝ ∞ v) (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ Q) (i : Fin 3) :
    (∫ x in Q, v x * directional i φ x ∂(volume : Measure E3)) =
      -(∫ x in Q, directional i v x * φ x ∂(volume : Measure E3)) := by
  have hdφ := (directional_smooth hφ i).continuous
  have hdv := (directional_smooth hv i).continuous
  have hdφK : HasCompactSupport (directional i φ) := hφK.fderiv_apply ℝ (basis3 i)
  have hdφQ : tsupport (directional i φ) ⊆ Q :=
    (tsupport_fderiv_apply_subset ℝ (basis3 i)).trans hφQ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hdφQ h)), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφQ h)), mul_zero])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdv.mul hφ.continuous).integrable_of_hasCompactSupport hφK.mul_left)
    ((hv.continuous.mul hdφ).integrable_of_hasCompactSupport hdφK.mul_left)
    ((hv.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφK.mul_left)
    (fun x _ => hv.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)

private theorem uniform_limit_test_pairing {ν : Measure E3} [IsFiniteMeasure ν]
    {A : Set E3} (hA : IsOpen A) {v : ℕ → E3 → ℝ} {f g : E3 → ℝ}
    (hv : ∀ n, Continuous (v n)) (hf : ContinuousOn f A) (hg : Continuous g)
    (hgK : HasCompactSupport g) (hgA : tsupport g ⊆ A)
    (hLim : TendstoUniformlyOn v f atTop A) :
    Integrable (fun x => f x * g x) ν ∧
      Tendsto (fun n => ∫ x, v n x * g x ∂ν) atTop (𝓝 (∫ x, f x * g x ∂ν)) := by
  have hgZero (x : E3) (hx : x ∉ A) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hgA h))
  have hC : Continuous (fun x => f x * g x) := by
    apply continuous_iff_continuousAt.2
    intro x
    by_cases hx : x ∈ A
    · exact ((hf.mul hg.continuousOn) x hx).continuousAt (hA.mem_nhds hx)
    · have hx' : x ∉ tsupport g := fun h => hx (hgA h)
      have hZero : (fun _ : E3 => (0 : ℝ)) =ᶠ[𝓝 x] fun y => f y * g y := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx'] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      exact continuousAt_const.congr hZero
  have hInt : Integrable (fun x => f x * g x) ν :=
    hC.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hgK (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]))
  obtain ⟨B, hB⟩ := hgK.exists_bound_of_continuous hg
  let M := max B 0
  have hM (x : E3) : ‖g x‖ ≤ M := (hB x).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  refine ⟨hInt, ?_⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun x => M + ‖f x * g x‖)
  · exact Filter.Eventually.of_forall (fun n => ((hv n).mul hg).aestronglyMeasurable)
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hLim 1 zero_lt_one] with n hn
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ A
    · have hNear : ‖v n x - f x‖ ≤ 1 := by
        have hh := hn x hx
        rw [dist_comm, dist_eq_norm] at hh
        exact hh.le
      calc
        ‖v n x * g x‖ = ‖(v n x - f x) * g x + f x * g x‖ := by congr 1; ring
        _ ≤ ‖(v n x - f x) * g x‖ + ‖f x * g x‖ := norm_add_le _ _
        _ ≤ M + ‖f x * g x‖ := by
          rw [norm_mul]
          have hMul : ‖v n x - f x‖ * ‖g x‖ ≤ 1 * M :=
            mul_le_mul hNear (hM x) (norm_nonneg _) zero_le_one
          exact add_le_add (by simpa only [one_mul] using hMul) (le_refl _)
    · simpa only [hgZero x hx, mul_zero, norm_zero, add_zero] using hM0
  · exact (integrable_const M).add hInt.norm
  · apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ A
    · exact (hLim.tendsto_at hx).mul tendsto_const_nhds
    · simp only [hgZero x hx, mul_zero]
      exact tendsto_const_nhds

private theorem lp_value_test_pairing {ν : Measure E3} (u : Lp E3 2 ν) (i : Fin 3)
    {φ : E3 → ℝ} (hφ : MemLp φ 2 ν) :
    Integrable (fun x => u x i * φ x) ν ∧
      (∫ x, u x i * φ x ∂ν) =
        ⟪(EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 ν u, hφ.toLp φ⟫_ℝ := by
  let ev : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
  let ui := ev.compLpL 2 ν u
  have hEq : (fun x => ⟪ui x, (hφ.toLp φ) x⟫_ℝ) =ᵐ[ν] fun x => u x i * φ x := by
    filter_upwards [ev.coeFn_compLpL u, hφ.coeFn_toLp] with x h₁ h₂
    change ⟪ui x, (hφ.toLp φ) x⟫_ℝ = u x i * φ x
    rw [show ui x = ev (u x) from h₁, h₂, Real.inner_apply]
    rfl
  exact ⟨(L2.integrable_inner ui (hφ.toLp φ)).congr hEq,
    (integral_congr_ae hEq).symm.trans (L2.inner_def _ _).symm⟩

private theorem lp_value_tendsto_test_pairing {ν : Measure E3}
    {s : ℕ → Lp E3 2 ν} {u : Lp E3 2 ν} {U : ℕ → E3 → E3}
    (hs : Tendsto s atTop (𝓝 u)) (hU : ∀ n, (fun x => s n x) =ᵐ[ν] U n)
    (i : Fin 3) {φ : E3 → ℝ} (hφ : MemLp φ 2 ν) :
    Tendsto (fun n => ∫ x, U n x i * φ x ∂ν) atTop (𝓝 (∫ x, u x i * φ x ∂ν)) := by
  let ev : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hRep (n : ℕ) : (∫ x, U n x i * φ x ∂ν) = (∫ x, s n x i * φ x ∂ν) := by
    apply integral_congr_ae
    filter_upwards [hU n] with x hx
    exact congrArg (fun b : E3 => b i * φ x) hx.symm
  simp only [hRep, fun n => (lp_value_test_pairing (s n) i hφ).2,
    (lp_value_test_pairing u i hφ).2]
  exact (((ev.compLpL 2 ν).continuous.tendsto u).comp hs).inner tendsto_const_nhds

set_option maxHeartbeats 12000000 in
theorem spatial_closed_mollifier_limits_have_their_actual_continuous_primitive :
    ExpectedWholeB2415 := by
  classical
  intro r hr Q ν O W A hO hConv hZero hW hWO hQW hA hAQ χ ξ hχ hχK hχO hχW
    hξ hξK hξQ hξA u U s h hSmooth hClosed hU hs hDiag hh primitive mean normalized
  have hQ : IsCompact Q := cube_compact r
  have hQae : ∀ᵐ x ∂ν, x ∈ Q := ae_restrict_mem hQ.isClosed.measurableSet
  let instν : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (hQ.measure_lt_top.ne)
  obtain ⟨C, hC, hEstimate⟩ :=
    the_spatial_cube_normalized_primitive_has_its_actual_uniform_bound r hr A ξ hξ hξK hξQ hξA
  have hPrim (n : ℕ) :
      ContDiff ℝ ∞ (primitive n) ∧
        (∀ x ∈ W, ∀ i : Fin 3, directional i (primitive n) x = U n x i) ∧
        (∀ x ∈ W, ∀ i j : Fin 3,
          directional i (directional j (primitive n)) x = directional i (fun z => U n z j) x) := by
    obtain ⟨hP, _, _, h₁, h₂⟩ :=
      spatial_closed_smoothed_coordinates_have_their_actual_segment_primitive
        O W hO hConv hZero hW hWO (U n) χ (hSmooth n) hχ hχK hχO hχW (hClosed n)
    exact ⟨hP, h₁, h₂⟩
  have hNorm (n : ℕ) : ContDiff ℝ ∞ (normalized n) :=
    (hPrim n).1.sub contDiff_const
  have hIntPrim (n : ℕ) : Integrable (primitive n) ν :=
    ((hPrim n).1.continuous.continuousOn).integrableOn_compact hQ
  have hMean (n m : ℕ) : mean n - mean m =
      (∫ z, (primitive n - primitive m) z ∂ν) / ((volume : Measure E3) Q).toReal := by
    change (∫ z, primitive n z ∂ν) / ((volume : Measure E3) Q).toReal -
      (∫ z, primitive m z ∂ν) / ((volume : Measure E3) Q).toReal = _
    rw [integral_sub' (hIntPrim n) (hIntPrim m), sub_div]
  have hGradRep (n m : ℕ) (i : Fin 3) :
      directional i (primitive n - primitive m) =ᵐ[ν] fun z => (s n - s m) z i := by
    filter_upwards [hQae, Lp.coeFn_sub (s n) (s m), hU n, hU m] with z hz hnm hn hm
    rw [directional_sub (hPrim n).1 (hPrim m).1, Pi.sub_apply]
    rw [(hPrim n).2.1 z (hQW hz), (hPrim m).2.1 z (hQW hz)]
    change U n z i - U m z i = (s n - s m) z i
    rw [hnm]
    change U n z i - U m z i = (s n z - s m z) i
    rw [hn, hm]
    rfl
  have hDiagRep (n m : ℕ) (i : Fin 3) :
      directional i (directional i (primitive n - primitive m)) =ᵐ[ν]
        fun z => (h n i - h m i) z := by
    filter_upwards [hQae, Lp.coeFn_sub (h n i) (h m i), hDiag n i, hDiag m i] with z hz hnm hn hm
    rw [directional_sub (hPrim n).1 (hPrim m).1,
      directional_sub (directional_smooth (hPrim n).1 i) (directional_smooth (hPrim m).1 i) i]
    change directional i (directional i (primitive n)) z -
      directional i (directional i (primitive m)) z = (h n i - h m i) z
    rw [(hPrim n).2.2 z (hQW hz), (hPrim m).2.2 z (hQW hz), hnm]
    change directional i (fun x => U n x i) z - directional i (fun x => U m x i) z =
      h n i z - h m i z
    rw [hn, hm]
  have hGradEnergy (n m : ℕ) :
      (∑ i : Fin 3, ∫ z, ‖directional i (primitive n - primitive m) z‖ ^ 2 ∂ν) = ‖s n - s m‖ ^ 2 := by
    rw [← lp_coordinate_energy (s n - s m)]
    exact Finset.sum_congr rfl (fun i _ =>
      integral_congr_ae ((hGradRep n m i).mono (fun _ hz => congrArg (fun a : ℝ => ‖a‖ ^ 2) hz)))
  have hDiagEnergy (n m : ℕ) :
      (∑ i : Fin 3, ∫ z, ‖directional i (directional i (primitive n - primitive m)) z‖ ^ 2 ∂ν) =
        ∑ i : Fin 3, ‖h n i - h m i‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    exact (integral_congr_ae ((hDiagRep n m i).mono
      (fun _ hz => congrArg (fun a : ℝ => ‖a‖ ^ 2) hz))).trans (lp_norm_sq_integral _).symm
  have hBound (n m : ℕ) (x : E3) (hx : x ∈ A) :
      ‖normalized n x - normalized m x‖ ≤ C * (‖s n - s m‖ + ∑ i : Fin 3, ‖h n i - h m i‖) := by
    have hEst := hEstimate (primitive n - primitive m) ((hPrim n).1.sub (hPrim m).1) x hx
    change ‖(primitive n x - primitive m x) -
        ((∫ z, (primitive n - primitive m) z ∂ν) / ((volume : Measure E3) Q).toReal)‖ ≤
      C * (Real.sqrt (∑ i : Fin 3, ∫ z, ‖directional i (primitive n - primitive m) z‖ ^ 2 ∂ν) +
        Real.sqrt (∑ i : Fin 3, ∫ z, ‖directional i (directional i (primitive n - primitive m)) z‖ ^ 2 ∂ν))
      at hEst
    rw [← hMean n m, hGradEnergy n m, hDiagEnergy n m, Real.sqrt_sq (norm_nonneg _)] at hEst
    have hLeft : normalized n x - normalized m x =
        (primitive n x - primitive m x) - (mean n - mean m) := by
      change (primitive n x - mean n) - (primitive m x - mean m) = _
      ring
    rw [hLeft]
    exact hEst.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (sqrt_sum_sq_le_sum (fun i => ‖h n i - h m i‖)
        (fun i => norm_nonneg _))) hC.le)
  obtain ⟨f, hfLim, hfOutside⟩ :=
    exists_uniform_limit_zero_outside (uniform_cauchy_of_lp_control hs.cauchySeq hh hBound)
  have hfOn : ContinuousOn f A := hfLim.continuousOn
    (Filter.Eventually.of_forall (fun n => (hNorm n).continuous.continuousOn)).frequently
  refine ⟨f, hfOn, hfLim, hfOutside, ?_⟩
  intro φ hφ hφK hφA i
  have hφLp : MemLp φ 2 ν := hφ.continuous.memLp_of_hasCompactSupport hφK
  obtain ⟨hIntRight, _⟩ := lp_value_test_pairing u i hφLp
  obtain ⟨hIntLeft, hLimLeft⟩ := uniform_limit_test_pairing (ν := ν) hA
    (fun n => (hNorm n).continuous) hfOn (directional_smooth hφ i).continuous
    (hφK.fderiv_apply ℝ (basis3 i)) ((tsupport_fderiv_apply_subset ℝ (basis3 i)).trans hφA) hfLim
  have hLimRight := lp_value_tendsto_test_pairing hs hU i hφLp
  have hIBP (n : ℕ) : (∫ x, normalized n x * directional i φ x ∂ν) =
      -(∫ x, U n x i * φ x ∂ν) := by
    refine (scalar_ibp_on_cube (hNorm n) hφ hφK (hφA.trans hAQ) i).trans ?_
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [hQae] with x hx
    change directional i (normalized n) x * φ x = U n x i * φ x
    have hNormD : directional i (normalized n) x = directional i (primitive n) x := by
      change fderiv ℝ (fun z => primitive n z - mean n) x (basis3 i) =
        fderiv ℝ (primitive n) x (basis3 i)
      rw [fderiv_sub_const]
    rw [hNormD, (hPrim n).2.1 x (hQW hx)]
  have hLimNeg : Tendsto (fun n => ∫ x, normalized n x * directional i φ x ∂ν) atTop
      (𝓝 (-(∫ x, u x i * φ x ∂ν))) := by
    rw [show (fun n => ∫ x, normalized n x * directional i φ x ∂ν) =
        (fun n => -(∫ x, U n x i * φ x ∂ν)) from funext hIBP]
    exact hLimRight.neg
  exact ⟨hIntLeft, hIntRight, tendsto_nhds_unique hLimLeft hLimNeg⟩

end KnotHolonomy.ProofExecution20261113.SpatialClosedMollifierLimitsHaveTheirActualContinuousPrimitive
