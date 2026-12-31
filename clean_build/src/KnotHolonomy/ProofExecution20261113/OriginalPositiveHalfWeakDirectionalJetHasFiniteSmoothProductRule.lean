import KnotHolonomy.ProofExecution20261113.OriginalReflectedNormalFactorsActOnTheActualWeakJet
import KnotHolonomy.ProofExecution20261113.OriginalReflectedSignedNormalFactorsPreserveTangentialWeakJets

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveHalfWeakDirectionalJetHasFiniteSmoothProductRule

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B996:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_TWO_PUBLISHED_POSITIVE_HALF_PARENTS"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev B (r : ℝ) := Metric.ball (0 : X) r
private abbrev K (r : ℝ) := Metric.closedBall (0 : X) r
private abbrev height (x : X) := inner ℝ x (b (3 : Fin 4))
private abbrev P (r : ℝ) := B r ∩ {x : X | 0 < height x}
private abbrev μ (r : ℝ) := (volume : Measure X).restrict (P r)
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ f x (b i)

private def WD (r : ℝ) (v w : X → ℝ) (i : Fin 4) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ P r →
    (∫ x, w x * φ x ∂(μ r)) = -(∫ x, v x * d φ i x ∂(μ r))

private theorem P_open (r : ℝ) : IsOpen (P r) := Metric.isOpen_ball.inter
  (isOpen_lt continuous_const (continuous_id.inner continuous_const))

private theorem P_sub_K (r : ℝ) : P r ⊆ K r :=
  inter_subset_left.trans Metric.ball_subset_closedBall

private theorem smooth_product_memLp {r : ℝ} {c u : X → ℝ}
    (hc : ContinuousOn c (K r)) (hu : MemLp u 2 (μ r)) :
    MemLp (fun x => c x * u x) 2 (μ r) := by
  have hP := (P_open r).measurableSet
  have hMeas : AEStronglyMeasurable c (μ r) :=
    (hc.mono (P_sub_K r)).aestronglyMeasurable (μ := (volume : Measure X)) hP
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X) r).exists_bound_of_continuousOn hc
  apply (hu.const_mul C).mono (hMeas.mul hu.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hP] with x hx
  change ‖c x * u x‖ ≤ ‖C * u x‖
  simp only [norm_mul, Real.norm_eq_abs C]
  exact mul_le_mul_of_nonneg_right ((hC x (P_sub_K r hx)).trans (le_abs_self C)) (norm_nonneg _)

private theorem test_memLp {r : ℝ} {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp φ 2 (μ r) := (hφ.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self

private theorem test_deriv_memLp {r : ℝ} {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (i : Fin 4) : MemLp (d φ i) 2 (μ r) :=
  test_memLp ((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp (hφ.fderiv_right (by simp)))
    (hc.fderiv_apply ℝ (b i))

private theorem extend_smooth_coefficient {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (c : X → ℝ) (hc : ContDiffOn ℝ ∞ c (B R)) :
    ∃ c₀ : X → ℝ, ContDiff ℝ ∞ c₀ ∧ (∀ x ∈ B r, c₀ =ᶠ[𝓝 x] c) := by
  let η : ContDiffBump (0 : X) := ⟨(r+R)/2,(r+3*R)/4,by linarith,by linarith⟩
  have hη := η.tsupport_eq
  have hSupp : tsupport (η : X → ℝ) ⊆ B R := by
    rw [hη]
    exact Metric.closedBall_subset_ball (by dsimp only [η]; linarith)
  let c₀ := fun x => η x * c x
  refine ⟨c₀,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ B R
    · exact η.contDiff.contDiffAt.mul (hc.contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (η : X → ℝ)).isOpen_compl.mem_nhds
        (show x ∉ tsupport (η : X → ℝ) from fun h => hx (hSupp h))] with y hy
      change η y * c y = 0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  · intro x hx
    have hx' : x ∈ B η.rIn := Metric.ball_subset_ball (by dsimp only [η]; linarith) hx
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
    change η y * c y = c y
    rw [η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy),one_mul]

run_cmd recordBoundary "SAME_POSITIVE_HALF_AND_SMOOTH_CUTOFF"

private theorem one_product {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {c u v : X → ℝ} {i : Fin 4} (hc : ContDiffOn ℝ ∞ c (B R))
    (hu : MemLp u 2 (μ r)) (hv : MemLp v 2 (μ r)) (hw : WD r u v i) :
    MemLp (fun x => c x * u x) 2 (μ r) ∧
    MemLp (fun x => c x * v x + d c i x * u x) 2 (μ r) ∧
    WD r (fun x => c x * u x) (fun x => c x * v x + d c i x * u x) i := by
  have hK : K r ⊆ B R := Metric.closedBall_subset_ball hR
  have hcK := hc.continuousOn.mono hK
  have hdc : ContDiffOn ℝ ∞ (d c i) (B R) :=
    (hc.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hcu := smooth_product_memLp hcK hu
  have hcv := smooth_product_memLp hcK hv
  have hdu := smooth_product_memLp (hdc.continuousOn.mono hK) hu
  refine ⟨hcu,hcv.add hdu,?_⟩
  intro φ hφ hComp hSupp
  obtain ⟨c₀,hc₀,hLocal⟩ := extend_smooth_coefficient hr hR c hc
  let ψ : X → ℝ := c₀ * φ
  have hψ : ContDiff ℝ ∞ ψ := hc₀.mul hφ
  have hψC : HasCompactSupport ψ := hComp.mul_left
  have hψSupp : tsupport ψ ⊆ P r := tsupport_mul_subset_right.trans hSupp
  have hTest := hw ψ hψ hψC hψSupp
  have hPatch : ∀ᵐ x ∂(μ r), x ∈ P r := ae_restrict_mem (P_open r).measurableSet
  have hL : (∫ x, v x * ψ x ∂(μ r)) = ∫ x, c x * v x * φ x ∂(μ r) := by
    apply integral_congr_ae
    filter_upwards [hPatch] with x hx
    change v x * (c₀ x * φ x) = c x * v x * φ x
    rw [(hLocal x hx.1).eq_of_nhds]
    ring
  have hR' : (∫ x, u x * d ψ i x ∂(μ r)) =
      ∫ x, c x * u x * d φ i x + d c i x * u x * φ x ∂(μ r) := by
    apply integral_congr_ae
    filter_upwards [hPatch] with x hx
    have h := hLocal x hx.1
    have hDer := congrArg (fun D : X →L[ℝ] ℝ => D (b i)) (h.fderiv_eq (𝕜 := ℝ))
    change u x * fderiv ℝ (fun z => c₀ z * φ z) x (b i) = _
    rw [fderiv_fun_mul (hc₀.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, hDer, h.eq_of_nhds, d]
    ring
  have hPairφ := test_memLp (r := r) hφ hComp
  have hPairD := test_deriv_memLp (r := r) hφ hComp i
  have hRS : (∫ x, u x * d ψ i x ∂(μ r)) =
      (∫ x, c x * u x * d φ i x ∂(μ r)) + ∫ x, d c i x * u x * φ x ∂(μ r) :=
    hR'.trans (integral_add (hcu.integrable_mul hPairD) (hdu.integrable_mul hPairφ))
  have hOut : (∫ x, (c x * v x + d c i x * u x) * φ x ∂(μ r)) =
      (∫ x, c x * v x * φ x ∂(μ r)) + ∫ x, d c i x * u x * φ x ∂(μ r) := by
    simp only [add_mul]
    exact integral_add (hcv.integrable_mul hPairφ) (hdu.integrable_mul hPairφ)
  rw [hL, hRS] at hTest
  rw [hOut]
  linarith

private theorem integrate_test_sum {r : ℝ} {N : ℕ} {f : Fin N → X → ℝ} {φ : X → ℝ}
    (hf : ∀ j, MemLp (f j) 2 (μ r)) (hφ : MemLp φ 2 (μ r)) :
    (∫ x, (∑ j : Fin N, f j x) * φ x ∂(μ r)) =
      ∑ j : Fin N, ∫ x, f j x * φ x ∂(μ r) := by
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ (fun j _ => (hf j).integrable_mul hφ)

private theorem finite_product {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (N : ℕ) (M U V : Fin N → X → ℝ) (i : Fin 4)
    (hM : ∀ j, ContDiffOn ℝ ∞ (M j) (B R))
    (hU : ∀ j, MemLp (U j) 2 (μ r) ∧ MemLp (V j) 2 (μ r) ∧ WD r (U j) (V j) i) :
    let product := fun x : X => ∑ j, M j x * U j x;
    let deriv := fun x : X => ∑ j : Fin N, (M j x * V j x + d (M j) i x * U j x);
    MemLp product 2 (μ r) ∧ MemLp deriv 2 (μ r) ∧ WD r product deriv i := by
  intro product deriv
  let a (j : Fin N) (x : X) := M j x * U j x
  let c (j : Fin N) (x : X) := M j x * V j x + d (M j) i x * U j x
  have h (j : Fin N) : MemLp (a j) 2 (μ r) ∧ MemLp (c j) 2 (μ r) ∧ WD r (a j) (c j) i :=
    one_product hr hR (hM j) (hU j).1 (hU j).2.1 (hU j).2.2
  refine ⟨memLp_finsetSum Finset.univ (fun j _ => (h j).1),
    memLp_finsetSum Finset.univ (fun j _ => (h j).2.1), ?_⟩
  intro φ hφ hComp hSupp
  change (∫ x, (∑ j : Fin N, c j x) * φ x ∂(μ r)) =
    -(∫ x, (∑ j : Fin N, a j x) * d φ i x ∂(μ r))
  rw [integrate_test_sum (fun j => (h j).2.1) (test_memLp hφ hComp),
    integrate_test_sum (fun j => (h j).1) (test_deriv_memLp hφ hComp i)]
  calc
    _ = ∑ j : Fin N, -(∫ x, a j x * d φ i x ∂(μ r)) :=
      Finset.sum_congr rfl (fun j _ => (h j).2.2 φ hφ hComp hSupp)
    _ = _ := Finset.sum_neg_distrib (fun j : Fin N => ∫ x, a j x * d φ i x ∂(μ r))

theorem same_positive_half_jets_obey_the_exact_finite_smooth_product_rule :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let normal : Fin 4 := 3;
  let t := fun x : E4 => inner ℝ x (b normal);
  let d := fun (v : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ v x (b i);
  ∀ (r R : ℝ), 0 < r → r < R →
    let P := Metric.ball (0 : E4) r ∩ {x : E4 | 0 < t x};
    let μ := (volume : Measure E4).restrict P;
    let WD := fun (v w : E4 → ℝ) (i : Fin 4) =>
      ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ P →
        (∫ x : E4, w x * φ x ∂μ) = -(∫ x : E4, v x * d φ i x ∂μ);
    ∀ (N : ℕ) (M U V : Fin N → E4 → ℝ) (i : Fin 4),
      (∀ j, ContDiffOn ℝ ∞ (M j) (Metric.ball (0 : E4) R)) →
      (∀ j, MemLp (U j) 2 μ ∧ MemLp (V j) 2 μ ∧ WD (U j) (V j) i) →
      let product := fun x : E4 => ∑ j, M j x * U j x;
      let deriv := fun x : E4 => ∑ j : Fin N, (M j x * V j x + d (M j) i x * U j x);
      MemLp product 2 μ ∧ MemLp deriv 2 μ ∧ WD product deriv i := by
  intro E4 b₀ normal₀ t₀ d₀ r R hr hR P₀ μ₀ WD₀ N M U V i hM hU
  exact finite_product hr hR N M U V i hM hU

run_cmd recordBoundary "SAME_ALL_DIRECTION_FINITE_LEIBNIZ"

end KnotHolonomy.ProofExecution20261113.OriginalPositiveHalfWeakDirectionalJetHasFiniteSmoothProductRule
