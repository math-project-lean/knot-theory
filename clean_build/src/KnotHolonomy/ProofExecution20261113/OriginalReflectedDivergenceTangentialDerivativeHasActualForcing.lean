import KnotHolonomy.ProofExecution20261113.OriginalReflectedNormalFactorsActOnTheActualWeakJet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalReflectedDivergenceTangentialDerivativeHasActualForcing

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B981:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_56adf2aa427e_B981_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev t (x : E) := inner ℝ x (b n)
private abbrev sg (s : ℝ) : ℝ := if 0 < s then 1 else if s < 0 then -1 else 0
private abbrev a (x : E) := 1 - |t x|
private abbrev ball (r : ℝ) : Set E := Metric.ball 0 r
private abbrev μ (r : ℝ) : Measure E := (volume : Measure E).restrict (ball r)
private abbrev d (u : E → ℝ) (i : Fin 4) (x : E) := fderiv ℝ u x (b i)
private abbrev F (r : ℝ) := Lp ℝ 2 (μ r)

private def weak (r : ℝ) (u : E → ℝ) (g : Fin 4 → E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball r →
    ∀ i : Fin 4, (∫ x, g i x * φ x ∂(μ r)) = -(∫ x, u x * d φ i x ∂(μ r))

private def reflectValue (q : ℕ) (c : E → ℝ) (x : E) := a x ^ q * c x

private def reflectDerivative (q : ℕ) (c : E → ℝ) (i : Fin 4) (x : E) :=
  a x ^ q * d c i x - (q : ℝ)*a x^(q-1)*sg (t x)*inner ℝ (b i) (b n)*c x

private theorem actual_reflected_product {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (q : ℕ) (c : E → ℝ) (hc : ContDiffOn ℝ ∞ c (ball R))
    (u : F r) (g : Fin 4 → F r) (hw : weak r (u : E → ℝ) (fun i => (g i : E → ℝ))) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ x ∈ ball r, |reflectValue q c x| ≤ C) ∧
      MemLp (fun x => reflectValue q c x * u x) 2 (μ r) ∧
      (∀ i, MemLp (fun x => reflectValue q c x*g i x+reflectDerivative q c i x*u x) 2 (μ r)) ∧
      weak r (fun x => reflectValue q c x*u x)
        (fun i x => reflectValue q c x*g i x+reflectDerivative q c i x*u x) := by
  obtain ⟨_,C,hC,hBound,hProd⟩ :=
    OriginalReflectedNormalFactorsActOnTheActualWeakJet.the_reflected_normal_powers_have_their_exact_bounded_weak_product_rule
      r R q hr hR c hc
  exact ⟨C,hC,fun x hx => (hBound x hx).1,
    hProd u (fun i => (g i : E → ℝ)) (Lp.memLp u) (fun i => Lp.memLp (g i)) hw⟩

private theorem tangent_entry_zero {i : Fin 4} (hi : i ≠ n) : inner ℝ (b i) (b n) = 0 := by
  have ho := (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal
  have he : inner ℝ (b i) (b n) = if i = n then (1 : ℝ) else 0 := by
    simpa only [EuclideanSpace.basisFun_apply,b,S4StereographicMetric.basis] using (orthonormal_iff_ite.mp ho i n)
  exact he.trans (ite_eq_right hi)

private theorem mixed_test {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (i l : Fin 4) (x : E) :
    d (d φ i) l x = d (d φ l) i x := by
  have hGrad : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hf := (hGrad.differentiable (by decide) x).hasFDerivAt
  have hEval (i l : Fin 4) :
      d (d φ i) l x = fderiv ℝ (fderiv ℝ φ) x (b l) (b i) := by
    let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (b i)
    have he : fderiv ℝ (d φ i) x = ev.comp (fderiv ℝ (fderiv ℝ φ) x) :=
      (ev.hasFDerivAt.comp x hf).fderiv
    change (fderiv ℝ (d φ i) x) (b l) = _
    rw [he]
    rfl
  rw [hEval i l,hEval l i]
  exact (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (b l) (b i)

private theorem l2_coefficient_mul {r C : ℝ} {f v : E → ℝ}
    (hf : MemLp f 2 (μ r)) (hv : ContinuousOn v (ball r))
    (hBound : ∀ x ∈ ball r, |v x| ≤ C) :
    MemLp (fun x => v x * f x) 2 (μ r) := by
  apply (hf.norm.const_mul C).mono'
    ((hv.aestronglyMeasurable Metric.isOpen_ball.measurableSet).mul hf.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  change ‖v x*f x‖ ≤ C*‖f x‖
  rw [norm_mul,Real.norm_eq_abs (v x)]
  exact mul_le_mul_of_nonneg_right (hBound x hx) (norm_nonneg _)

private theorem integrable_test_mul {r : ℝ} {f φ : E → ℝ}
    (hf : MemLp f 2 (μ r)) (hφ : Continuous φ) (hK : HasCompactSupport φ) :
    Integrable (fun x => f x * φ x) (μ r) := by
  let _ : IsFiniteMeasure (μ r) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (hf.integrable (by norm_num)).mul_of_top_left (hφ.memLp_top_of_hasCompactSupport hK (μ r))

private theorem integral_double_sum {r : ℝ} (f : Fin 4 → Fin 4 → E → ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ r)) :
    (∫ x, ∑ i, ∑ j, f i j x ∂(μ r)) = ∑ i, ∑ j, ∫ x, f i j x ∂(μ r) := by
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hf i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum Finset.univ (fun j _ => hf i j)

run_cmd recordBoundary "ACTUAL_PRODUCT_SUPPLIER_AND_SMOOTH_TESTS"

theorem the_exact_original_reflected_weak_equation_differentiates_tangentially_with_its_actual_forcing :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let m : Measure E4 := volume;
  let W := fun (Ω : Set E4) (v : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict Ω)) =
        -(∫ x : E4, v x * d φ j x ∂(m.restrict Ω));
  let n : Fin 4 := 3;
  let t := fun x : E4 => inner ℝ x (b n);
  let sg := fun x : ℝ => if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0;
  ∀ (r R : ℝ), 0 < r → r < R →
    let Ω := Metric.ball (0 : E4) r;
    let μ := m.restrict Ω;
    let JetL2 := Lp ℝ 2 μ;
    let a := fun x : E4 => 1 - |t x|;
    ∀ (q : Fin 4 → Fin 4 → ℕ) (c : Fin 4 → Fin 4 → E4 → ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (c i j) (Metric.ball (0 : E4) R)) →
      let A := fun x i j => a x ^ q i j * c i j x;
      ∀ (ℓ : Fin 4), ℓ ≠ n →
        let At := fun x i j => a x ^ q i j * d (c i j) ℓ x;
        let Ati := fun i j x => a x ^ q i j * d (d (c i j) ℓ) i x -
          (q i j : ℝ) * a x ^ (q i j - 1) * sg (t x) * inner ℝ (b i) (b n) * d (c i j) ℓ x;
        ∀ (u f : E4 → ℝ) (fℓ : JetL2) (g : Fin 4 → JetL2) (H : Fin 4 → Fin 4 → JetL2),
          MemLp u 2 μ → MemLp f 2 μ →
          W Ω u (fun j x => g j x) →
          (∀ j, W Ω (g j) (fun i x => H i j x)) →
          (∀ i j, H i j = H j i) →
          (∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
            (∫ x : E4, fℓ x * φ x ∂μ) = -(∫ x : E4, f x * d φ ℓ x ∂μ)) →
          (∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
            (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, A x i j * g j x * d φ i x ∂μ) =
              -(∫ x : E4, f x * φ x ∂μ)) →
          let fnew := fun x : E4 => fℓ x -
            ∑ i : Fin 4, ∑ j : Fin 4, (Ati i j x * g j x + At x i j * H i j x);
          MemLp fnew 2 μ ∧ W Ω (g ℓ) (fun i x => H i ℓ x) ∧
          ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
            (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, A x i j * H j ℓ x * d φ i x ∂μ) =
              -(∫ x : E4, fnew x * φ x ∂μ) := by
  intro E4 basis d₀ m₀ W₀ n₀ t₀ sg₀ r R hr hR Ω μ₀ JetL2 a₀ q c hc A ℓ hℓ At Ati
    u f fℓ g H hu hf hUg hGH hSymm hfDeriv hEquation fnew
  have hn := tangent_entry_zero hℓ
  have hFlux (i j : Fin 4) :
      ∃ C : ℝ, (∀ x ∈ ball r, |A x i j| ≤ C) ∧
        ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball r →
          (∫ x, (A x i j*H ℓ j x+At x i j*g j x)*ψ x ∂(μ r)) =
            -(∫ x, A x i j*g j x*d ψ ℓ x ∂(μ r)) := by
    obtain ⟨C,_,hC,_,_,hw⟩ := actual_reflected_product hr hR (q i j) (c i j) (hc i j)
      (g j) (fun k => H k j) (hGH j)
    refine ⟨C,hC,?_⟩
    intro ψ hψ hK hS
    have hh := hw ψ hψ hK hS ℓ
    have ht (x : E) : reflectDerivative (q i j) (c i j) ℓ x = At x i j := by
      unfold reflectDerivative
      rw [hn,mul_zero,zero_mul,sub_zero]
    simp only [ht] at hh
    exact hh
  let term := fun i j x => Ati i j x*g j x+At x i j*H i j x
  have hDt (i j : Fin 4) : ContDiffOn ℝ ∞ (d (c i j) ℓ) (ball R) :=
    ((hc i j).fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hForcing (i j : Fin 4) :
      MemLp (fun x => At x i j*g j x) 2 (μ r) ∧ MemLp (term i j) 2 (μ r) ∧
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball r →
        (∫ x, term i j x*φ x ∂(μ r)) = -(∫ x, At x i j*g j x*d φ i x ∂(μ r)) := by
    obtain ⟨_,_,_,hBase,hD,hw⟩ := actual_reflected_product hr hR (q i j) (d (c i j) ℓ) (hDt i j)
      (g j) (fun k => H k j) (hGH j)
    have he : term i j =
        fun x => reflectValue (q i j) (d (c i j) ℓ) x*H i j x +
          reflectDerivative (q i j) (d (c i j) ℓ) i x*g j x :=
      funext fun x => add_comm _ _
    refine ⟨hBase,?_,?_⟩
    · rw [he]
      exact hD i
    · intro φ hφ hK hS
      rw [he]
      exact hw φ hφ hK hS i
  have htC : Continuous t := by
    have he : t = innerSL ℝ (b n) := by
      funext x
      exact real_inner_comm (b n) x
    rw [he]
    exact (innerSL ℝ (b n)).continuous
  have hCT : Continuous a := continuous_const.sub htC.abs
  have hCont (i j : Fin 4) : ContinuousOn (fun x => A x i j) (ball r) :=
    ((hCT.pow (q i j)).continuousOn.mul ((hc i j).continuousOn.mono (Metric.ball_subset_ball hR.le)))
  have hAH (i j : Fin 4) : MemLp (fun x => A x i j*H j ℓ x) 2 (μ r) := by
    obtain ⟨C,hC,_⟩ := hFlux i j
    exact l2_coefficient_mul (Lp.memLp (H j ℓ)) (hCont i j) hC
  have hSum : MemLp (fun x => ∑ i, ∑ j, term i j x) 2 (μ r) :=
    memLp_finsetSum Finset.univ (fun i _ => memLp_finsetSum Finset.univ (fun j _ => (hForcing i j).2.1))
  refine ⟨(Lp.memLp fℓ).sub hSum,hGH ℓ,?_⟩
  intro φ hφ hK hS
  have hdS (i : Fin 4) : tsupport (d φ i) ⊆ ball r :=
    (tsupport_fderiv_apply_subset ℝ (b i)).trans hS
  have hdK (i : Fin 4) : HasCompactSupport (d φ i) := hK.fderiv_apply ℝ (b i)
  have hdφ (i : Fin 4) : ContDiff ℝ ∞ (d φ i) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hOriginal : (∑ i, ∑ j, ∫ x, A x i j*g j x*d (d φ ℓ) i x ∂(μ r)) =
      ∫ x, fℓ x*φ x ∂(μ r) :=
    (hEquation (d φ ℓ) (hdφ ℓ) (hdK ℓ) (hdS ℓ)).trans (hfDeriv φ hφ hK hS).symm
  have hIntegrable (i j : Fin 4) : Integrable (fun x => term i j x*φ x) (μ r) :=
    integrable_test_mul (hForcing i j).2.1 hφ.continuous hK
  have hTerm (i j : Fin 4) :
      (∫ x, A x i j*H j ℓ x*d φ i x ∂(μ r)) =
        -(∫ x, A x i j*g j x*d (d φ ℓ) i x ∂(μ r)) + ∫ x, term i j x*φ x ∂(μ r) := by
    obtain ⟨_,_,hb⟩ := hFlux i j
    have hh := hb (d φ i) (hdφ i) (hdK i) (hdS i)
    have hD1 : Integrable (fun x => A x i j*H j ℓ x*d φ i x) (μ r) :=
      integrable_test_mul (hAH i j) (hdφ i).continuous (hdK i)
    have hD2 : Integrable (fun x => At x i j*g j x*d φ i x) (μ r) :=
      integrable_test_mul (hForcing i j).1 (hdφ i).continuous (hdK i)
    have hLeft : (fun x => (A x i j*H ℓ j x+At x i j*g j x)*d φ i x) =
        fun x => A x i j*H j ℓ x*d φ i x+At x i j*g j x*d φ i x := by
      funext x
      rw [hSymm ℓ j,add_mul]
    have hRight : (fun x => A x i j*g j x*d (d φ i) ℓ x) =
        fun x => A x i j*g j x*d (d φ ℓ) i x :=
      funext fun x => congrArg (fun y => A x i j*g j x*y) (mixed_test hφ i ℓ x)
    rw [hLeft,hRight,integral_add hD1 hD2] at hh
    have hFor := (hForcing i j).2.2 φ hφ hK hS
    linarith only [hh,hFor]
  have hSummed : (∫ x, (∑ i, ∑ j, term i j x)*φ x ∂(μ r)) =
      ∑ i, ∑ j, ∫ x, term i j x*φ x ∂(μ r) := by
    simp_rw [Finset.sum_mul]
    exact integral_double_sum _ hIntegrable
  have hF : (∫ x, fnew x*φ x ∂(μ r)) =
      (∫ x, fℓ x*φ x ∂(μ r)) - (∑ i, ∑ j, ∫ x, term i j x*φ x ∂(μ r)) := by
    have hI : Integrable (fun x => (∑ i, ∑ j, term i j x)*φ x) (μ r) :=
      integrable_test_mul hSum hφ.continuous hK
    have hFi : Integrable (fun x => fℓ x*φ x) (μ r) :=
      integrable_test_mul (Lp.memLp fℓ) hφ.continuous hK
    have he : (fun x => fnew x*φ x) =
        fun x => fℓ x*φ x-(∑ i, ∑ j, term i j x)*φ x := by
      funext x
      change (fℓ x-(∑ i, ∑ j, term i j x))*φ x = _
      exact sub_mul _ _ _
    rw [he,integral_sub hFi hI,hSummed]
  change (∑ i, ∑ j, ∫ x, A x i j*H j ℓ x*d φ i x ∂(μ r)) = -(∫ x, fnew x*φ x ∂(μ r))
  simp_rw [hTerm,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [hOriginal,hF]
  ring

run_cmd recordBoundary "ACTUAL_TANGENTIAL_EQUATION_AND_L2_FORCING"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalReflectedDivergenceTangentialDerivativeHasActualForcing
