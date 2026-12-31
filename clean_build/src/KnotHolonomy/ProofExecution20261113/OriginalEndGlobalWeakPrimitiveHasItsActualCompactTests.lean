import KnotHolonomy.ProofExecution20261113.OriginalEndPhysicalWeakTestsHaveTheirActualChartApproximation
import KnotHolonomy.ProofExecution20261113.OriginalEndLogCutoffHasItsActualFiniteSmoothChartPartition

noncomputable section
open Set Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration DiagonalCutoff ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndGlobalWeakPrimitiveHasItsActualCompactTests

def ExpectedWholeB2443 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    let c := fun j : ℕ => nativeCutoff K (nativeCutoffWidth K j)
    let grad := fun (φ : P → ℝ) (q : P) => (WithLp.toLp 2
      (fun i : Fin 3 => mfderiv (𝓡 3) 𝓘(ℝ,ℝ) φ q (e q i)) : E)
    ∀ (u : Lp E 2 μ) (f : C(S3,ℝ)),
      (∀ q : P, ∃ C : OriginalEndConeHasItsActualFiniteRegularAndAxisCover.RegularChartData K n hn q,
        let O := Metric.ball (0 : E) (C.r / 2)
        let ν := (volume : Measure E).restrict O
        let chart := extChartAt (𝓡 3) q
        let z := fun w : E => chart q + C.L w
        let point := fun w : E => chart.symm (z w)
        ∃ uc : Lp E 2 ν,
          (∀ᵐ w ∂ν, ∀ i : Fin 3, uc w i = ∑ j : Fin 3,
            u (point w) j * g.tensor (point w)
              (mfderiv 𝓘(ℝ,E) (𝓡 3) chart.symm (z w) (C.L (basis i))) (e (point w) j)) ∧
          ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
            ∀ i : Fin 3,
              Integrable (fun w => f (point w).val * fderiv ℝ φ w (basis i)) ν ∧
              Integrable (fun w => uc w i * φ w) ν ∧
              (∫ w, f (point w).val * fderiv ℝ φ w (basis i) ∂ν) =
                -(∫ w, uc w i * φ w ∂ν)) →
      ∀ j, ∃ (φ : ℕ → P → ℝ) (v : ℕ → Lp E 2 μ) (w : Lp E 2 μ),
        (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (φ k) ∧ HasCompactSupport (φ k)) ∧
        (∀ k, ⇑(v k) =ᵐ[μ] grad (φ k)) ∧
        (⇑w =ᵐ[μ] fun q => c j q • u q + f q.val • grad (c j) q) ∧
        Tendsto v atTop (𝓝 w)

open OriginalEndPhysicalWeakTestsHaveTheirActualChartApproximation (the_same_original_end_physical_weak_tests_have_their_actual_chart_approximation)
open OriginalEndLogCutoffHasItsActualFiniteSmoothChartPartition (the_same_original_end_log_cutoff_has_its_actual_finite_smooth_chart_partition)

open OriginalEndConeHasItsActualFiniteRegularAndAxisCover (regularDomain)
open private regular_domain_open from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem the_original_end_global_weak_primitive_has_its_actual_compact_tests :
    ExpectedWholeB2443 := by
  classical
  intro K n hnPos hn P E μ g e basis c grad u f hLocal
  choose C hChart using hLocal
  choose uc hRead hWeak using hChart
  let V (q : P) := regularDomain q (C q).L ((C q).r / 8)
  have hOpen (q : P) : IsOpen (V q) := regular_domain_open q (C q).L ((C q).r / 8)
  have hCover (q : P) : q ∈ V q := by
    have hr : 0 < (C q).r := (C q).estimate.1
    refine ⟨mem_extChartAt_source q, ?_⟩
    change (C q).L.symm (extChartAt (𝓡 3) q q - extChartAt (𝓡 3) q q) ∈
      Metric.ball (0 : E) ((C q).r / 8)
    simp only [sub_self, map_zero, Metric.mem_ball, dist_self]
    exact div_pos hr (by norm_num)
  have hf : Continuous (fun p : P => f p.val) := f.continuous.comp continuous_subtype_val
  intro j
  obtain ⟨s, η, hη, _, _, hPartition⟩ :=
    the_same_original_end_log_cutoff_has_its_actual_finite_smooth_chart_partition K n j V hOpen hCover
  have hApprox (q : ↥s) :=
    the_same_original_end_physical_weak_tests_have_their_actual_chart_approximation
      K n hnPos hn q.val (C q.val) (fun p : P => f p.val) u (uc q.val) hf (hRead q.val) (hWeak q.val)
      (η q.val) (hη q.val q.property).1 (hη q.val q.property).2.1
      ((hη q.val q.property).2.2.trans inter_subset_left)
  choose trial data target hSmooth hData hTarget hLimit using hApprox
  let φ (k : ℕ) : P → ℝ := ∑ q ∈ s.attach, trial q k
  let v (k : ℕ) : Lp E 2 μ := ∑ q ∈ s.attach, data q k
  let w : Lp E 2 μ := ∑ q ∈ s.attach, target q
  have hGrad (k : ℕ) (p : P) :
      grad (φ k) p = ∑ q ∈ s.attach, grad (trial q k) p := by
    have hDiff (q : ↥s) : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) (trial q k) p :=
      (hSmooth q k).1.mdifferentiableAt (by simp)
    let D (q : ↥s) : TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (trial q k) p
    let Dφ : TangentSpace (𝓡 3) p →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (φ k) p
    have hDeriv : Dφ = ∑ q ∈ s.attach, D q :=
      (HasMFDerivAt.sum (fun q _ => (hDiff q).hasMFDerivAt)).mfderiv
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).injective
    funext i
    change mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (φ k) p (e p i) =
      (EuclideanSpace.proj (𝕜 := ℝ) i) (∑ q ∈ s.attach, grad (trial q k) p)
    rw [map_sum]
    change Dφ (e p i) = ∑ q ∈ s.attach, D q (e p i)
    rw [hDeriv, sum_apply]
  refine ⟨φ, v, w, ?_, ?_, ?_, tendsto_finsetSum s.attach (fun q _ => hLimit q)⟩
  · intro k
    exact ⟨contMDiff_finsetSum' (fun q _ => (hSmooth q k).1),
      HasCompactSupport.finset_sum (fun q _ => (hSmooth q k).2)⟩
  · intro k
    filter_upwards [Lp.coeFn_fun_finsetSum s.attach (fun q => data q k),
      (eventually_all_finset s.attach).mpr (fun q _ => hData q k)] with p hSum hAt
    calc
      v k p = ∑ q ∈ s.attach, data q k p := hSum
      _ = ∑ q ∈ s.attach, grad (trial q k) p := Finset.sum_congr rfl hAt
      _ = grad (φ k) p := (hGrad k p).symm
  · filter_upwards [Lp.coeFn_fun_finsetSum s.attach target,
      (eventually_all_finset s.attach).mpr (fun q _ => hTarget q)] with p hSum hAt
    calc
      w p = ∑ q ∈ s.attach, target q p := hSum
      _ = ∑ q ∈ s.attach, (η q.val p • u p + f p.val • grad (η q.val) p) :=
        Finset.sum_congr rfl hAt
      _ = c j p • u p + f p.val • grad (c j) p :=
        (Finset.sum_attach s (fun q : P => η q p • u p + f p.val • grad (η q) p)).trans
          (hPartition (fun p : P => f p.val) (⇑u) p)

end KnotHolonomy.ProofExecution20261113.OriginalEndGlobalWeakPrimitiveHasItsActualCompactTests
