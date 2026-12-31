import KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorDiskCutoffCatalogueHasItsActualFullDensity
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactVariationsHaveTheirActualGaugeRieszIsometry

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology Manifold ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open BoundaryTransport FixedConeBridge GaugeGeometry HolonomyPerturbation ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerPerturbations (SmoothConnection)
open KnotHolonomy.Dots.Development.SphereIntegration (patchedConeMeasure patchedConeFrame)
open BoundaryOrbifoldSobolev CobordismPerturbations FloerCriticalContracts FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open private compactCoreZero actualCompactNativeL2Readout_ae actual_compact_core_reads_matrix from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian

namespace KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2

set_option maxHeartbeats 1000000 in
theorem original_pointwise_compact_gradient_has_its_actual_test_support :
  ∀ {K : Representative} (ν : ℕ) (F : SmoothConnection K)
    (C : Set (Complement K)), IsCompact C →
    (∀ p ∉ C, ∀ u : TangentSpace (𝓡 3) p, F.val p u = 0) →
    HasCompactSupport (testNormSquare ν F) := by
  intro K ν F C hC hOff
  change IsCompact (closure (Function.support (testNormSquare ν F)))
  apply hC.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hC.isClosed
  intro p hp
  by_contra h
  exact hp (by simp [testNormSquare, hOff p h])

set_option maxHeartbeats 1000000 in
theorem original_compact_native_readout_has_its_own_signed_trace_pairing :
  ∀ {K : Representative} (ν ell : ℕ) (hν : 0 < (ν : ℝ))
    (R : SmoothConnection K) (F W : NativeCompactDirection K ν),
    let μ := patchedConeMeasure K (ν : ℝ)
    let e := actualCompactNativeL2Readout ν ell hν.ne' R
    Integrable (tracePairingDensity ν F.1 W.1) μ ∧
    ⟪e F,e W⟫_ℝ = (∫ p, tracePairingDensity ν F.1 W.1 p ∂μ) := by
  intro K ν ell hν R F W μ e
  let b := compactCoreZero ν ell hν.ne' R F
  have he := actualCompactNativeL2Readout_ae ν ell hν.ne' R F
  have hEq :
      originalWeakFirstTraceDensity ν (e F) W.1 =ᵐ[μ]
        tracePairingDensity ν F.1 W.1 := by
    filter_upwards [he] with p hp
    simp only [originalWeakFirstTraceDensity, tracePairingDensity]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hSlot : e F p i.succ = b.val p (patchedConeFrame K (ν : ℝ) 1 p i) := by
      have hi := congrArg (fun x : RealForm => x i.succ) hp
      refine hi.trans ?_
      fin_cases i <;> rfl
    have hMatrix := actual_compact_core_reads_matrix ν ell hν.ne' R F p
      (patchedConeFrame K (ν : ℝ) 1 p i)
    rw [hSlot, ← hMatrix] <;> rfl
  have hPair :=
    original_compact_test_inner_is_its_actual_signed_trace_integral ν ell hν.ne' R (e F) W
  exact ⟨hPair.1.congr hEq, hPair.2.trans (integral_congr_ae hEq)⟩

set_option maxHeartbeats 1000000 in
theorem original_compact_native_readout_enters_its_exact_L2Tangent :
  ∀ {K : Representative} (ν ell : ℕ) (hν : 0 < (ν : ℝ))
    (R : SmoothConnection K) (F : NativeCompactDirection K ν),
    actualCompactNativeL2Readout ν ell hν.ne' R F ∈
      l2TangentSubmodule K ν ell hν.ne' R 0 := by
  intro K ν ell hν R F
  rw [← actual_compact_test_closure_is_same_original_physical_tangent_zero ν ell hν.ne' R]
  exact Submodule.le_topologicalClosure _ ⟨F,rfl⟩

end KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2

open KnotHolonomy.FullContracts20261013.FloerPerturbations (Perturbation WeightedFamily)

namespace KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2
open KnotHolonomy.ProofExecution20261113.OriginalChosenBoundarySeriesIsItsActualNativeGradient
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open private actual_compact_metric_dominates_physical_read_norm from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian

set_option maxHeartbeats 1100000 in
theorem original_native_Riesz_pair_difference_is_bounded_by_its_true_parameter_difference :
  ∀ {K : Representative} (ν ell : ℕ) (hν : 0 < (ν : ℝ))
    (R A : SmoothConnection K) (Q : WeightedFamily K),
    ActualOriginalCompactFirstBudget ν Q →
    ∀ (p q : Perturbation) (G H : L2Tangent K ν ell hν.ne' R 0),
      ActualOriginalCompactFirstRead ν ell hν R Q p A G →
      ActualOriginalCompactFirstRead ν ell hν R Q q A H →
      ‖G-H‖ ≤ ‖p-q‖ := by
  intro K ν ell hν R A Q hQ p q G H hG hH
  let X := FixedCone.H K (ν : ℝ)
  let D := G - H
  let f : X →L[ℝ] ℝ := innerSL ℝ (D : X)
  let S := actualCompactNativeTestSubmodule ν ell hν.ne' R
  have hS : (S : Set X) ⊆ {x : X | ‖f x‖ ≤ ‖p-q‖ * ‖x‖} := by
    rintro _ ⟨W,rfl⟩
    let e := actualCompactNativeL2Readout ν ell hν.ne' R W
    change ‖⟪(D : X),e⟫_ℝ‖ ≤ ‖p-q‖ * ‖e‖
    change ‖⟪((G-H : L2Tangent K ν ell hν.ne' R 0) : X),e⟫_ℝ‖ ≤ ‖p-q‖ * ‖e‖
    rw [Submodule.coe_sub,inner_sub_left,hG W,hH W,Real.norm_eq_abs]
    calc
      _ ≤ actualPhysicalTestL2 ν W.1 * ‖p-q‖ :=
        actual_original_compact_first_rate_has_its_exact_parameter_tail ν Q hQ p q A W.1 W.2 0
      _ ≤ ‖e‖ * ‖p-q‖ :=
        mul_le_mul_of_nonneg_right (actual_compact_metric_dominates_physical_read_norm ν ell hν R W)
          (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hClosed : IsClosed {x : X | ‖f x‖ ≤ ‖p-q‖ * ‖x‖} :=
    isClosed_le f.continuous.norm (continuous_const.mul continuous_norm)
  have hm : (D : X) ∈ closure (S : Set X) := by
    have h := D.property
    change (D : X) ∈ l2TangentSubmodule K ν ell hν.ne' R 0 at h
    rw [← actual_compact_test_closure_is_same_original_physical_tangent_zero ν ell hν.ne' R] at h
    exact h
  have hd := closure_minimal hS hClosed hm
  change ‖⟪(D : X),(D : X)⟫_ℝ‖ ≤ ‖p-q‖ * ‖(D : X)‖ at hd
  rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _)] at hd
  change ‖D‖^2 ≤ ‖p-q‖ * ‖D‖ at hd
  change ‖D‖ ≤ ‖p-q‖
  by_cases h0 : ‖D‖ = 0
  · simp [h0]
  · rw [pow_two] at hd
    exact le_of_mul_le_mul_right hd (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

set_option maxHeartbeats 1100000 in
theorem original_native_coefficient_prefix_has_its_exact_abs_l1_tail :
  ∀ (p : Perturbation) (N : ℕ),
    ‖p - originalCoefficientPrefix p N‖ = ∑' j : ℕ, |p (j+N)| := by
  intro p N
  let d := p - originalCoefficientPrefix p N
  have hEval (i : ℕ) : d i = p i - (if i < N then p i else 0) := by
    calc
      d i = p i - originalCoefficientPrefix p N i :=
        (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i).map_sub p (originalCoefficientPrefix p N)
      _ = _ := by rw [originalCoefficientPrefix_apply]
  have hSum : HasSum (fun i : ℕ => |d i|) ‖d‖ := by
    simpa only [ENNReal.toReal_one,Real.rpow_one,Real.norm_eq_abs] using
      lp.hasSum_norm (p := (1 : ENNReal)) (by simp) d
  have hSmall : ∑ i ∈ Finset.range N, |d i| = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hEval i,if_pos (Finset.mem_range.mp hi),sub_self,abs_zero]
  have hLarge (j : ℕ) : |d (j+N)| = |p (j+N)| := by
    rw [hEval,if_neg (by omega),sub_zero]
  have hs := hSum.summable.sum_add_tsum_nat_add N
  rw [hSmall,zero_add] at hs
  change ‖d‖ = _
  calc
    _ = ∑' i, |d i| := hSum.tsum_eq.symm
    _ = ∑' i, |d (i+N)| := by simpa only [Nat.add_comm] using hs.symm
    _ = _ := tsum_congr hLarge

end KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2

def originalCompactTangentImage {K : Representative} (ν ell : ℕ) (hν : 0 < (ν : ℝ))
    (R : SmoothConnection K) (F : NativeCompactDirection K ν) :
    L2Tangent K ν ell hν.ne' R 0 :=
  ⟨actualCompactNativeL2Readout ν ell hν.ne' R F,
    original_compact_native_readout_enters_its_exact_L2Tangent ν ell hν R F⟩

private theorem original_compact_smooth_rate_identifies_its_native_Riesz_reads {K : Representative}
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R A : SmoothConnection K) (Q : WeightedFamily K)
    (hQ : ActualOriginalCompactFirstBudget ν Q) (p : Perturbation)
    (F : NativeCompactDirection K ν)
    (hRate : ∀ B : SmoothConnection K,
      Integrable (tracePairingDensity ν F.1 B) (patchedConeMeasure K (ν : ℝ)) ∧
      HasDerivAt (fun t : ℝ => seriesValue Q p (affineLine A B t))
        (∫ x, tracePairingDensity ν F.1 B x ∂patchedConeMeasure K (ν : ℝ)) 0) :
    ActualOriginalCompactFirstRead ν ell hν R Q p A (originalCompactTangentImage ν ell hν R F) := by
  intro W
  change ⟪actualCompactNativeL2Readout ν ell hν.ne' R F,
    actualCompactNativeL2Readout ν ell hν.ne' R W⟫_ℝ =
      originalSignedCompactFirstRate Q p A W.1 0
  calc
    _ = (∫ x, tracePairingDensity ν F.1 W.1 x ∂patchedConeMeasure K (ν : ℝ)) :=
      (original_compact_native_readout_has_its_own_signed_trace_pairing ν ell hν R F W).2
    _ = _ := (hRate W.1).2.unique
      (original_fixed_family_has_its_actual_compact_test_first_series_derivative ν Q hQ p A W.1 W.2 0).1

set_option maxHeartbeats 1500000 in
theorem original_finite_native_gradient_pair_gives_its_actual_two_compact_Riesz_reads :
  ∀ {K : Representative} (ν ell : ℕ) (hν : 0 < (ν : ℝ))
    (R A : SmoothConnection K) (g : SmoothGauge K) (Q : WeightedFamily K),
    ActualOriginalCompactFirstBudget ν Q →
    ∀ (p : Perturbation) (s : Finset ℕ) (ρ : ℕ → ℝ),
      (∀ i, i ∉ s → p i = 0) →
      (∀ i ∈ s, 0 < ρ i ∧ ρ i < 1 ∧
        ∀ z : ℂ, ‖z‖ ≤ 1 → ρ i ≤ ‖z‖ → (Q.generator i).disk_density.density z = 0) →
      let C : Set (Complement K) :=
        ⋃ i : ↥s, ⋃ j : Fin (Q.generator i.1).arity,
          (Q.generator i.1).tori.q j '' (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) (ρ i.1))
      IsCompact C ∧ ∃ F Fg : NativeCompactDirection K ν,
        (∀ x ∉ C, ∀ u : TangentSpace (𝓡 3) x, F.1.val x u = 0 ∧ Fg.1.val x u = 0) ∧
        ActualOriginalCompactFirstRead ν ell hν R Q p A (originalCompactTangentImage ν ell hν R F) ∧
        ActualOriginalCompactFirstRead ν ell hν (act g R) Q p (act g A)
          (originalCompactTangentImage ν ell hν (act g R) Fg) ∧
        ∀ (x : Complement K) (u : TangentSpace (𝓡 3) x),
          Fg.1.val x u = (g.val x : Matrix2) * F.1.val x u * ((g.val x)⁻¹ : SU2) := by
  intro K ν ell hν R A g Q hQ p s ρ hp hs C
  obtain ⟨hC,_,F,Fg,hOff,hRate,hRateg,hGauge⟩ :=
    the_original_finite_native_catalogue_has_its_actual_gauge_covariant_physical_gradient
      ν hν.ne' Q p s ρ hp hs A g
  let V : NativeCompactDirection K ν :=
    ⟨F, original_pointwise_compact_gradient_has_its_actual_test_support ν F C hC
      (fun x hx u => (hOff x hx u).1)⟩
  let Vg : NativeCompactDirection K ν :=
    ⟨Fg, original_pointwise_compact_gradient_has_its_actual_test_support ν Fg C hC
      (fun x hx u => (hOff x hx u).2)⟩
  exact ⟨hC,V,Vg,hOff,
    original_compact_smooth_rate_identifies_its_native_Riesz_reads ν ell hν R A Q hQ p V hRate,
    original_compact_smooth_rate_identifies_its_native_Riesz_reads ν ell hν (act g R) (act g A) Q hQ p Vg hRateg,
    hGauge⟩

end KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2

open KnotHolonomy.ProofExecution20261113.OriginalChosenBoundarySeriesIsItsActualNativeGradient
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)

namespace KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2

def OriginalNativeStrongPhysicalGradientPrefixPair {K : Representative}
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R A : SmoothConnection K) (g : SmoothGauge K)
    (Q : WeightedFamily K) (p : Perturbation) (ρ : ℕ → ℝ)
    (F Fg : ℕ → NativeCompactDirection K ν)
    (G : L2Tangent K ν ell hν.ne' R 0)
    (Gg : L2Tangent K ν ell hν.ne' (act g R) 0) : Prop :=
  ‖G‖ ≤ ‖p‖ ∧ ‖Gg‖ ≤ ‖p‖ ∧
  ActualOriginalCompactFirstRead ν ell hν R Q p A G ∧
  ActualOriginalCompactFirstRead ν ell hν (act g R) Q p (act g A) Gg ∧
  Tendsto (fun N => originalCompactTangentImage ν ell hν R (F N)) atTop (𝓝 G) ∧
  Tendsto (fun N => originalCompactTangentImage ν ell hν (act g R) (Fg N)) atTop (𝓝 Gg) ∧
  ∀ N : ℕ,
    let C : Set (Complement K) :=
      ⋃ i : ↥(Finset.range N), ⋃ j : Fin (Q.generator i.1).arity,
        (Q.generator i.1).tori.q j '' (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) (ρ i.1))
    IsCompact C ∧
    (∀ x ∉ C, ∀ u : TangentSpace (𝓡 3) x, (F N).1.val x u = 0 ∧ (Fg N).1.val x u = 0) ∧
    ActualOriginalCompactFirstRead ν ell hν R Q (originalCoefficientPrefix p N) A
      (originalCompactTangentImage ν ell hν R (F N)) ∧
    ActualOriginalCompactFirstRead ν ell hν (act g R) Q (originalCoefficientPrefix p N) (act g A)
      (originalCompactTangentImage ν ell hν (act g R) (Fg N)) ∧
    (∀ (x : Complement K) (u : TangentSpace (𝓡 3) x),
      (Fg N).1.val x u = (g.val x : Matrix2) * (F N).1.val x u * ((g.val x)⁻¹ : SU2)) ∧
    ‖G - originalCompactTangentImage ν ell hν R (F N)‖ ≤ ∑' j : ℕ, |p (j+N)| ∧
    ‖Gg - originalCompactTangentImage ν ell hν (act g R) (Fg N)‖ ≤ ∑' j : ℕ, |p (j+N)|

private theorem actualNativePrefix_tendsto_of_bound {E : Type*} [NormedAddCommGroup E]
    (p : Perturbation) (x : ℕ → E) (a : E)
    (h : ∀ N, ‖a - x N‖ ≤ ‖p - originalCoefficientPrefix p N‖) :
    Tendsto x atTop (𝓝 a) := by
  have hP : Tendsto (originalCoefficientPrefix p) atTop (𝓝 p) := by
    unfold originalCoefficientPrefix
    exact (lp.hasSum_single (p := (1 : ENNReal)) ENNReal.one_ne_top p).tendsto_sum_nat
  have hC : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
  have hT : Tendsto (fun N => ‖p - originalCoefficientPrefix p N‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hC.sub hP).norm
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.1 hT ε hε
  refine ⟨M,?_⟩
  intro N hN
  rw [dist_eq_norm,norm_sub_rev]
  exact (h N).trans_lt (by
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using hM N hN)

set_option maxHeartbeats 1400000 in
theorem the_actual_finite_native_physical_gradient_prefixes_converge_in_native_L2 :
  ∀ {K : Representative} (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R A : SmoothConnection K)
    (g : SmoothGauge K) (Q : WeightedFamily K) (p : Perturbation) (ρ : ℕ → ℝ),
    ActualOriginalCompactFirstBudget ν Q →
    (∀ i, 0 < ρ i ∧ ρ i < 1 ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ρ i ≤ ‖z‖ → (Q.generator i).disk_density.density z = 0) →
    ∃ (F Fg : ℕ → NativeCompactDirection K ν)
      (G : L2Tangent K ν ell hν.ne' R 0) (Gg : L2Tangent K ν ell hν.ne' (act g R) 0),
      OriginalNativeStrongPhysicalGradientPrefixPair ν ell hν R A g Q p ρ F Fg G Gg := by
  classical
  intro K ν ell hν R A g Q p ρ hQ hρ
  let q := originalCoefficientPrefix p
  have hz (N i : ℕ) (hi : i ∉ Finset.range N) : q N i = 0 := by
    change originalCoefficientPrefix p N i = 0
    rw [originalCoefficientPrefix_apply,if_neg (fun h => hi (Finset.mem_range.mpr h))]
  have hFinite (N : ℕ) := original_finite_native_gradient_pair_gives_its_actual_two_compact_Riesz_reads
    ν ell hν R A g Q hQ (q N) (Finset.range N) ρ (hz N) (fun i _ => hρ i)
  choose F Fg hOff hF hFg hConj using fun N => (hFinite N).2
  obtain ⟨G,⟨hGN,hGR⟩,_⟩ :=
    original_fixed_family_has_its_unique_actual_compact_closure_first_pair ν ell hν R A Q hQ p
  obtain ⟨Gg,⟨hGgN,hGgR⟩,_⟩ :=
    original_fixed_family_has_its_unique_actual_compact_closure_first_pair ν ell hν (act g R) (act g A) Q hQ p
  have hD (N : ℕ) :=
    original_native_Riesz_pair_difference_is_bounded_by_its_true_parameter_difference
      ν ell hν R A Q hQ p (q N) G (originalCompactTangentImage ν ell hν R (F N)) hGR (hF N)
  have hDg (N : ℕ) :=
    original_native_Riesz_pair_difference_is_bounded_by_its_true_parameter_difference
      ν ell hν (act g R) (act g A) Q hQ p (q N) Gg
        (originalCompactTangentImage ν ell hν (act g R) (Fg N)) hGgR (hFg N)
  refine ⟨F,Fg,G,Gg,hGN,hGgN,hGR,hGgR,actualNativePrefix_tendsto_of_bound p _ _ hD,
    actualNativePrefix_tendsto_of_bound p _ _ hDg,?_⟩
  intro N
  refine ⟨(hFinite N).1,hOff N,hF N,hFg N,hConj N,?_,?_⟩
  · exact (hD N).trans_eq (original_native_coefficient_prefix_has_its_exact_abs_l1_tail p N)
  · exact (hDg N).trans_eq (original_native_coefficient_prefix_has_its_exact_abs_l1_tail p N)

end KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactVariationsHaveTheirActualGaugeRieszIsometry
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorDiskCutoffCatalogueHasItsActualFullDensity

namespace KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2

def OriginalNativeWeakSignedL2GradientReads {K : Representative}
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R A : SmoothConnection K)
    (Q : WeightedFamily K) (p : Perturbation) (G : L2Tangent K ν ell hν.ne' R 0) : Prop :=
  ∀ W : NativeCompactDirection K ν,
    let μ := patchedConeMeasure K (ν : ℝ)
    let ρ := originalWeakFirstTraceDensity ν (G : FixedCone.H K (ν : ℝ)) W.1
    Integrable ρ μ ∧
    ⟪(G : FixedCone.H K (ν : ℝ)), actualCompactNativeL2Readout ν ell hν.ne' R W⟫_ℝ =
      (∫ x, ρ x ∂μ) ∧
    HasDerivAt (fun t : ℝ => seriesValue Q p (affineLine A W.1 t)) (∫ x, ρ x ∂μ) 0

private theorem original_compact_first_read_has_its_actual_signed_L2_integral {K : Representative}
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R A : SmoothConnection K)
    (Q : WeightedFamily K) (hQ : ActualOriginalCompactFirstBudget ν Q) (p : Perturbation)
    (G : L2Tangent K ν ell hν.ne' R 0)
    (hG : ActualOriginalCompactFirstRead ν ell hν R Q p A G) :
    OriginalNativeWeakSignedL2GradientReads ν ell hν R A Q p G := by
  intro W
  have h := original_compact_test_inner_is_its_actual_signed_trace_integral ν ell hν.ne' R
    (G : FixedCone.H K (ν : ℝ)) W
  refine ⟨h.1,h.2,?_⟩
  rw [← h.2,hG W]
  exact (original_fixed_family_has_its_actual_compact_test_first_series_derivative
    ν Q hQ p A W.1 W.2 0).1

private theorem original_strong_prefix_pair_intertwines_the_actual_completed_gauge {K : Representative}
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R A : SmoothConnection K) (g : SmoothGauge K)
    (Q : WeightedFamily K) (p : Perturbation) (ρ : ℕ → ℝ)
    (F Fg : ℕ → NativeCompactDirection K ν)
    (G : L2Tangent K ν ell hν.ne' R 0)
    (Gg : L2Tangent K ν ell hν.ne' (act g R) 0)
    (Φ : OriginalCompactGaugeTangent K ν ell hν R ≃ₗᵢ[ℝ]
      OriginalCompactGaugeTangent K ν ell hν (act g R))
    (hΦ : OriginalCompactGaugeIsometryReads ν ell hν R g Φ)
    (hP : OriginalNativeStrongPhysicalGradientPrefixPair ν ell hν R A g Q p ρ F Fg G Gg) :
    (∀ N, Φ (originalCompactTangentImage ν ell hν R (F N)) =
      originalCompactTangentImage ν ell hν (act g R) (Fg N)) ∧ Φ G = Gg := by
  rcases hP with ⟨_,_,_,_,hF,hFg,hEach⟩
  have hFiniteGauge (N : ℕ) : originalCompactGaugeDirection ν g (F N) = Fg N := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    apply ContinuousLinearMap.ext
    intro u
    exact (originalCompactGaugeDirection_reads_same_matrix ν g (F N) x u).trans
      (((hEach N).2.2.2.2.1 x u).symm)
  have hMap (N : ℕ) : Φ (originalCompactTangentImage ν ell hν R (F N)) =
      originalCompactTangentImage ν ell hν (act g R) (Fg N) := by
    change Φ (originalCompactGaugeTestVector ν ell hν R (F N)) =
      originalCompactGaugeTestVector ν ell hν (act g R) (Fg N)
    exact (hΦ.1 (F N)).trans
      (congrArg (originalCompactGaugeTestVector ν ell hν (act g R)) (hFiniteGauge N))
  refine ⟨hMap,?_⟩
  have hL := (Φ.continuous.tendsto G).comp hF
  have hFF : (fun N => Φ (originalCompactTangentImage ν ell hν R (F N))) =
      fun N => originalCompactTangentImage ν ell hν (act g R) (Fg N) := funext hMap
  change Tendsto (fun N => Φ (originalCompactTangentImage ν ell hν R (F N))) atTop (𝓝 (Φ G)) at hL
  rw [hFF] at hL
  exact tendsto_nhds_unique hL hFg

set_option maxHeartbeats 1800000 in
theorem the_same_original_interior_catalogue_has_its_strong_physical_L2_gradient_and_completed_gauge :
  ∀ (K : Representative), ∃ (Gs : ℕ → IntrinsicGenerator K) (ρ : ℕ → ℝ),
    (∀ i, 0 < ρ i ∧ ρ i < 1 ∧
      ContDiff ℝ ∞ (Gs i).disk_density.density ∧ HasCompactSupport (Gs i).disk_density.density ∧
      tsupport (Gs i).disk_density.density ⊆ Metric.ball (0 : ℂ) 1 ∧
      (∀ z : ℂ, ρ i ≤ ‖z‖ → (Gs i).disk_density.density z = 0) ∧
      (∫ z in Metric.closedBall (0 : ℂ) 1, (Gs i).disk_density.density z) = 1) ∧
    (∀ P : WeightedFamily K, P.generator = Gs → CylinderDensityGoal P) ∧
    ∀ (ν : ℕ) (hν : 0 < (ν : ℝ)),
      let P₀ : WeightedFamily K := ⟨Gs,fun _ => 1,fun _ => zero_lt_one⟩
      ∃ (Q : WeightedFamily K) (T : Perturbation →L[ℝ] Perturbation),
        Q.generator = Gs ∧ (∀ i, 1 ≤ Q.weight i) ∧
        ActualOriginalCompactFirstBudget ν Q ∧ ActualOriginalWeightedSeriesFirstFour Q ∧
        ‖T‖ ≤ 1 ∧ (∀ p i, coefficient P₀ (T p) i = coefficient Q p i) ∧
        (∀ p D, seriesValue P₀ (T p) D = seriesValue Q p D) ∧
        ∀ (ell : ℕ) (R : SmoothConnection K) (g : SmoothGauge K),
          ∃ Φ : OriginalCompactGaugeTangent K ν ell hν R ≃ₗᵢ[ℝ]
              OriginalCompactGaugeTangent K ν ell hν (act g R),
            OriginalCompactGaugeIsometryReads ν ell hν R g Φ ∧
            ∀ (A : SmoothConnection K) (p : Perturbation),
              ∃ (F Fg : ℕ → NativeCompactDirection K ν)
                (G : L2Tangent K ν ell hν.ne' R 0) (Gg : L2Tangent K ν ell hν.ne' (act g R) 0),
                OriginalNativeStrongPhysicalGradientPrefixPair ν ell hν R A g Q p ρ F Fg G Gg ∧
                OriginalNativeWeakSignedL2GradientReads ν ell hν R A Q p G ∧
                OriginalNativeWeakSignedL2GradientReads ν ell hν (act g R) (act g A) Q p Gg ∧
                (∀ N, Φ (originalCompactTangentImage ν ell hν R (F N)) =
                  originalCompactTangentImage ν ell hν (act g R) (Fg N)) ∧ Φ G = Gg := by
  classical
  intro K
  obtain ⟨Gs,hGs,_,hDensity⟩ := the_original_interior_disk_catalogue_has_its_actual_full_density K
  choose ρ hρ using hGs
  refine ⟨Gs,ρ,hρ,fun P h => (hDensity P h).1,?_⟩
  intro ν hν P₀
  obtain ⟨Q,T,hSame,hBig,hQ,hT,hCoeff,hValue,_⟩ :=
    the_original_same_catalogue_has_its_full_compact_weak_first_variation K ν hν P₀
  have hG : Q.generator = Gs := hSame
  have hFour := (same_native_dominating_weights_supply_all_four_series_clauses ν Q hQ).1
  have hCollar (i : ℕ) : 0 < ρ i ∧ ρ i < 1 ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ρ i ≤ ‖z‖ → (Q.generator i).disk_density.density z = 0 := by
    rcases hρ i with ⟨h0,h1,_,_,_,hV,_⟩
    refine ⟨h0,h1,fun z _ hz => ?_⟩
    rw [hG]
    exact hV z hz
  refine ⟨Q,T,hG,hBig,hQ,hFour,hT,hCoeff,hValue,?_⟩
  intro ell R g
  obtain ⟨Φ,hΦ⟩ := the_original_compact_adjoint_has_its_actual_L2_isometry ν ell hν R g
  refine ⟨Φ,hΦ,?_⟩
  intro A p
  obtain ⟨F,Fg,G,Gg,hP⟩ :=
    the_actual_finite_native_physical_gradient_prefixes_converge_in_native_L2 ν ell hν R A g Q p ρ hQ hCollar
  exact ⟨F,Fg,G,Gg,hP,
    original_compact_first_read_has_its_actual_signed_L2_integral ν ell hν R A Q hQ p G hP.2.2.1,
    original_compact_first_read_has_its_actual_signed_L2_integral ν ell hν (act g R) (act g A) Q hQ p Gg hP.2.2.2.1,
    original_strong_prefix_pair_intertwines_the_actual_completed_gauge ν ell hν R A g Q p ρ
      F Fg G Gg Φ hΦ hP⟩

end KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2
