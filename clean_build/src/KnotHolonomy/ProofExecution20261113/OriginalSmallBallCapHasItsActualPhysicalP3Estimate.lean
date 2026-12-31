import KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualVolumeAndLp
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualSmallCapPartition
import KnotHolonomy.ProofExecution20261113.OriginalSmallBallCapReturnsItsActualFirstCovectorJet

noncomputable section

open Set MeasureTheory
open scoped _root_.Topology ContDiff BigOperators ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
namespace KnotHolonomy.ProofExecution20261113.OriginalSmallBallCapHasItsActualPhysicalP3Estimate

open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 V)
open OriginalNormalizedBallCapCarriesItsActualCovectorCurl (physicalDir physicalCurl)
open OriginalNormalizedBallCapCarriesItsActualDivergence (physicalDiv)
open OriginalUnitBallHasItsActualSmallCapPartition (BoundaryPatch boundaryPatchBounds chartOpen)
open OriginalSmoothBallCapSuppliesItsActualPhysicalP3Rows (smoothSupportedNormalZero)

def physicalBallVolume : Measure E4 :=
  (volume : Measure E4).restrict (Metric.ball (0 : E4) 1)

def physicalP3Norm (f : E4 → V) : ℝ :=
  (eLpNorm f 3 physicalBallVolume).toReal

def physicalFirstJet (a : Fin 4 → E4 → V) (l k : Fin 4) (x : E4) : V :=
  fderiv ℝ (a k) x (physicalDir l)

def physicalValueNorm (a : Fin 4 → E4 → V) : ℝ :=
  ∑ i : Fin 4, physicalP3Norm (a i)

def physicalJetNorm (J : Fin 4 → Fin 4 → E4 → V) : ℝ :=
  ∑ l : Fin 4, ∑ k : Fin 4, physicalP3Norm (J l k)


open Filter Function
open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E E3 half atBoundary flatBasis)
open OriginalNormalizedBallCapCarriesItsActualCovectorCurl (flatDir jacobian pullbackValue)
open OriginalNormalizedBallCapHasItsActualInverseAndPasting
  (chartDomain normalizedReturn the_same_normalized_ball_cap_has_its_two_smooth_inverse_rows
    the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return
    the_actual_normalized_cap_inverse_has_its_paired_compact_derivative_bounds)
open OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary
  (normalizedCollar actualPullbackMetric actualPullbackVolume actualConormalMatrix)
open OriginalUnitBallHasItsActualSmallCapPartition (coord)
open OriginalHalfSpaceAbsorbsItsActualP3CoefficientDefect
  (halfVolume HalfLp Values Jets the_actual_half_space_physical_p3_estimate_uses_the_same_normal_zero_graph)
open OriginalSmoothBallCapSuppliesItsActualPhysicalP3Rows
  (pastedValue pastedJet pastedDiv pastedCurl pastedLower pastedPrincipal pastedJacobian)
open OriginalSmallBallCapReturnsItsActualFirstCovectorJet (inverseCoefficient)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem norm_restrict_supported {X : Type*} [MeasurableSpace X]
    {m : Measure X} {S : Set X} {f : X → V} (hS : MeasurableSet S)
    (hf : Function.support f ⊆ S) :
    lpNorm f 3 (m.restrict S) = lpNorm f 3 m := by
  change (eLpNorm f 3 (m.restrict S)).toReal = (eLpNorm f 3 m).toReal
  have h := eLpNorm_indicator_eq_eLpNorm_restrict (f := f) (p := 3) (μ := m) hS
  rw [indicator_eq_self.2 hf] at h
  exact congrArg ENNReal.toReal h.symm

private theorem norm_of_representative {X : Type*} [MeasurableSpace X]
    {m : Measure X} {f : X → V} {u : Lp V 3 m}
    (h : (fun x => u x) =ᵐ[m] f) : lpNorm f 3 m = ‖u‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae h]
  rfl

private theorem norm_transport {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {n : Measure Y} {F : X → Y}
    (T : Lp V 3 n → Lp V 3 m)
    (hF : Measure.QuasiMeasurePreserving F m n)
    (hRead : ∀ u, (fun x => T u x) =ᵐ[m] fun x => u (F x))
    (hNorm : ∀ u, ‖T u‖ ≤ 2 * ‖u‖) {f : Y → V} (hf : MemLp f 3 n) :
    MemLp (f ∘ F) 3 m ∧ lpNorm (f ∘ F) 3 m ≤ 2 * lpNorm f 3 n := by
  let u := hf.toLp f
  have h := (hRead u).trans (hF.ae_eq_comp hf.coeFn_toLp)
  exact ⟨MemLp.ae_eq h (Lp.memLp (T u)), by
    rw [norm_of_representative h, norm_of_representative (u := u) hf.coeFn_toLp]
    exact hNorm u⟩

private theorem lpNorm_dominated {X : Type*} [MeasurableSpace X]
    {m : Measure X} {f : X → V} {g : X → ℝ}
    (hf : MemLp f 3 m) (hg : MemLp g 3 m)
    (h : ∀ᵐ x ∂m, ‖f x‖ ≤ g x) : lpNorm f 3 m ≤ lpNorm g 3 m := by
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real hf.aestronglyMeasurable h)

private theorem lpNorm_finite_sum_le {X ι G : Type*} [MeasurableSpace X] [Fintype ι]
    [NormedAddCommGroup G] {m : Measure X} {f : ι → X → G}
    (hf : ∀ i, MemLp (f i) 3 m) :
    lpNorm (∑ i, f i) 3 m ≤ ∑ i, lpNorm (f i) 3 m := by
  change (eLpNorm (∑ i, f i) 3 m).toReal ≤ ∑ i, (eLpNorm (f i) 3 m).toReal
  rw [← ENNReal.toReal_sum (fun i _ => (hf i).eLpNorm_ne_top)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun i _ => (hf i).eLpNorm_ne_top))
    (eLpNorm_sum_le (by norm_num : 1 ≤ (3 : ℝ≥0∞)))

private theorem lpNorm_two_le {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    {m : Measure X} {f g : X → G} (hf : MemLp f 3 m) (hg : MemLp g 3 m) :
    lpNorm (f + g) 3 m ≤ lpNorm f 3 m + lpNorm g 3 m := by
  change (eLpNorm (f + g) 3 m).toReal ≤ (eLpNorm f 3 m).toReal + (eLpNorm g 3 m).toReal
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num : 1 ≤ (3 : ℝ≥0∞)))

private theorem real_norm_sum {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {m : Measure X} (f : ι → X → V) (h : ∀ i, MemLp (f i) 3 m)
    (c : ℝ) (hc : 0 ≤ c) :
    MemLp (fun x => ∑ i, c * ‖f i x‖) 3 m ∧
    lpNorm (fun x => ∑ i, c * ‖f i x‖) 3 m ≤ ∑ i, c * lpNorm (f i) 3 m := by
  let g (i : ι) : X → ℝ := c • (fun x => ‖f i x‖)
  have hg (i : ι) : MemLp (g i) 3 m := (h i).norm.const_smul c
  refine ⟨memLp_finsetSum Finset.univ (fun i _ => hg i), ?_⟩
  have hsum := lpNorm_finite_sum_le hg
  have hEq : (fun x => ∑ i, c * ‖f i x‖) = ∑ i, g i := by
    funext x
    simp only [Finset.sum_apply, g, Pi.smul_apply, smul_eq_mul]
  rw [hEq]
  refine hsum.trans (Finset.sum_le_sum fun i _ => ?_)
  change (eLpNorm (g i) 3 m).toReal ≤ c * (eLpNorm (f i) 3 m).toReal
  rw [show g i = c • (fun x => ‖f i x‖) from rfl, eLpNorm_const_smul,
    eLpNorm_norm _ (h i).aestronglyMeasurable, ENNReal.toReal_mul]
  rw [toReal_enorm, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem norm_weighted_sum {ι : Type*} [Fintype ι]
    (f : ι → V) (b : ι → ℝ) (c : ℝ) (h : ∀ i, |b i| ≤ c) :
    ‖∑ i, b i • f i‖ ≤ ∑ i, c * ‖f i‖ := by
  refine (norm_sum_le Finset.univ (fun i => b i • f i)).trans ?_
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

private theorem physical_section_rows {K : Set E4} {a : Fin 4 → E4 → V}
    (hK : IsCompact K) (ha : smoothSupportedNormalZero a K) :
    (∀ i, MemLp (a i) 3 physicalBallVolume ∧ Function.support (a i) ⊆ K) ∧
    (∀ l k, MemLp (physicalFirstJet a l k) 3 physicalBallVolume ∧
      Function.support (physicalFirstJet a l k) ⊆ K) ∧
    (∀ l k, MemLp (physicalCurl a l k) 3 physicalBallVolume ∧
      Function.support (physicalCurl a l k) ⊆ K) ∧
    MemLp (physicalDiv a) 3 physicalBallVolume ∧ Function.support (physicalDiv a) ⊆ K := by
  have hValue (i : Fin 4) : MemLp (a i) 3 physicalBallVolume ∧ Function.support (a i) ⊆ K := by
    have hSup := (ha.1 i).2
    have hm : MemLp (a i) 3 (volume : Measure E4) :=
      (ha.1 i).1.continuous.memLp_of_hasCompactSupport
        (hK.of_isClosed_subset isClosed_closure hSup)
    exact ⟨hm.restrict _, subset_closure.trans hSup⟩
  have hJet (l k : Fin 4) :
      MemLp (physicalFirstJet a l k) 3 physicalBallVolume ∧
        Function.support (physicalFirstJet a l k) ⊆ K := by
    have hSup : tsupport (physicalFirstJet a l k) ⊆ K :=
      (tsupport_fderiv_apply_subset ℝ (physicalDir l)).trans (ha.1 k).2
    have hContinuous : Continuous (physicalFirstJet a l k) :=
      ((ha.1 k).1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hm : MemLp (physicalFirstJet a l k) 3 (volume : Measure E4) :=
      hContinuous.memLp_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure hSup)
    exact ⟨hm.restrict _, subset_closure.trans hSup⟩
  have hZ (l k : Fin 4) {x : E4} (hx : x ∉ K) : physicalFirstJet a l k x = 0 :=
    Function.notMem_support.1 (fun h => hx ((hJet l k).2 h))
  refine ⟨hValue, hJet, ?_, ?_, ?_⟩
  · intro l k
    refine ⟨(hJet l k).1.sub (hJet k l).1, ?_⟩
    intro x hx
    by_contra hNot
    exact (Function.mem_support.1 hx) (sub_eq_zero.mpr ((hZ l k hNot).trans (hZ k l hNot).symm))
  · exact memLp_finsetSum Finset.univ (fun k _ => (hJet k k).1)
  · intro x hx
    by_contra hNot
    exact (Function.mem_support.1 hx) (Finset.sum_eq_zero fun k _ => hZ k k hNot)

private theorem norm_flat_basis (i : Fin 4) : ‖flatBasis i‖ = 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [flatBasis, Prod.norm_def]
  · change ‖((0 : ℝ), EuclideanSpace.single j (1 : ℝ))‖ = 1
    simp [Prod.norm_def]

private theorem norm_jacobian_le (F : E → E4) (q : E) (k i : Fin 4) :
    |jacobian F q k i| ≤ ‖fderiv ℝ F q‖ := by
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le (p := 2) (fderiv ℝ F q (flatBasis i)) k).trans ?_
  simpa only [norm_flat_basis, mul_one] using (fderiv ℝ F q).le_opNorm (flatBasis i)

private theorem bounded_weight_density {ν : Measure E} {w : E → ℝ≥0∞}
    (h : ∀ᵐ q ∂ν, (1 / 2 : ℝ≥0∞) ≤ w q) :
    ν ≪ ν.withDensity w := by
  have hLow : (1 / 2 : ℝ≥0∞) • ν ≤ ν.withDensity w := by
    rw [← withDensity_const]
    exact withDensity_mono h
  have hOne : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  apply Measure.absolutelyContinuous_of_le_smul (c := (2 : ℝ≥0∞))
  calc
    ν = (2 : ℝ≥0∞) • ((1 / 2 : ℝ≥0∞) • ν) := by rw [smul_smul, hOne, one_smul]
    _ ≤ _ := by gcongr

private theorem norm_two_arrays {X : Type*} [MeasurableSpace X]
    {m : Measure X} (f : X → V) (g : Fin 4 → X → V) (h : Fin 4 → Fin 4 → X → V)
    (hf : MemLp f 3 m) (hg : ∀ i, MemLp (g i) 3 m) (hh : ∀ i j, MemLp (h i j) 3 m)
    (N : ℝ) (hN : 0 ≤ N)
    (hPoint : ∀ᵐ x ∂m,
      ‖f x‖ ≤ (∑ i, N * ‖g i x‖) + ∑ i : Fin 4, ∑ j : Fin 4, N ^ 2 * ‖h i j x‖) :
    lpNorm f 3 m ≤
      (∑ i, N * lpNorm (g i) 3 m) + ∑ i : Fin 4, ∑ j : Fin 4, N ^ 2 * lpNorm (h i j) 3 m := by
  let s (x : X) := ∑ i, N * ‖g i x‖
  let t (i : Fin 4) (x : X) := ∑ j, N ^ 2 * ‖h i j x‖
  have hs := real_norm_sum g hg N hN
  have ht (i : Fin 4) := real_norm_sum (h i) (hh i) (N ^ 2) (sq_nonneg N)
  have hmt : MemLp (∑ i, t i) 3 m := memLp_finsetSum' Finset.univ (fun i _ => (ht i).1)
  have hdom := lpNorm_dominated hf (hs.1.add hmt) hPoint
  have hsum := lpNorm_two_le hs.1 hmt
  refine hdom.trans (hsum.trans (add_le_add hs.2 ?_))
  exact (lpNorm_finite_sum_le (fun i => (ht i).1)).trans
    (Finset.sum_le_sum fun i _ => (ht i).2)
private theorem indicator_support {X : Type*} {S : Set X} {f : X → V} :
    Function.support (S.indicator f) ⊆ S := by
  intro x hx
  by_contra hn
  exact (Function.mem_support.1 hx) (Set.indicator_of_notMem hn f)

private theorem norm_ae_congr {X : Type*} [MeasurableSpace X]
    {m : Measure X} {f g : X → V} (h : f =ᵐ[m] g) :
    lpNorm f 3 m = lpNorm g 3 m :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

private theorem real_norm_nonneg {X : Type*} [MeasurableSpace X]
    {m : Measure X} {f : X → V} : 0 ≤ lpNorm f 3 m := ENNReal.toReal_nonneg

private theorem sum_nonneg_norm (a : Fin 4 → E4 → V) : 0 ≤ physicalValueNorm a :=
  Finset.sum_nonneg fun _ _ => real_norm_nonneg

private theorem jet_nonneg_norm (a : Fin 4 → Fin 4 → E4 → V) : 0 ≤ physicalJetNorm a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => real_norm_nonneg




theorem the_same_small_ball_cap_has_its_actual_physical_p3_estimate :
  ∃ ε : ℝ, 0 < ε ∧ ∀ patch : BoundaryPatch, boundaryPatchBounds patch ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set E4) (a : Fin 4 → E4 → V),
      IsCompact K → K ⊆ chartOpen patch → smoothSupportedNormalZero a K →
      (∀ i, MemLp (a i) 3 physicalBallVolume) ∧
      (∀ l k, MemLp (physicalFirstJet a l k) 3 physicalBallVolume ∧
        MemLp (physicalCurl a l k) 3 physicalBallVolume) ∧
      MemLp (physicalDiv a) 3 physicalBallVolume ∧
      physicalValueNorm a + physicalJetNorm (physicalFirstJet a) ≤
        C * (physicalP3Norm (physicalDiv a) + physicalJetNorm (physicalCurl a) +
          physicalValueNorm a) := by
  obtain ⟨C₀, hC₀, hHalf⟩ := the_actual_half_space_physical_p3_estimate_uses_the_same_normal_zero_graph
  let ε := 1 / (32 * C₀)
  have hε : 0 < ε := by positivity
  have hSmall : 16 * C₀ * ε ≤ 1 / 2 := by
    have hEq : 16 * C₀ * ε = 1 / 2 := by
      dsimp [ε]
      field_simp [hC₀.ne']
      ring
    exact hEq.le
  refine ⟨ε, hε, ?_⟩
  intro patch hpatch
  let U := Metric.ball (0 : E) patch.radius
  let Uc := Metric.closedBall (0 : E) patch.radius
  let Uext := chartDomain patch.center patch.tangent
  let F := coord patch
  let Q := normalizedReturn patch.cap patch.center patch.tangent
  let Uimage := F '' U
  obtain ⟨_, _, _, hClosed, B, hB, hLocal⟩ := hpatch
  have hU : IsOpen U := Metric.isOpen_ball
  have hUc : IsCompact Uc := isCompact_closedBall _ _
  have hUinc : U ⊆ Uc := Metric.ball_subset_closedBall
  have hUext : U ⊆ Uext := hUinc.trans hClosed
  obtain ⟨hExtOpen, _, hFSmooth, _, _, _, _, _, _, _, _, _⟩ :=
    the_same_normalized_ball_cap_has_its_two_smooth_inverse_rows patch.cap patch.center patch.tangent
  obtain ⟨_, hImageOpen, _, _, hCompactReturn⟩ :=
    the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return
      patch.cap patch.center patch.tangent U hU hUext
  obtain ⟨M, hM, hDerivative⟩ :=
    the_actual_normalized_cap_inverse_has_its_paired_compact_derivative_bounds
      patch.cap patch.center patch.tangent Uc hUc hClosed
  have hCompactImage : IsCompact (F '' Uc) :=
    hUc.image_of_continuousOn (hFSmooth.continuousOn.mono hClosed)
  obtain ⟨N, hN, hInvBound⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalSmallBallCapReturnsItsActualFirstCovectorJet.the_same_small_cap_inverse_has_its_compact_coefficient_bounds patch.cap patch.center patch.tangent Uext (F '' Uc)
      hExtOpen Subset.rfl hCompactImage (Set.image_mono hClosed)
  have hDensity (q : E) (hq : q ∈ U ∩ half) :
      (1 / 2 : ℝ) ≤ actualPullbackVolume F q ∧ actualPullbackVolume F q ≤ 2 :=
    ⟨(hLocal q (hUinc hq.1)).2.1, (hLocal q (hUinc hq.1)).2.2.1⟩
  let ν := (volume : Measure E).restrict (U ∩ half)
  let μ := (volume : Measure E4).restrict (Uimage ∩ Metric.ball (0 : E4) 1)
  let wgt := fun q => ENNReal.ofReal (actualPullbackVolume F q)
  obtain ⟨_, _, hfMeasure, hqMeasure⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualVolumeAndLp.the_same_normalized_ball_cap_has_its_actual_bidirectional_volume_transport patch.cap patch.center patch.tangent U hU hUext
  obtain ⟨T, hTf, hTq, hTNf, hTNq⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualVolumeAndLp.the_same_normalized_ball_cap_reads_its_actual_lp_in_both_directions patch.cap patch.center patch.tangent U hU hUext hDensity 3 (Or.inr rfl)
  have hS : MeasurableSet (U ∩ half) :=
    hU.measurableSet.inter (isOpen_lt continuous_const continuous_fst).measurableSet
  have hY : MeasurableSet (Uimage ∩ Metric.ball (0 : E4) 1) :=
    hImageOpen.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hν : halfVolume.restrict U = ν := Measure.restrict_restrict hU.measurableSet
  have hμ : physicalBallVolume.restrict Uimage = μ := Measure.restrict_restrict hImageOpen.measurableSet
  have hLow : ν ≪ ν.withDensity wgt := by
    apply bounded_weight_density
    filter_upwards [ae_restrict_mem hS] with q hq
    simpa only [wgt, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (hDensity q hq).1
  have hfQMP : Measure.QuasiMeasurePreserving F ν μ := hfMeasure.quasiMeasurePreserving.mono_left hLow
  have hqQMP : Measure.QuasiMeasurePreserving Q μ ν :=
    hqMeasure.quasiMeasurePreserving.mono_right (withDensity_absolutelyContinuous ν wgt)
  have localNorm {f : E → V} {v : HalfLp} (h : (fun q => v q) =ᵐ[halfVolume] f)
      (hs : Function.support f ⊆ U) : lpNorm f 3 ν = ‖v‖ := by
    rw [← hν, norm_restrict_supported hU.measurableSet hs]
    exact norm_of_representative h
  have localMem {f : E → V} {v : HalfLp} (h : (fun q => v q) =ᵐ[halfVolume] f) :
      MemLp f 3 ν := by
    rw [← hν]
    exact (MemLp.ae_eq h (Lp.memLp v)).restrict U
  have physicalNorm {f : E4 → V} (hf : MemLp f 3 physicalBallVolume)
      (hs : Function.support f ⊆ Uimage) :
      MemLp (f ∘ F) 3 ν ∧ lpNorm (f ∘ F) 3 ν ≤ 2 * physicalP3Norm f := by
    have hMf : MemLp f 3 μ := hμ ▸ hf.restrict Uimage
    have hLf : lpNorm f 3 μ = physicalP3Norm f := by
      rw [← hμ]
      exact norm_restrict_supported (S := Uimage) hImageOpen.measurableSet hs
    have h := norm_transport T hfQMP hTf hTNf hMf
    exact ⟨h.1, hLf ▸ h.2⟩
  have returnNorm {f : E → V} {v : HalfLp} (h : (fun q => v q) =ᵐ[halfVolume] f)
      (hs : Function.support f ⊆ U) :
      MemLp (f ∘ Q) 3 μ ∧ lpNorm (f ∘ Q) 3 μ ≤ 2 * ‖v‖ := by
    have hn := norm_transport T.symm hqQMP hTq hTNq (localMem h)
    exact ⟨hn.1, localNorm h hs ▸ hn.2⟩
  let forwardC := 4 + 32 * M ^ 2 + 32 * B * M
  let C := 320 * N * M + (512 * N ^ 2) * (2 * C₀) * forwardC
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro K a hK hKsub ha
  obtain ⟨hv, hj, hc, hd, hdSup⟩ := physical_section_rows hK ha
  refine ⟨fun i => (hv i).1, fun l k => ⟨(hj l k).1,(hc l k).1⟩, hd, ?_⟩
  let w := pastedValue U F a
  let dw := pastedJet U F a
  let tr (i : Fin 4) (y : E3) := w i (atBoundary y)
  have hKsub' : K ⊆ Uimage := hKsub
  have hInvReturn := hCompactReturn K hK hKsub'
  obtain ⟨hReturned, hGreenValue, hGreenJet, hNormal, hGreen⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalSmoothBallCapSuppliesItsActualPhysicalP3Rows.the_same_normal_zero_smooth_cap_has_its_actual_half_green_rows patch.cap patch.center patch.tangent U K a hU hUext hK hKsub' ha
  have hCoef (q : E) (hq : q ∈ U) (i j : Fin 4) :
      |pastedLower U F i j q| ≤ B ∧ |pastedPrincipal U F i j q| ≤ ε ∧
      |pastedJacobian U F i j q| ≤ M := by
    have hl := hLocal q (hUinc hq)
    refine ⟨?_, ?_, ?_⟩
    · simp only [pastedLower, indicator_of_mem hq, flatDir]
      exact hl.2.2.2.2 i j i
    · simpa only [pastedPrincipal, indicator_of_mem hq] using hl.2.2.2.1 i j
    · simp only [pastedJacobian, indicator_of_mem hq]
      exact (norm_jacobian_le F q i j).trans (hDerivative q (hUinc hq)).1
  obtain ⟨u, J, R, D, hu, hJ, hR, hD, hL, hP, hA, hDef, hCurl⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalSmoothBallCapSuppliesItsActualPhysicalP3Rows.the_same_pasted_cap_supplies_the_actual_p3_vectors patch.cap patch.center patch.tangent U K a B ε M hU hUext hK hKsub' ha
      hB.le hε.le hM.le (fun q hq => (hLocal q (hUinc hq)).1) hCoef
  have hFlat :=
    hHalf w dw tr J (fun i => ⟨(hGreenValue i).2.2.2.1,(hGreenValue i).2.2.2.2⟩)
      (fun j i => ⟨(hGreenJet j i).2,hJ j i⟩) hGreen
      (Filter.EventuallyEq.of_eq hNormal) (Q '' K) hReturned
      (fun i q hq => (hGreenValue i).2.1 (subset_closure hq.1))
      (fun j i q hq => (hGreenJet j i).1 (subset_closure hq.1))
      u R D (pastedLower U F) (pastedPrincipal U F) (pastedJacobian U F)
      B ε M hu hB.le hε.le hM.le hSmall hL hP hA hDef hCurl
  have hwSupp (i : Fin 4) : Function.support (w i) ⊆ U := indicator_support
  have hjSupp (j i : Fin 4) : Function.support (dw j i) ⊆ U :=
    subset_closure.trans ((hGreenJet j i).1.trans hInvReturn.2.1)
  have hPhysicalValue (i : Fin 4) := physicalNorm (hv i).1 ((hv i).2.trans hKsub')
  have hPhysicalCurl (k l : Fin 4) := physicalNorm (hc k l).1 ((hc k l).2.trans hKsub')
  have hPhysicalDiv := physicalNorm hd (hdSup.trans hKsub')
  have hUnorm (i : Fin 4) : ‖u i‖ ≤ 2 * M * physicalValueNorm a := by
    rw [← localNorm (hu i) (hwSupp i)]
    obtain ⟨hm, hsum⟩ := real_norm_sum (fun k => a k ∘ F) (fun k => (hPhysicalValue k).1) M hM.le
    have hRead : ∀ᵐ q ∂ν, ‖w i q‖ ≤ ∑ k, M * ‖a k (F q)‖ := by
      filter_upwards [ae_restrict_mem hS] with q hq
      change ‖U.indicator (pullbackValue F a i) q‖ ≤ _
      rw [indicator_of_mem hq.1]
      exact norm_weighted_sum (fun k => a k (F q)) (fun k => jacobian F q k i) M
        (fun k => (norm_jacobian_le F q k i).trans (hDerivative q (hUinc hq.1)).1)
    refine (lpNorm_dominated (localMem (hu i)) hm hRead).trans (hsum.trans ?_)
    calc
      _ ≤ ∑ k : Fin 4, M * (2 * physicalP3Norm (a k)) := by
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hPhysicalValue k).2 hM.le
      _ = _ := by
        unfold physicalValueNorm
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
  have hUmax : ‖u‖ ≤ 2 * M * physicalValueNorm a :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM.le) (sum_nonneg_norm a))).2 hUnorm
  have hDnorm : ‖D‖ ≤ 4 * physicalP3Norm (physicalDiv a) := by
    rw [← localNorm hD indicator_support]
    let g := (2 : ℝ) • (fun q => ‖(physicalDiv a ∘ F) q‖)
    have hg : MemLp g 3 ν := hPhysicalDiv.1.norm.const_smul 2
    have hRead : ∀ᵐ q ∂ν, ‖pastedDiv U F a q‖ ≤ g q := by
      filter_upwards [ae_restrict_mem hS] with q hq
      rw [pastedDiv, indicator_of_mem hq.1, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (le_trans (by norm_num) (hDensity q hq).1)]
      exact mul_le_mul_of_nonneg_right (hDensity q hq).2 (norm_nonneg _)
    refine (lpNorm_dominated (localMem hD) hg hRead).trans ?_
    change (eLpNorm g 3 ν).toReal ≤ _
    rw [show g = (2 : ℝ) • (fun q => ‖(physicalDiv a ∘ F) q‖) from rfl,
      eLpNorm_const_smul, eLpNorm_norm _ hPhysicalDiv.1.aestronglyMeasurable, ENNReal.toReal_mul]
    have hh := hPhysicalDiv.2
    change (eLpNorm (physicalDiv a ∘ F) 3 ν).toReal ≤ _ at hh
    rw [toReal_enorm, show ‖(2 : ℝ)‖ = 2 by norm_num]
    linarith
  have hRslot (k l : Fin 4) : ‖R k l‖ ≤ 2 * physicalP3Norm (physicalCurl a k l) := by
    rw [← localNorm (hR k l) indicator_support]
    have hRead : pastedCurl U F a k l =ᵐ[ν] physicalCurl a k l ∘ F := by
      filter_upwards [ae_restrict_mem hS] with q hq
      exact indicator_of_mem hq.1 _
    change lpNorm (pastedCurl U F a k l) 3 ν ≤ _
    rw [norm_ae_congr hRead]
    exact (hPhysicalCurl k l).2
  have hCurlSlot (k l : Fin 4) : physicalP3Norm (physicalCurl a k l) ≤ physicalJetNorm (physicalCurl a) := by
    unfold physicalJetNorm
    exact (Finset.single_le_sum (fun j _ => show 0 ≤ physicalP3Norm (physicalCurl a k j) from
      real_norm_nonneg) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => show
        0 ≤ physicalP3Norm (physicalCurl a i j) from real_norm_nonneg)) (Finset.mem_univ k))
  have hRmax : ‖R‖ ≤ 2 * physicalJetNorm (physicalCurl a) := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (jet_nonneg_norm (physicalCurl a)))).2
    intro k
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (jet_nonneg_norm (physicalCurl a)))).2
    intro l
    exact (hRslot k l).trans (mul_le_mul_of_nonneg_left (hCurlSlot k l) (by norm_num))
  let out := physicalP3Norm (physicalDiv a) + physicalJetNorm (physicalCurl a) + physicalValueNorm a
  have houtD : physicalP3Norm (physicalDiv a) ≤ out := by
    dsimp [out]
    linarith only [jet_nonneg_norm (physicalCurl a), sum_nonneg_norm a]
  have houtR : physicalJetNorm (physicalCurl a) ≤ out := by
    dsimp [out]
    linarith only [show 0 ≤ physicalP3Norm (physicalDiv a) from real_norm_nonneg, sum_nonneg_norm a]
  have houtA : physicalValueNorm a ≤ out := by
    dsimp [out]
    linarith only [show 0 ≤ physicalP3Norm (physicalDiv a) from real_norm_nonneg,
      jet_nonneg_norm (physicalCurl a)]
  have hFlatJet : ‖J‖ ≤ (2 * C₀) * forwardC * out := by
    refine hFlat.trans ?_
    calc
      _ ≤ (2 * C₀) * (4 * out + 16 * M ^ 2 * (2 * out) + 16 * B * (2 * M * out)) := by
        gcongr
        · exact hDnorm.trans (mul_le_mul_of_nonneg_left houtD (by norm_num))
        · exact hRmax.trans (mul_le_mul_of_nonneg_left houtR (by norm_num))
        · exact hUmax.trans (mul_le_mul_of_nonneg_left houtA (by positivity))
      _ = _ := by dsimp [forwardC]; ring
  have hBackW (i : Fin 4) := returnNorm (hu i) (hwSupp i)
  have hBackJ (j i : Fin 4) := returnNorm (hJ j i) (hjSupp j i)
  have hBackWmax (i : Fin 4) : lpNorm (w i ∘ Q) 3 μ ≤ 2 * ‖u‖ :=
    (hBackW i).2.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (by norm_num))
  have hBackJmax (i j : Fin 4) : lpNorm (dw j i ∘ Q) 3 μ ≤ 2 * ‖J‖ :=
    (hBackJ j i).2.trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (J j) i).trans (norm_le_pi_norm J j)) (by norm_num))
  have hInverse := KnotHolonomy.ProofExecution20261113.OriginalSmallBallCapReturnsItsActualFirstCovectorJet.the_same_small_cap_returns_its_actual_first_covector_jet patch.cap patch.center patch.tangent U K a hU hUext hK hKsub' ha
  have hInvAt (x : E4) (hx : x ∈ Uimage) (i k l : Fin 4) :
      |inverseCoefficient Q i k x| ≤ N ∧
      |fderiv ℝ (inverseCoefficient Q i k) x (physicalDir l)| ≤ N :=
    hInvBound x (Set.image_mono hUinc hx) i k l
  have hPhysicalLocal {f : E4 → V} (hs : Function.support f ⊆ K) :
      lpNorm f 3 μ = physicalP3Norm f := by
    rw [← hμ]
    exact norm_restrict_supported (S := Uimage) hImageOpen.measurableSet (hs.trans hKsub')
  have hValReturn (k : Fin 4) : physicalP3Norm (a k) ≤ 8 * N * ‖u‖ := by
    rw [← hPhysicalLocal (hv k).2]
    obtain ⟨hg, hsum⟩ := real_norm_sum (fun i => w i ∘ Q) (fun i => (hBackW i).1) N hN.le
    have hPoint : ∀ᵐ x ∂μ, ‖a k x‖ ≤ ∑ i, N * ‖w i (Q x)‖ := by
      filter_upwards [ae_restrict_mem hY] with x hx
      rw [(hInverse x hx.1).1 k]
      exact norm_weighted_sum (fun i => w i (Q x)) (fun i => inverseCoefficient Q i k x) N
        (fun i => (hInvAt x hx.1 i k 0).1)
    have hmem : MemLp (a k) 3 μ := hμ ▸ (hv k).1.restrict Uimage
    refine (lpNorm_dominated hmem hg hPoint).trans (hsum.trans ?_)
    calc
      _ ≤ ∑ _ : Fin 4, N * (2 * ‖u‖) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hBackWmax i) hN.le
      _ = _ := by
        norm_num [Finset.sum_const]
        ring
  have hJetReturn (l k : Fin 4) :
      physicalP3Norm (physicalFirstJet a l k) ≤ 8 * N * ‖u‖ + 32 * N ^ 2 * ‖J‖ := by
    rw [← hPhysicalLocal (hj l k).2]
    have hmem : MemLp (physicalFirstJet a l k) 3 μ := hμ ▸ (hj l k).1.restrict Uimage
    have hPoint : ∀ᵐ x ∂μ,
        ‖physicalFirstJet a l k x‖ ≤
          (∑ i, N * ‖w i (Q x)‖) + ∑ i : Fin 4, ∑ j : Fin 4, N ^ 2 * ‖dw j i (Q x)‖ := by
      filter_upwards [ae_restrict_mem hY] with x hx
      let p (i : Fin 4) := fderiv ℝ (inverseCoefficient Q i k) x (physicalDir l)
      let q (i j : Fin 4) := inverseCoefficient Q i k x * inverseCoefficient Q j l x
      have hEq : physicalFirstJet a l k x = (∑ i, p i • w i (Q x)) +
          ∑ i, ∑ j, q i j • dw j i (Q x) := (hInverse x hx.1).2 l k
      have hW := norm_weighted_sum (fun i => w i (Q x)) p N
        (fun i => (hInvAt x hx.1 i k l).2)
      have hJterm (i : Fin 4) :=
        norm_weighted_sum (fun j => dw j i (Q x)) (q i) (N ^ 2) (by
          intro j
          change |inverseCoefficient Q i k x * inverseCoefficient Q j l x| ≤ N ^ 2
          rw [abs_mul, pow_two]
          exact mul_le_mul (hInvAt x hx.1 i k l).1 (hInvAt x hx.1 j l k).1 (abs_nonneg _) hN.le)
      have hJsum : ‖∑ i : Fin 4, ∑ j : Fin 4, q i j • dw j i (Q x)‖ ≤
          ∑ i : Fin 4, ∑ j : Fin 4, N ^ 2 * ‖dw j i (Q x)‖ :=
        (norm_sum_le Finset.univ (fun i : Fin 4 => ∑ j : Fin 4, q i j • dw j i (Q x))).trans
          (Finset.sum_le_sum fun i _ => hJterm i)
      rw [hEq]
      exact (norm_add_le _ _).trans (add_le_add hW hJsum)
    refine (norm_two_arrays (physicalFirstJet a l k) (fun i => w i ∘ Q)
      (fun i j => dw j i ∘ Q) hmem (fun i => (hBackW i).1) (fun i j => (hBackJ j i).1)
      N hN.le hPoint).trans ?_
    calc
      _ ≤ (∑ _ : Fin 4, N * (2 * ‖u‖)) + ∑ _ : Fin 4, ∑ _ : Fin 4, N ^ 2 * (2 * ‖J‖) := by
        exact add_le_add
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hBackWmax i) hN.le)
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hBackJmax i j) (sq_nonneg N))
      _ = _ := by
        norm_num [Finset.sum_const]
        ring
  have hReturnTotal :
      physicalValueNorm a + physicalJetNorm (physicalFirstJet a) ≤ 160 * N * ‖u‖ + 512 * N ^ 2 * ‖J‖ := by
    unfold physicalValueNorm physicalJetNorm
    calc
      _ ≤ (∑ _ : Fin 4, 8 * N * ‖u‖) +
          ∑ _ : Fin 4, ∑ _ : Fin 4, (8 * N * ‖u‖ + 32 * N ^ 2 * ‖J‖) := by
        exact add_le_add (Finset.sum_le_sum fun k _ => hValReturn k)
          (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => hJetReturn l k)
      _ = _ := by
        norm_num [Finset.sum_const]
        ring
  have hUout : ‖u‖ ≤ 2 * M * out :=
    hUmax.trans (mul_le_mul_of_nonneg_left houtA (by positivity))
  refine hReturnTotal.trans ?_
  calc
    _ ≤ 160 * N * (2 * M * out) + 512 * N ^ 2 * ((2 * C₀) * forwardC * out) :=
      add_le_add (mul_le_mul_of_nonneg_left hUout (by positivity))
        (mul_le_mul_of_nonneg_left hFlatJet (by positivity))
    _ = C * out := by dsimp [C]; ring

#print axioms the_same_small_ball_cap_has_its_actual_physical_p3_estimate

end KnotHolonomy.ProofExecution20261113.OriginalSmallBallCapHasItsActualPhysicalP3Estimate
