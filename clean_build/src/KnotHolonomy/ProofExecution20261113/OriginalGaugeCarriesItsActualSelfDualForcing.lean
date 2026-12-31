import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalGaugeCarriesItsActualSelfDualForcing

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (FieldJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (Gram PairValues nativePairRead positiveProjectedPair forcingRead)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)

def conjugateForcing (U : SU2) (f : PairValues) : PairValues := fun p => actualAd U (f p)

def ExpectedActualGaugeAdjointIsJointlyContinuous : Prop :=
  Continuous (fun z : SU2 × V => actualAd z.1 z.2)

def ExpectedActualGaugeCommutesWithItsPhysicalSelfDualProjection : Prop :=
  (∀ (G : Gram) (U : SU2) (f : PairValues),
    conjugateForcing U (positiveProjectedPair G f) = positiveProjectedPair G (conjugateForcing U f)) ∧
  ∀ (U : SU2) (f : PairValues) (k : Fin 4),
    forcingRead (conjugateForcing U f) k = actualAd U (forcingRead f k)

def ExpectedActualConjugatedForcingKeepsItsEssentialBounds : Prop :=
  ∀ (dV : Measure E4) (U : E4 → SU2) (ξ : E4 → PairValues) (M : ℝ),
    Measurable U → 0 ≤ M →
    (∀ p, MemLp (fun x => ξ x p) ⊤ dV ∧ eLpNorm (fun x => ξ x p) ⊤ dV ≤ ENNReal.ofReal M) →
    (∀ p, MemLp (fun x => conjugateForcing (U x) (ξ x) p) ⊤ dV ∧
      eLpNorm (fun x => conjugateForcing (U x) (ξ x) p) ⊤ dV = eLpNorm (fun x => ξ x p) ⊤ dV) ∧
    ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (c : Fin m) (k : Fin 4),
      let f := fun x => colorRead b c (forcingRead (conjugateForcing (U x) (ξ x)) k)
      MemLp f ⊤ dV ∧ eLpNorm f ⊤ dV ≤ ENNReal.ofReal (2 * M)

def ExpectedActualCoulombGaugeCarriesItsSamePhysicalForcing : Prop :=
  ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (F : Fin 4 → Fin 4 → E4 → V) (a : FieldJet 2) (U : E4 → SU2) (ξ : E4 → PairValues) (M : ℝ),
    physicalCoefficientRows g ρ G n → Measurable U → 0 ≤ M →
    let μρ := physicalVolume Ball ρ
    (∀ p, MemLp (fun x => ξ x p) ⊤ μρ ∧ eLpNorm (fun x => ξ x p) ⊤ μρ ≤ ENNReal.ofReal M) →
    (∀ᵐ x ∂μρ, ∀ p, positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) →
    (∀ᵐ x ∂μ, ∀ i j, curvatureRow
      (fun i => (a i).1 x) (fun j i => (a i).2 j x) i j = actualAd (U x) (F i j x)) →
    let ξU := fun x => conjugateForcing (U x) (ξ x)
    let fC := fun x => nativePairRead (curvatureRow (fun i => (a i).1 x) (fun j i => (a i).2 j x))
    (∀ᵐ x ∂μ, ∀ p, positiveProjectedPair (g x) (fC x) p = ξU x p) ∧
    (∀ᵐ x ∂μρ, ∀ p, positiveProjectedPair (g x) (fC x) p = ξU x p) ∧
    (∀ p, MemLp (fun x => ξU x p) ⊤ μρ ∧
      eLpNorm (fun x => ξU x p) ⊤ μρ = eLpNorm (fun x => ξ x p) ⊤ μρ) ∧
    ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (c : Fin m) (k : Fin 4),
      let f := fun x => colorRead b c (forcingRead (ξU x) k)
      MemLp f ⊤ μρ ∧ eLpNorm f ⊤ μρ ≤ ENNReal.ofReal (2 * M)


set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (firstPairs)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (the_same_actual_color_reads_preserve_the_original_adjoint_values)
open OriginalPhysicalCoulombHasItsSameLocalW16
  (the_same_physical_density_preserves_the_actual_weak_jet)

theorem the_actual_gauge_adjoint_action_is_jointly_continuous :
    ExpectedActualGaugeAdjointIsJointlyContinuous := by
  obtain ⟨hInjective, _, hAdd, _, hAd⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  let read : V →ₗ[ℝ] Matrix2 :=
    { toFun := matrixRead
      map_add' := hAdd
      map_smul' := by
        intro r A
        apply Matrix.ext
        intro i j
        rfl }
  have hRead : Topology.IsClosedEmbedding read :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hInjective)
  change Continuous (fun z : SU2 × V => actualAd z.1 z.2)
  apply hRead.isEmbedding.continuous_iff.mpr
  have hU : Continuous (fun z : SU2 × V => (z.1 : Matrix2)) :=
    continuous_subtype_val.comp continuous_fst
  have hV : Continuous (fun z : SU2 × V => read z.2) :=
    read.toContinuousLinearMap.continuous.comp continuous_snd
  have hMatrix : read ∘ (fun z : SU2 × V => actualAd z.1 z.2) =
      fun z : SU2 × V => (z.1 : Matrix2) * read z.2 * star (z.1 : Matrix2) :=
    funext fun z => hAd z.1 z.2
  rw [hMatrix]
  exact (hU.mul hV).mul hU.star

theorem the_same_actual_gauge_commutes_with_its_physical_selfdual_projection :
    ExpectedActualGaugeCommutesWithItsPhysicalSelfDualProjection := by
  constructor
  · intro G U f
    funext p
    simp only [conjugateForcing, positiveProjectedPair, map_smul, map_add, map_sum]
  · intro U f k
    refine Fin.cases ?_ ?_ k
    · simp only [forcingRead, Fin.cases_zero, map_zero]
    · intro r
      simp only [forcingRead, Fin.cases_succ, conjugateForcing, map_smul]

private theorem adjoint_pair_memLp (dV : Measure E4) (U : E4 → SU2) (v : E4 → V)
    (hU : Measurable U) (hv : MemLp v ⊤ dV) :
    MemLp (fun x => actualAd (U x) (v x)) ⊤ dV ∧
    eLpNorm (fun x => actualAd (U x) (v x)) ⊤ dV = eLpNorm v ⊤ dV := by
  let _ : MeasurableSpace V := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  let A : SU2 × V → V := fun z => actualAd z.1 z.2
  let w : E4 → V := fun x => A (U x, v x)
  have hJoint : Continuous A := the_actual_gauge_adjoint_action_is_jointly_continuous
  have hPair : AEMeasurable (fun x => (U x, v x)) dV :=
    hU.aemeasurable.prodMk hv.aestronglyMeasurable.aemeasurable
  have hwAE : AEMeasurable w dV := hJoint.measurable.comp_aemeasurable hPair
  have hMeas : AEStronglyMeasurable w dV := hwAE.aestronglyMeasurable
  have hEqual : ∀ᵐ x ∂dV, ‖w x‖ = ‖v x‖ :=
    Eventually.of_forall fun x => (actualAd (U x)).norm_map (v x)
  have hNorm : eLpNorm w ⊤ dV = eLpNorm v ⊤ dV :=
    eLpNorm_congr_norm_ae (p := ⊤) hMeas hv.aestronglyMeasurable hEqual
  change MemLp w ⊤ dV ∧ eLpNorm w ⊤ dV = eLpNorm v ⊤ dV
  have hw : MemLp w ⊤ dV := by
    rw [memLp_iff, hNorm]
    exact hv.eLpNorm_lt_top
  exact And.intro hw hNorm

private theorem doubled_color_bound (dV : Measure E4) (m : ℕ)
    (b : OrthonormalBasis (Fin m) ℝ V) (c : Fin m) (v : E4 → V) (M : ℝ)
    (hM : 0 ≤ M) (hv : MemLp v ⊤ dV) (hBound : eLpNorm v ⊤ dV ≤ ENNReal.ofReal M) :
    MemLp (fun x => colorRead b c ((2 : ℝ) • v x)) ⊤ dV ∧
      eLpNorm (fun x => colorRead b c ((2 : ℝ) • v x)) ⊤ dV ≤ ENNReal.ofReal (2 * M) := by
  let f : E4 → ℝ := fun x => colorRead b c ((2 : ℝ) • v x)
  have hOp : ‖colorRead b c‖ ≤ 1 :=
    (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).1 c
  have hColor (A : V) : ‖colorRead b c A‖ ≤ ‖A‖ := by
    calc
      ‖colorRead b c A‖ ≤ ‖colorRead b c‖ * ‖A‖ :=
        ContinuousLinearMap.le_opNorm (colorRead b c) A
      _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right hOp (norm_nonneg A)
      _ = ‖A‖ := one_mul _
  have hSmul : AEStronglyMeasurable (fun x => (2 : ℝ) • v x) dV :=
    hv.aestronglyMeasurable.fun_const_smul (2 : ℝ)
  have hf : AEStronglyMeasurable f dV :=
    (colorRead b c).continuous.comp_aestronglyMeasurable hSmul
  have hvAE : ∀ᵐ x ∂dV, ‖v x‖ ≤ M := by
    rw [eLpNorm_exponent_top hv.aestronglyMeasurable] at hBound
    filter_upwards [ae_le_eLpNormEssSup (μ := dV) (f := v)] with x hx
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp
      (by simpa only [ofReal_norm] using hx.trans hBound)
  have hPointwise : ∀ᵐ x ∂dV, ‖f x‖ ≤ 2 * M := by
    filter_upwards [hvAE] with x hx
    calc
      ‖f x‖ ≤ ‖(2 : ℝ) • v x‖ := hColor _
      _ = 2 * ‖v x‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * M := mul_le_mul_of_nonneg_left hx (by norm_num)
  change MemLp f ⊤ dV ∧ eLpNorm f ⊤ dV ≤ ENNReal.ofReal (2 * M)
  refine ⟨memLp_top_of_bound hf (2 * M) hPointwise, ?_⟩
  rw [eLpNorm_exponent_top hf]
  exact eLpNormEssSup_le_of_ae_bound hPointwise

theorem the_same_actual_conjugated_forcing_preserves_its_essential_bounds :
    ExpectedActualConjugatedForcingKeepsItsEssentialBounds := by
  intro dV U ξ M hU hM hξ
  let ξU := fun x => conjugateForcing (U x) (ξ x)
  have hPair (p : Fin 6) :
      MemLp (fun x => ξU x p) ⊤ dV ∧
      eLpNorm (fun x => ξU x p) ⊤ dV = eLpNorm (fun x => ξ x p) ⊤ dV :=
    adjoint_pair_memLp dV U (fun x => ξ x p) hU (hξ p).1
  refine ⟨hPair, ?_⟩
  intro m b c k
  refine Fin.cases ?_ ?_ k
  · simp only [forcingRead, Fin.cases_zero, map_zero]
    refine ⟨memLp_top_const 0, ?_⟩
    change eLpNorm (0 : E4 → ℝ) ⊤ dV ≤ ENNReal.ofReal (2 * M)
    rw [eLpNorm_zero]
    exact zero_le
  · intro r
    let p := firstPairs r
    exact doubled_color_bound dV m b c (fun x => ξU x p) M hM (hPair p).1
      ((hPair p).2.le.trans (hξ p).2)

private theorem physical_volume_has_same_ae
    (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (hRows : physicalCoefficientRows g ρ G n) :
    physicalVolume Ball ρ ≪ μ ∧ μ ≪ physicalVolume Ball ρ := by
  have hCompact : IsCompact ClosedBall := isCompact_closedBall (0 : E4) 1
  have hNonempty : ClosedBall.Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨xmin, hxmin, hmin⟩ :=
    hCompact.exists_isMinOn hNonempty hRows.1.continuous.continuousOn
  obtain ⟨xmax, _, hmax⟩ :=
    hCompact.exists_isMaxOn hNonempty hRows.1.continuous.continuousOn
  have hBounds (x : E4) (hx : x ∈ Ball) : ρ xmin ≤ ρ x ∧ ρ x ≤ ρ xmax :=
    ⟨isMinOn_iff.mp hmin x (Metric.ball_subset_closedBall hx),
      isMaxOn_iff.mp hmax x (Metric.ball_subset_closedBall hx)⟩
  obtain ⟨hPhysical, hLebesgue, _⟩ :=
    the_same_physical_density_preserves_the_actual_weak_jet Ball ρ (ρ xmin) (ρ xmax)
      Metric.isOpen_ball hRows.1.contDiffOn (hRows.2.2.1 xmin hxmin).1 hBounds
  exact ⟨hPhysical, hLebesgue⟩

theorem the_same_actual_coulomb_gauge_carries_its_physical_selfdual_forcing :
    ExpectedActualCoulombGaugeCarriesItsSamePhysicalForcing := by
  intro g G ρ n F a U ξ M hRows hU hM μρ hξ hProjection hCurvature ξU fC
  obtain ⟨hPhysical, hLebesgue⟩ := physical_volume_has_same_ae g G ρ n hRows
  have hProjectionLebesgue : ∀ᵐ x ∂μ, ∀ p,
      positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p :=
    hLebesgue.ae_le hProjection
  have hOutput : ∀ᵐ x ∂μ, ∀ p, positiveProjectedPair (g x) (fC x) p = ξU x p := by
    filter_upwards [hCurvature, hProjectionLebesgue] with x hCurvatureX hProjectionX
    have hNative : fC x = conjugateForcing (U x) (nativePairRead (fun i j => F i j x)) := by
      funext p
      exact hCurvatureX _ _
    rw [hNative, ← the_same_actual_gauge_commutes_with_its_physical_selfdual_projection.1]
    intro p
    exact congrArg (actualAd (U x)) (hProjectionX p)
  obtain ⟨hPairs, hColors⟩ :=
    the_same_actual_conjugated_forcing_preserves_its_essential_bounds μρ U ξ M hU hM hξ
  exact ⟨hOutput, hPhysical.ae_le hOutput, hPairs, hColors⟩
end KnotHolonomy.ProofExecution20261113.OriginalGaugeCarriesItsActualSelfDualForcing
