import KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombBranchHasItsActualUniformBounds
import KnotHolonomy.ProofExecution20261113.OriginalCompactDilationHasItsActualPhysicalGaugeLimit
import KnotHolonomy.ProofExecution20261113.OriginalCompactGaugeLimitKeepsItsActualDeckAction
import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationEntersItsActualFirstGraphContinuously
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakJetsKeepTheirActualLinearReads

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option Elab.async false
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 220000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows (FirstJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (weakJet)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows normalFromGram)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
  (BoundaryTrace traceNormal metricDelta sameTraceRead)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows (Value TraceJet SameTraceGraph)
open OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues (ResidualRows)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Radius radiusZero readsCurvature)
open OriginalNormalZeroCoulombGraphHasItsActualSmallBranchGain (Curvature)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection originalBallCurvatureEnergy)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev GaugeJet := OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.Jet Matrix2

structure DilationWitness {Γ : Type u} (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    {X : Submodule ℝ FirstJet} (Y : Submodule ℝ GaugeJet)
    {Tr : Submodule ℝ TraceJet} {defect : (Value × Tr) →L[ℝ] V}
    (R : ℝ → (Fin 4 → X) →L[ℝ] LinearMap.ker defect.toLinearMap)
    (A : Fin 4 → E4 → V) (δ : ℝ) (t : Radius) where
  gaugeJet : Y
  gauge : E4 → SU2
  physical : Fin 4 → X
  critical : Fin 4 → Lp V 4 μ
  gaugeMeasurable : Measurable gauge
  gaugeRead : (fun x : E4 => gaugeJet.val.1 x) =ᵐ[μ] fun x => (gauge x : Matrix2)
  deckRead : ∀ γ, (fun x : E4 => gauge (rot γ x)) =ᵐ[μ] fun x => τ γ * gauge x * (τ γ)⁻¹
  criticalRead : ∀ i, (fun x : E4 => critical i x) =ᵐ[μ] fun x => (physical i).val.1 x
  cutoff : ‖critical‖ ≤ δ
  residualZero : R t physical = 0
  physicalRead : ∀ᵐ x ∂μ, actualGaugeRows (gauge x)
    (fun i => dilatedConnection t A i x)
    (fun k i => direction (dilatedConnection t A i) k x)
    (fun i => gaugeJet.val.2.1 i x) (fun k i => gaugeJet.val.2.2 i k x)
    (fun i => (physical i).val.1 x) (fun k i => (physical i).val.2 k x)

def branchRadii {Γ : Type u} (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    {X : Submodule ℝ FirstJet} (Y : Submodule ℝ GaugeJet)
    {Tr : Submodule ℝ TraceJet} {defect : (Value × Tr) →L[ℝ] V}
    (R : ℝ → (Fin 4 → X) →L[ℝ] LinearMap.ker defect.toLinearMap)
    (A : Fin 4 → E4 → V) (δ : ℝ) : Set Radius :=
  {t | Nonempty (DilationWitness rot τ Y R A δ t)}

def ExpectedActualUniformCoulombBranchIsClosedAndContainsZero : Prop :=
  ∀ (Γ : Type u) (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (X : Submodule ℝ FirstJet) (tr : X →L[ℝ] Lp V 3 σ) (Y : Submodule ℝ GaugeJet),
    actualTraceGraph X tr → (Y : Set GaugeJet) = {a | weakJet a} →
    ∀ (Tr : Submodule ℝ TraceJet) [CompleteSpace Tr] (defect : (Value × Tr) →L[ℝ] V)
      (G : MetricField) (R : ℝ → (Fin 4 → X) →L[ℝ] LinearMap.ker defect.toLinearMap),
      SameTraceGraph Tr → (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) → ResidualRows X tr Tr defect G R →
      ∀ (A : Fin 4 → E4 → V), (∀ i, ContDiff ℝ ∞ (A i)) →
        ∀ (δ N : ℝ), 0 ≤ δ → 0 ≤ N →
          (∀ (t : Radius) (b : DilationWitness rot τ Y R A δ t),
            ∃ a₁₂ : Fin 4 → Lp V 12 μ,
              (∀ j, (fun x : E4 => a₁₂ j x) =ᵐ[μ] fun x => (b.physical j).val.1 x) ∧
              ‖b.physical‖ + ‖a₁₂‖ ≤ N) →
          IsClosed (branchRadii rot τ Y R A δ) ∧ radiusZero ∈ branchRadii rot τ Y R A δ

def ExpectedActualSmallEnergyCoulombBranchIsClosedAndContainsZero : Prop :=
  ∃ (X₂ : Submodule ℝ (Jet 2)) (tr₂ : BoundaryTrace 2 X₂)
    (X : Submodule ℝ (Jet 3)) (tr : BoundaryTrace 3 X) (I : X →L[ℝ] X₂)
    (A₂ A₃ C₃ C₄ C₁₂ η : ℝ),
    actualTraceGraph X₂ tr₂ ∧ actualTraceGraph X tr ∧
    IsClosed (X₂ : Set (Jet 2)) ∧ IsClosed (X : Set (Jet 3)) ∧
    CompleteSpace X₂ ∧ CompleteSpace X ∧ sameTraceRead tr₂ tr I ∧
    0 < A₂ ∧ 0 < A₃ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₁₂ ∧ 0 < η ∧
    ∀ (Tr : Submodule ℝ TraceJet) [CompleteSpace Tr] (defect : (Value × Tr) →L[ℝ] V)
      (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
      (R : ℝ → (Fin 4 → X) →L[ℝ] LinearMap.ker defect.toLinearMap)
      (η₀ η₁ : ℝ),
      SameTraceGraph Tr → physicalCoefficientRows g ρ G n → ResidualRows X tr Tr defect G R →
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → (∀ x ∈ ClosedBall, (g x).PosDef) →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
      0 ≤ η₀ → 0 ≤ η₁ →
      49 * A₂ * (η₀ + η₁) ≤ 1 / 2 → (1 + 3 * C₃) * A₃ * (η₀ + η₁) ≤ 1 / 2 →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η₀) →
      (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
        |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η₁) →
      ∀ δ : ℝ, 0 < δ → δ ≤ η →
        ∃ ε : ℝ, 0 < ε ∧ ∀ A : Fin 4 → E4 → V, (∀ i, ContDiff ℝ ∞ (A i)) →
          originalBallCurvatureEnergy g ρ A 1 < ENNReal.ofReal (ε ^ 2) →
          ∀ (Γ : Type u) (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
            (Y : Submodule ℝ GaugeJet), (Y : Set GaugeJet) = {a | weakJet a} →
            ∃ (F₂ : Radius → Curvature 2) (F₃ : Radius → Curvature 3) (N : ℝ),
              0 ≤ N ∧ Continuous F₂ ∧ Continuous F₃ ∧
              IsClosed (branchRadii rot τ Y R A δ) ∧ radiusZero ∈ branchRadii rot τ Y R A δ ∧
              ∀ (t : Radius), readsCurvature A t (F₂ t) ∧ readsCurvature A t (F₃ t) ∧
                ∀ b : DilationWitness rot τ Y R A δ t,
                  let gₜ : MetricField := fun x => g ((t : ℝ) • x)
                  let Gₜ : MetricField := fun x => G ((t : ℝ) • x)
                  let ρₜ : E4 → ℝ := fun x => ρ ((t : ℝ) • x)
                  (traceNormal tr (normalFromGram gₜ) b.physical =ᵐ[σ] (0 : Sphere → V)) ∧
                  (metricDelta ρₜ Gₜ (fun j => (b.physical j).val) =ᵐ[μ] (0 : E4 → V)) ∧
                  ‖b.critical‖ < δ ∧
                  ‖(fun j => (I (b.physical j)).val)‖ + ‖b.critical‖ ≤ (96 * (1 + C₄) ^ 2) * ‖F₂ t‖ ∧
                  ∃ a₁₂ : Fin 4 → Lp V 12 μ,
                    (∀ j, (fun x : E4 => a₁₂ j x) =ᵐ[μ] fun x => (b.physical j).val.1 x) ∧
                    ‖b.physical‖ + ‖a₁₂‖ ≤ N

open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative (Closed readClosed)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead transformedValue transformedDerivative)
open OriginalSmoothDilationEntersItsActualFirstGraphContinuously
  (the_same_smooth_dilation_enters_its_actual_first_graph_continuously)
open OriginalUnitBallWeakJetsKeepTheirActualLinearReads
  (the_same_actual_constant_field_has_its_zero_second_jet)
open OriginalCompactDilationHasItsActualPhysicalGaugeLimit
  (the_same_compact_dilation_has_its_actual_physical_gauge_limit)
open OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues
  (the_same_signed_coulomb_zero_persists_at_the_same_strong_limit)
open OriginalCompactGaugeLimitKeepsItsActualDeckAction
  (the_same_uniform_gauge_limit_keeps_its_actual_deck_read)
open OriginalSmallEnergyCoulombBranchHasItsActualUniformBounds
  (the_same_small_energy_coulomb_branch_has_its_actual_uniform_bounds)

private theorem identity_dilation_witness {Γ : Type u}
    (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (X : Submodule ℝ FirstJet) (tr : X →L[ℝ] Lp V 3 σ) (Y : Submodule ℝ GaugeJet)
    (hX : actualTraceGraph X tr) (hY : (Y : Set GaugeJet) = {a | weakJet a})
    {Tr : Submodule ℝ TraceJet} {defect : (Value × Tr) →L[ℝ] V}
    (R : ℝ → (Fin 4 → X) →L[ℝ] LinearMap.ker defect.toLinearMap)
    (A : Fin 4 → E4 → V) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (δ : ℝ) (hδ : 0 ≤ δ) :
    radiusZero ∈ branchRadii rot τ Y R A δ := by
  obtain ⟨raw, _, hzero, hread⟩ :=
    the_same_smooth_dilation_enters_its_actual_first_graph_continuously X tr hX A hA
  obtain ⟨K, _, _, _, hK⟩ :=
    the_same_actual_constant_field_has_its_zero_second_jet Matrix2 Y hY
  let g₀ := K (1 : Matrix2)
  have hG : g₀.val.2 = 0 := (hK 1).2.1
  have hRep₄ (i : Fin 4) :
      (fun x : E4 => (0 : Fin 4 → Lp V 4 μ) i x) =ᵐ[μ] fun x => (raw 0 i).val.1 x := by
    rw [hzero]
    exact (Lp.coeFn_zero V 4 μ).trans (Lp.coeFn_zero V 3 μ).symm
  have hSigned : R (radiusZero : ℝ) (raw 0) = 0 := by
    rw [hzero, map_zero]
  have hP : ∀ᵐ x : E4 ∂μ, ∀ i, g₀.val.2.1 i x = 0 := by
    rw [hG]
    exact eventually_all.2 fun _ : Fin 4 => Lp.coeFn_zero Matrix2 3 μ
  have hH : ∀ᵐ x : E4 ∂μ, ∀ i j, g₀.val.2.2 i j x = 0 := by
    rw [hG]
    exact eventually_all.2 fun _ : Fin 4 => eventually_all.2 fun _ : Fin 4 =>
      Lp.coeFn_zero Matrix2 3 μ
  have hVal : ∀ᵐ x : E4 ∂μ, ∀ i, (raw 0 i).val.1 x = dilatedConnection 0 A i x :=
    eventually_all.2 fun i => (hread 0 i).1
  have hRow : ∀ᵐ x : E4 ∂μ, ∀ i k,
      (raw 0 i).val.2 k x = direction (dilatedConnection 0 A i) k x :=
    eventually_all.2 fun i => eventually_all.2 fun k => (hread 0 i).2 k
  have hCut : ‖(0 : Fin 4 → Lp V 4 μ)‖ ≤ δ := by
    apply (pi_norm_le_iff_of_nonneg hδ).2
    intro i
    change ‖(0 : Lp V 4 μ)‖ ≤ δ
    exact (Lp.norm_zero (E := V) (p := 4) (μ := μ)).le.trans hδ
  refine ⟨{ gaugeJet := g₀
            gauge := fun _ => 1
            physical := raw 0
            critical := 0
            gaugeMeasurable := measurable_const
            gaugeRead := (hK 1).1
            deckRead := fun γ => Eventually.of_forall (fun _ => by simp)
            criticalRead := hRep₄
            cutoff := hCut
            residualZero := hSigned
            physicalRead := ?_ }⟩
  filter_upwards [hP, hH, hVal, hRow] with x hp hh hv hj
  refine ⟨fun k i => (hh _ _).trans (hh _ _).symm, ?_, ?_⟩
  · intro i
    change matrixRead ((raw 0 i).val.1 x) =
      transformedValue 1 (dilatedConnection 0 A i x) (g₀.val.2.1 i x)
    rw [hv i]
    simp [transformedValue, hp i]
  · intro k i
    change matrixRead ((raw 0 i).val.2 k x) =
      transformedDerivative 1 (dilatedConnection 0 A i x) (direction (dilatedConnection 0 A i) k x)
        (g₀.val.2.1 k x) (g₀.val.2.1 i x) (g₀.val.2.2 i k x)
    rw [hj i k]
    simp [transformedDerivative, hp k, hp i, hh i k]

set_option backward.isDefEq.respectTransparency false in
theorem the_same_uniform_coulomb_branch_is_closed_and_contains_zero :
    ExpectedActualUniformCoulombBranchIsClosedAndContainsZero.{u} := by
  let : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  intro Γ rot τ X tr Y hX hY Tr _ defect Gphysical R hTr hMetric hR A hA δ N hδ hN hUniform
  refine ⟨?_, identity_dilation_witness rot τ X tr Y hX hY R A hA δ hδ⟩
  apply isSeqClosed_iff_isClosed.mp
  intro t r ht hLim
  let witness (n : ℕ) : DilationWitness rot τ Y R A δ (t n) := Classical.choice (ht n)
  choose a₁₂ hRead12 hBound12 using fun n => hUniform (t n) (witness n)
  let G (n : ℕ) : Y := (witness n).gaugeJet
  let U (n : ℕ) : E4 → SU2 := (witness n).gauge
  let a (n : ℕ) : Fin 4 → X := (witness n).physical
  let a₄ (n : ℕ) : Fin 4 → Lp V 4 μ := (witness n).critical
  let N' : ℝ := max N δ
  have hN' : 0 ≤ N' := hN.trans (le_max_left _ _)
  have hBounds (n : ℕ) : ‖a n‖ ≤ N' ∧ ‖a₄ n‖ ≤ N' ∧ ‖a₁₂ n‖ ≤ N' := by
    have hSum : ‖a n‖ + ‖a₁₂ n‖ ≤ N := hBound12 n
    refine ⟨?_, (witness n).cutoff.trans (le_max_right _ _), ?_⟩
    · exact ((le_add_of_nonneg_right (norm_nonneg (a₁₂ n))).trans hSum).trans (le_max_left _ _)
    · exact ((le_add_of_nonneg_left (norm_nonneg (a n))).trans hSum).trans (le_max_left _ _)
  have htReal : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (r : ℝ)) :=
    (continuous_subtype_val.tendsto r).comp hLim
  obtain ⟨s, Glim, Ulim, F, fn, b, b₄, _, htlim, hUm, hGlim, hF, hfn, hStrong, _, _,
      hValues, hReadB, hStrong4, hGaugeLim, _⟩ :=
    the_same_compact_dilation_has_its_actual_physical_gauge_limit Y hY X tr hX
      A t r G U a a₄ a₁₂ N' hA htReal hN' hBounds (fun n => (witness n).gaugeRead)
      (fun n => (witness n).criticalRead) hRead12 (fun n => (witness n).physicalRead)
  have hbZero : R (r : ℝ) b = 0 :=
    the_same_signed_coulomb_zero_persists_at_the_same_strong_limit X tr Tr defect Gphysical R
      hX hTr hMetric hR (fun n => (t (s n) : ℝ)) (r : ℝ) (fun n => a (s n)) b
      (fun n => (t (s n)).property) r.property htlim hValues (fun n => (witness (s n)).residualZero)
  have hbCut : ‖b₄‖ ≤ δ :=
    le_of_tendsto hStrong4.norm (Eventually.of_forall fun n => (witness (s n)).cutoff)
  have hFnRead (n : ℕ) : readClosed (fn n) =ᵐ[μ] fun x => (U n x : Matrix2) :=
    (hfn n).trans (witness n).gaugeRead
  obtain ⟨_, _, hDeckAE⟩ :=
    the_same_uniform_gauge_limit_keeps_its_actual_deck_read Γ rot τ fn U s F Ulim
      hFnRead (fun n => (witness n).deckRead) hStrong hF
  exact ⟨{ gaugeJet := Glim
           gauge := Ulim
           physical := b
           critical := b₄
           gaugeMeasurable := hUm
           gaugeRead := hGlim
           deckRead := hDeckAE
           criticalRead := hReadB
           cutoff := hbCut
           residualZero := hbZero
           physicalRead := hGaugeLim }⟩

set_option backward.isDefEq.respectTransparency false in
theorem the_same_small_energy_coulomb_branch_is_closed_and_contains_zero :
    ExpectedActualSmallEnergyCoulombBranchIsClosedAndContainsZero.{u} := by
  obtain ⟨X₂, tr₂, X, tr, I, A₂, A₃, C₃, C₄, C₁₂, η, hGraph₂, hGraph, hClosed₂,
      hClosed, hComplete₂, hComplete, hTrace, hA₂, hA₃, hC₃, hC₄, hC₁₂, hη, hBranch⟩ :=
    the_same_small_energy_coulomb_branch_has_its_actual_uniform_bounds
  refine ⟨X₂, tr₂, X, tr, I, A₂, A₃, C₃, C₄, C₁₂, η, hGraph₂, hGraph, hClosed₂,
    hClosed, hComplete₂, hComplete, hTrace, hA₂, hA₃, hC₃, hC₄, hC₁₂, hη, ?_⟩
  intro Tr _ defect g G ρ n R η₀ η₁ hTr hCoeff hR hg hPos hInv hη₀ hη₁ hSmall₂ hSmall₃
    hNear hDeriv δ hδ hδη
  obtain ⟨ε, hε, hEnergy⟩ :=
    hBranch Tr defect g G ρ n R η₀ η₁ hTr hCoeff hR hg hPos hInv hη₀ hη₁ hSmall₂
      hSmall₃ hNear hDeriv δ hδ hδη
  refine ⟨ε, hε, ?_⟩
  intro A hA hSmallEnergy Γ rot τ Y hY
  obtain ⟨F₂, F₃, N, hN, hCont₂, hCont₃, hRead⟩ := hEnergy A hA hSmallEnergy
  have hEstimates (t : Radius) (b : DilationWitness rot τ Y R A δ t) :=
    (hRead t).2.2 b.physical b.critical b.gauge
      (fun x i => b.gaugeJet.val.2.1 i x) (fun x k i => b.gaugeJet.val.2.2 i k x)
      b.residualZero b.criticalRead b.cutoff b.physicalRead
  have hUniform (t : Radius) (b : DilationWitness rot τ Y R A δ t) :
      ∃ a₁₂ : Fin 4 → Lp V 12 μ,
        (∀ j, (fun x : E4 => a₁₂ j x) =ᵐ[μ] fun x => (b.physical j).val.1 x) ∧
        ‖b.physical‖ + ‖a₁₂‖ ≤ N := by
    obtain ⟨_, _, _, _, _, a₁₂, _, _, hRep, hBound, _⟩ := hEstimates t b
    exact ⟨a₁₂, hRep, hBound⟩
  obtain ⟨hClosedRadii, hBase⟩ :=
    the_same_uniform_coulomb_branch_is_closed_and_contains_zero Γ rot τ X tr Y hGraph hY
      Tr defect G R hTr hCoeff.2.1 hR A hA δ N hδ.le hN hUniform
  refine ⟨F₂, F₃, N, hN, hCont₂, hCont₃, hClosedRadii, hBase, fun t =>
    ⟨(hRead t).1, (hRead t).2.1, ?_⟩⟩
  intro b
  obtain ⟨hNormal, hDelta, _, hBound₂, hStrict, a₁₂, _, _, hRep, hBound, _⟩ := hEstimates t b
  exact ⟨hNormal, hDelta, hStrict, hBound₂, a₁₂, hRep, hBound⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed

#print axioms KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed.the_same_uniform_coulomb_branch_is_closed_and_contains_zero
#print axioms KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed.the_same_small_energy_coulomb_branch_is_closed_and_contains_zero
