import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseTakesUniformActualBranchInputs
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricDefectHasItsActualGreenRows

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 220000

namespace KnotHolonomy.ProofExecution20261113.OriginalWholeDilationHasItsActualUniformNeumannInverse

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalUnitBallNeumannInverseTakesUniformActualBranchInputs
  (L3 L3Boundary L3Difference SecondJet bracket D weak gap)

def ExpectedActualWholeDilationNeumannBranchInput : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] L3Boundary), actualTraceGraph X tr →
  ∃ (W : Submodule ℝ SecondJet) (Trace : Submodule ℝ (L3Boundary × L3Difference)),
    (W : Set SecondJet) = {a | (∀ i, weak a.1 (a.2.1 i) i) ∧ ∀ i j, weak (a.2.1 i) (a.2.2 i j) j} ∧
    (Trace : Set (L3Boundary × L3Difference)) =
      {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[σ.prod σ] gap (fun θ => a.1 θ)} ∧
    IsClosed (W : Set SecondJet) ∧ CompleteSpace W ∧ IsClosed (Trace : Set (L3Boundary × L3Difference)) ∧
    CompleteSpace Trace ∧
    let Data := L3 × Trace
    ∃ (avg : W →L[ℝ] V) (defect : Data →L[ℝ] V),
      (∀ a : W, avg a = (μ Set.univ).toReal⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) ∧
      (∀ y : Data, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ θ : Sphere, y.2.val.1 θ ∂σ)) ∧
      let W₀ := LinearMap.ker avg.toLinearMap
      let Y₀ := LinearMap.ker defect.toLinearMap
      IsClosed (W₀ : Set W) ∧ CompleteSpace W₀ ∧ IsClosed (Y₀ : Set Data) ∧ CompleteSpace Y₀ ∧
      ∃ grad : W₀ →L[ℝ] (Fin 4 → X),
        (∀ u : W₀, ∀ j, (grad u j).val = (u.val.val.2.1 j, u.val.val.2.2 j)) ∧
        ∃ (κ ε Cinv : ℝ), 0 < κ ∧ 0 < ε ∧ 0 ≤ Cinv ∧
          ∀ (g G : MetricField) (ρ : E4 → ℝ),
            (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → ContDiff ℝ ∞ ρ →
            (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
            (∀ x ∈ ClosedBall,
              (g x).PosDef ∧ ρ x = Real.sqrt (g x).det ∧ 0 < ρ x ∧ G x = ρ x • (g x)⁻¹) →
            (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ κ) →
            (∀ x ∈ ClosedBall, ∀ i j k : Fin 4, |D (fun z => G z i j) k x| ≤ κ) →
            ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
              let gᵣ := fun x : E4 => g (r • x)
              let Gᵣ := fun x : E4 => G (r • x)
              let ρᵣ := fun x : E4 => ρ (r • x)
              let n := fun θ : Sphere =>
                let x : E4 := θ
                let u := fun i : Fin 4 => x i
                (Real.sqrt (dotProduct u (((gᵣ x)⁻¹).mulVec u)))⁻¹ • ((gᵣ x)⁻¹).mulVec u
              ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
                (∀ j, (fun x : E4 => a₄ j x) =ᵐ[μ] fun x => (a j).val.1 x) →
                ‖a₄‖ < ε →
                (fun x : E4 => -(ρᵣ x)⁻¹ •
                  (∑ i : Fin 4, ∑ j : Fin 4,
                    (D (fun y : E4 => Gᵣ y i j) i x • (a j).val.1 x + Gᵣ x i j • (a j).val.2 i x)))
                    =ᵐ[μ] 0 →
                (fun θ : Sphere => ∑ j : Fin 4, n θ j • tr (a j) θ) =ᵐ[σ] 0 →
                ∃ (c : Fin 4 → Lp V 4 μ) (L : W₀ →L[ℝ] Y₀) (K : Y₀ →L[ℝ] W₀),
                  (∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => ∑ j : Fin 4, Gᵣ x i j • (a j).val.1 x) ∧
                  L.comp K = ContinuousLinearMap.id ℝ Y₀ ∧ K.comp L = ContinuousLinearMap.id ℝ W₀ ∧
                  (∀ y : Y₀, ‖(K y).val.val‖ ≤ Cinv * ‖y.val‖) ∧
                  ∀ u : W₀,
                    ((fun x : E4 => (L u).val.1 x) =ᵐ[μ]
                      fun x => (∑ i : Fin 4, ∑ j : Fin 4,
                        (D (fun y : E4 => Gᵣ y i j) i x • u.val.val.2.1 j x +
                          Gᵣ x i j • u.val.val.2.2 j i x)) +
                        ∑ i : Fin 4, bracket (c i x) (u.val.val.2.1 i x)) ∧
                    ((fun θ : Sphere => (L u).val.2.val.1 θ) =ᵐ[σ]
                      fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
                        ((θ : E4) i * Gᵣ (θ : E4) i j) • tr (grad u j) θ))



open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (smoothRead)
open private actual_parent_branch same_physical_signed_rows same_metric_coulomb_columns
  coefficient_rows_stay_small metricDefectRows BracketRows InverseRows PhysicalRows MeanZero Compatible NoFlux
  weakPair weak_pair_reorder trace_first_slot_eq ParentDilation from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseTakesUniformActualBranchInputs
open private unit_dilation_closed from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualPhysicalWeightedNeumannInverse
open private neumann_inverse_of_small_metric_defect from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualCurvedNeumannInverse

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 300000
set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev TraceAmbient := L3Boundary × L3Difference
private abbrev L4 := Lp V 4 μ

private theorem flat_bracket_inverse
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    {avg : W →L[ℝ] V} {defect : (L3 × Trace) →L[ℝ] V}
    {Tr : X →L[ℝ] Trace} {grad : MeanZero avg →L[ℝ] (Fin 4 → X)}
    {Lflat : MeanZero avg →L[ℝ] Compatible defect} {ε Λ : ℝ}
    (hDilation : ParentDilation Tr grad Lflat ε Λ) :
    ∀ c : Fin 4 → L4, NoFlux c → (∑ i : Fin 4, ‖c i‖) < ε →
      ∃ (Pa : MeanZero avg →L[ℝ] Compatible defect) (Ja : Compatible defect →L[ℝ] MeanZero avg),
        BracketRows avg defect c Pa ∧ InverseRows (Lflat + Pa) Ja Λ := by
  let g : MetricField := fun _ => 1
  have hg (i j : Fin 4) : ContDiff ℝ ∞ (fun x => g x i j) := contDiff_const
  have hPos : ∀ x ∈ ClosedBall, (g x).PosDef := fun _ _ => Matrix.PosDef.one
  obtain ⟨ρ, G, r₀, _, _, _, _, hr₀, _, hAt⟩ := hDilation g hg hPos rfl
  obtain ⟨E, _, hBracket⟩ := hAt (r₀ / 2) (half_pos hr₀) (half_lt_self hr₀).le
  intro c hNoFlux hSmall
  obtain ⟨Pa, Ja, _, hPa, hJa, _⟩ := hBracket c hNoFlux hSmall
  exact ⟨Pa, Ja, hPa, hJa⟩

private theorem scaled_coefficient_derivative (G : MetricField)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j))
    (r : ℝ) (x : E4) (i j k : Fin 4) :
    D (fun y : E4 => G (r • y) i j) k x = r * D (fun y : E4 => G y i j) k (r • x) := by
  have hScale : HasFDerivAt (fun y : E4 => r • y)
      (r • ContinuousLinearMap.id ℝ E4) x := (hasFDerivAt_id x).const_smul r
  let A : E4 →L[ℝ] ℝ := fderiv ℝ (fun y : E4 => G y i j) (r • x)
  have hAt : HasFDerivAt (fun y : E4 => G (r • y) i j)
      (A.comp (r • ContinuousLinearMap.id ℝ E4)) x :=
    ((hG i j).differentiable (by simp) (r • x)).hasFDerivAt.comp x hScale
  calc
    _ = A (r • S4StereographicMetric.basis k) :=
      DFunLike.congr_fun hAt.fderiv (S4StereographicMetric.basis k)
    _ = _ := A.map_smul r (S4StereographicMetric.basis k)

private theorem coefficient_abs_le_two {G : MetricField} {κ : ℝ}
    (hκ : κ ≤ 1) (hValue : ∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ κ) :
    ∀ x ∈ ClosedBall, ∀ i j : Fin 4, |G x i j| ≤ 2 := by
  intro x hx i j
  let a : ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
  have ha : |a| ≤ 1 := by by_cases h : i = j <;> simp [a, Matrix.one_apply, h]
  calc
    |G x i j| = |(G x i j - a) + a| := congrArg abs (sub_add_cancel _ _).symm
    _ ≤ |G x i j - a| + |a| := abs_add_le _ _
    _ ≤ κ + 1 := add_le_add (hValue x hx i j) ha
    _ ≤ 2 := by linarith only [hκ]

private def SmallMetricDefect
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    (avg : W →L[ℝ] V) (defect : (L3 × Trace) →L[ℝ] V)
    (Tr : X →L[ℝ] Trace) (grad : MeanZero avg →L[ℝ] (Fin 4 → X)) (Λ κ : ℝ) : Prop :=
  ∀ G : MetricField, (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
    (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ κ) →
    (∀ x ∈ ClosedBall, ∀ i j k : Fin 4, |D (fun y : E4 => G y i j) k x| ≤ κ) →
    ∃ E : MeanZero avg →L[ℝ] Compatible defect,
      ‖E‖ ≤ (2 * (Λ + 1))⁻¹ ∧ metricDefectRows avg defect Tr grad G E

private theorem whole_dilation_defect_rows
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    (avg : W →L[ℝ] V) (defect : (L3 × Trace) →L[ℝ] V)
    (tr : X →L[ℝ] L3Boundary) (hGraph : actualTraceGraph X tr)
    (Tr : X →L[ℝ] Trace) (grad : MeanZero avg →L[ℝ] (Fin 4 → X))
    (hTrace : (Trace : Set TraceAmbient) =
      {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[σ.prod σ] gap (fun θ => a.1 θ)})
    (hTraceComplete : CompleteSpace Trace)
    (hW : (W : Set SecondJet) =
      {a | (∀ i, weak a.1 (a.2.1 i) i) ∧ ∀ i j, weak (a.2.1 i) (a.2.2 i j) j})
    (hDefect : ∀ y : L3 × Trace, defect y =
      (∫ x : E4, y.1 x ∂μ) + (∫ θ : Sphere, y.2.val.1 θ ∂σ))
    (hTrSmooth : ∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → smoothRead a.val F →
      (fun θ : Sphere => (Tr a).val.1 θ) =ᵐ[σ] fun θ => F (θ : E4))
    (hGrad : ∀ u : MeanZero avg, ∀ j, (grad u j).val = (u.val.val.2.1 j, u.val.val.2.2 j))
    (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ SmallMetricDefect avg defect Tr grad Λ κ := by
  have hWPair : (W : Set SecondJet) =
      {a | weakPair (a.1, a.2.1) ∧ ∀ i : Fin 4, weakPair (a.2.1 i, a.2.2 i)} :=
    hW.trans (Set.ext fun a =>
      and_congr (weak_pair_reorder (a.1, a.2.1)).symm
        (forall_congr' fun i => (weak_pair_reorder (a.2.1 i, a.2.2 i)).symm))
  have hSupplied :=
    OriginalUnitBallP3MetricDefectHasItsActualGreenRows.the_same_unit_ball_p3_metric_defect_has_its_actual_green_rows
      Trace hTrace hTraceComplete
  obtain ⟨Xrow, hXrow, TrRow, C, hC, _, _, hRead, _, _, hSupplyRows⟩ := hSupplied
  have hDom : Xrow = X := SetLike.coe_injective (hXrow.trans hGraph.1.symm)
  subst Xrow
  obtain ⟨gradRow, _, hGradRow, hRows⟩ := hSupplyRows W hWPair avg defect hDefect
  have hGradEq (u : MeanZero avg) (j : Fin 4) : gradRow u j = grad u j :=
    Subtype.ext ((hGradRow u j).trans (hGrad u j).symm)
  have hTr := trace_first_slot_eq hGraph Tr hTrSmooth
  have hTrRow := trace_first_slot_eq hGraph TrRow (fun F a hs hc ha => (hRead F a hs hc ha).1)
  have hSphere :=
    OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel.the_same_original_sphere_trace_has_its_actual_chord_cap_kernel
  obtain ⟨hChord, K, hK, _, hKernel⟩ := hSphere
  let A : ℝ := 16 * (1 + (2 + K ^ (1 / 3 : ℝ)) * C)
  let budget : ℝ := (2 * (Λ + 1))⁻¹
  let δ : ℝ := budget / (2 * A)
  let κ : ℝ := min 1 δ
  have hA : 0 < A := by dsimp only [A]; positivity
  have hBudget : 0 < budget := by dsimp only [budget]; positivity
  have hDenom : 0 < 2 * A := mul_pos (by norm_num) hA
  have hδ : 0 < δ := div_pos hBudget hDenom
  have hκ : 0 < κ := lt_min (by norm_num) hδ
  have hκδ : κ ≤ δ := min_le_right _ _
  have hTarget : A * (κ + κ) ≤ budget := calc
    A * (κ + κ) ≤ A * (δ + δ) := mul_le_mul_of_nonneg_left (add_le_add hκδ hκδ) hA.le
    _ = δ * (2 * A) := by ring
    _ = budget := div_mul_cancel₀ _ hDenom.ne'
  refine ⟨κ, hκ, min_le_left _ _, ?_⟩
  intro G hG hValue hDerivative
  let Gdiff : MetricField := fun x => G x - 1
  have hClosed : ∀ᵐ x ∂μ, x ∈ ClosedBall :=
    (ae_restrict_mem (μ := (volume : Measure E4)) measurableSet_ball).mono
      fun _ hx => Metric.ball_subset_closedBall hx
  have hSmooth (i j : Fin 4) : ContDiff ℝ ∞ (fun x => Gdiff x i j) :=
    (hG i j).sub contDiff_const
  have hValueAE (i j : Fin 4) : ∀ᵐ x ∂μ, |Gdiff x i j| ≤ κ :=
    hClosed.mono fun x hx => hValue x hx i j
  have hDerivativeAE (i j k : Fin 4) : ∀ᵐ x ∂μ, |D (fun y => Gdiff y i j) k x| ≤ κ := by
    filter_upwards [hClosed] with x hx
    change |fderiv ℝ (fun y : E4 => G y i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)
      x (S4StereographicMetric.basis k)| ≤ κ
    rw [fderiv_sub_const]
    exact hDerivative x hx i j k
  obtain ⟨E, hENorm, hE⟩ :=
    hRows Gdiff κ κ K hκ.le hκ.le hK hSmooth hValueAE hDerivativeAE hKernel hChord
  refine ⟨E, hENorm.trans hTarget, ?_⟩
  intro u
  refine ⟨?_, ?_⟩
  · change (fun x : E4 => (E u).val.1 x) =ᵐ[μ]
      fun x => ∑ i : Fin 4, ∑ j : Fin 4,
        (D (fun y => Gdiff y i j) i x • (grad u j).val.1 x + Gdiff x i j • (grad u j).val.2 i x)
    have hBulk := (hE u).1
    simp only [hGradEq] at hBulk
    exact hBulk
  · refine (hE u).2.1.trans ?_
    simp only [hGradEq]
    apply Eventually.of_forall
    intro θ
    apply congrArg (fun v : V => -v)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun b : L3Boundary => ((θ : E4) i * Gdiff (θ : E4) i j) • b θ)
      ((hTrRow (grad u j)).trans (hTr (grad u j)).symm)

private def WholeMetricFamily
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    (avg : W →L[ℝ] V) (defect : (L3 × Trace) →L[ℝ] V)
    (tr : X →L[ℝ] L3Boundary) (grad : MeanZero avg →L[ℝ] (Fin 4 → X))
    (κ ε Cinv : ℝ) : Prop :=
  ∀ (g G : MetricField) (ρ : E4 → ℝ),
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → ContDiff ℝ ∞ ρ →
    (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
    (∀ x ∈ ClosedBall,
      (g x).PosDef ∧ ρ x = Real.sqrt (g x).det ∧ 0 < ρ x ∧ G x = ρ x • (g x)⁻¹) →
    (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ κ) →
    (∀ x ∈ ClosedBall, ∀ i j k : Fin 4, |D (fun z => G z i j) k x| ≤ κ) →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      let gᵣ := fun x : E4 => g (r • x)
      let Gᵣ := fun x : E4 => G (r • x)
      let ρᵣ := fun x : E4 => ρ (r • x)
      let n := fun θ : Sphere =>
        let x : E4 := θ
        let u := fun i : Fin 4 => x i
        (Real.sqrt (dotProduct u (((gᵣ x)⁻¹).mulVec u)))⁻¹ • ((gᵣ x)⁻¹).mulVec u
      ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
        (∀ j, (fun x : E4 => a₄ j x) =ᵐ[μ] fun x => (a j).val.1 x) →
        ‖a₄‖ < ε →
        (fun x : E4 => -(ρᵣ x)⁻¹ •
          (∑ i : Fin 4, ∑ j : Fin 4,
            (D (fun y : E4 => Gᵣ y i j) i x • (a j).val.1 x + Gᵣ x i j • (a j).val.2 i x)))
            =ᵐ[μ] 0 →
        (fun θ : Sphere => ∑ j : Fin 4, n θ j • tr (a j) θ) =ᵐ[σ] 0 →
        ∃ (c : Fin 4 → Lp V 4 μ) (L : (MeanZero avg) →L[ℝ] (Compatible defect)) (K : (Compatible defect) →L[ℝ] (MeanZero avg)),
          (∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => ∑ j : Fin 4, Gᵣ x i j • (a j).val.1 x) ∧
          L.comp K = ContinuousLinearMap.id ℝ (Compatible defect) ∧ K.comp L = ContinuousLinearMap.id ℝ (MeanZero avg) ∧
          (∀ y : (Compatible defect), ‖(K y).val.val‖ ≤ Cinv * ‖y.val‖) ∧
          ∀ u : (MeanZero avg),
            ((fun x : E4 => (L u).val.1 x) =ᵐ[μ]
              fun x => (∑ i : Fin 4, ∑ j : Fin 4,
                (D (fun y : E4 => Gᵣ y i j) i x • u.val.val.2.1 j x +
                  Gᵣ x i j • u.val.val.2.2 j i x)) +
                ∑ i : Fin 4, bracket (c i x) (u.val.val.2.1 i x)) ∧
            ((fun θ : Sphere => (L u).val.2.val.1 θ) =ᵐ[σ]
              fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
                ((θ : E4) i * Gᵣ (θ : E4) i j) • tr (grad u j) θ))

private theorem whole_metric_family
    {W : Submodule ℝ SecondJet} {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ (Jet 3)}
    (avg : W →L[ℝ] V) (defect : (L3 × Trace) →L[ℝ] V)
    (tr : X →L[ℝ] L3Boundary) (hGraph : actualTraceGraph X tr)
    (Tr : X →L[ℝ] Trace) (grad : MeanZero avg →L[ℝ] (Fin 4 → X))
    (Lflat : MeanZero avg →L[ℝ] Compatible defect)
    (hTrace : (Trace : Set TraceAmbient) =
      {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[σ.prod σ] gap (fun θ => a.1 θ)})
    (hTraceComplete : CompleteSpace Trace) (hAComplete : CompleteSpace (MeanZero avg))
    (κ εflat Λ : ℝ) (hκ : 0 < κ) (hκOne : κ ≤ 1) (hΛ : 0 ≤ Λ)
    (hDilation : ParentDilation Tr grad Lflat εflat Λ)
    (hMetricDefect : SmallMetricDefect avg defect Tr grad Λ κ)
    (hSigned : ∀ (G : MetricField), (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
      ∀ (E Pa : MeanZero avg →L[ℝ] Compatible defect) (c : Fin 4 → L4),
        metricDefectRows avg defect Tr grad G E → BracketRows avg defect c Pa →
        PhysicalRows avg defect tr grad G (Lflat + Pa + E) c) :
    WholeMetricFamily avg defect tr grad κ (εflat / (1 + 16 * 2)) (2 * Λ) := by
  have hFlat := flat_bracket_inverse hDilation
  intro g G ρ hg hρ hG hField hValue hDerivative r hr hrOne
  try dsimp only
  let gᵣ : MetricField := fun x => g (r • x)
  let Gᵣ : MetricField := fun x => G (r • x)
  let ρᵣ : E4 → ℝ := fun x => ρ (r • x)
  have hArg : ContDiff ℝ ∞ (fun x : E4 => r • x) := ContDiff.const_smul r contDiff_id
  have hgᵣ (i j : Fin 4) : ContDiff ℝ ∞ (fun x => gᵣ x i j) := (hg i j).comp hArg
  have hGᵣ (i j : Fin 4) : ContDiff ℝ ∞ (fun x => Gᵣ x i j) := (hG i j).comp hArg
  have hMaps (x : E4) (hx : x ∈ ClosedBall) : r • x ∈ ClosedBall :=
    unit_dilation_closed r hr hrOne x hx
  have hValueᵣ (x : E4) (hx : x ∈ ClosedBall) (i j : Fin 4) : |(Gᵣ x - 1) i j| ≤ κ :=
    hValue (r • x) (hMaps x hx) i j
  have hDerivativeᵣ (x : E4) (hx : x ∈ ClosedBall) (i j k : Fin 4) :
      |D (fun y => Gᵣ y i j) k x| ≤ κ := by
    calc
      |D (fun y => Gᵣ y i j) k x| = |r * D (fun y : E4 => G y i j) k (r • x)| :=
        congrArg abs (scaled_coefficient_derivative G hG r x i j k)
      _ = r * |D (fun y : E4 => G y i j) k (r • x)| := by rw [abs_mul, abs_of_nonneg hr]
      _ ≤ r * κ := mul_le_mul_of_nonneg_left (hDerivative (r • x) (hMaps x hx) i j k) hr
      _ ≤ κ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hrOne hκ.le
  obtain ⟨E, hENorm, hE⟩ := hMetricDefect Gᵣ hGᵣ hValueᵣ hDerivativeᵣ
  intro a a₄ hMatch hSmall hδ haNormal
  obtain ⟨c, hc, hNoFlux⟩ := same_metric_coulomb_columns tr hGraph Trace hTrace hTraceComplete
    gᵣ Gᵣ ρᵣ hgᵣ (fun x hx => (hField _ (hMaps x hx)).1)
    (fun x hx => (hField _ (hMaps x hx)).2) a a₄ hMatch hδ haNormal
  have hcSmall : (∑ i : Fin 4, ‖c i‖) < εflat :=
    coefficient_rows_stay_small Gᵣ 2 εflat (by norm_num) hGᵣ
      (coefficient_abs_le_two hκOne hValueᵣ) a a₄ c hMatch hc hSmall
  obtain ⟨Pa, Ja, hPa, hJa⟩ := hFlat c hNoFlux hcSmall
  obtain ⟨_, K, _, _, _, hK, hLK, hKL⟩ :=
    @neumann_inverse_of_small_metric_defect (MeanZero avg) (Compatible defect)
      _ _ hAComplete _ _
      (Lflat + Pa : MeanZero avg →L[ℝ] Compatible defect) E Ja Λ hΛ hJa.2.2 hENorm hJa.1 hJa.2.1
  exact ⟨c, (Lflat + Pa + E : MeanZero avg →L[ℝ] Compatible defect), K, hc, hLK, hKL, hK,
    hSigned Gᵣ hGᵣ E Pa c hE hPa⟩

set_option backward.isDefEq.respectTransparency true in
theorem the_same_whole_dilation_has_its_actual_uniform_neumann_inverse :
    ExpectedActualWholeDilationNeumannBranchInput := by
  intro X tr hGraph
  obtain ⟨W, Trace, hW, hTrace, hWClosed, hWComplete, hTraceClosed, hTraceComplete,
    avg, defect, hAvg, hDefect, hAClosed, hAComplete, hYClosed, hYComplete, TrFlat, grad,
    Lflat, hTrFlatSmooth, hGrad, hLBulk, hLGreen, εflat, Λ, hεflat, hΛ, hDilation⟩ :=
    actual_parent_branch X tr hGraph
  have hSigned := same_physical_signed_rows avg defect tr hGraph TrFlat grad Lflat
    hTrace hTraceComplete hW hDefect hTrFlatSmooth hGrad hLBulk hLGreen
  obtain ⟨κ, hκ, hκOne, hMetricDefect⟩ :=
    whole_dilation_defect_rows avg defect tr hGraph TrFlat grad hTrace hTraceComplete
      hW hDefect hTrFlatSmooth hGrad Λ hΛ
  let ε : ℝ := εflat / (1 + 16 * 2)
  have hε : 0 < ε := div_pos hεflat (by norm_num)
  have hWhole := whole_metric_family avg defect tr hGraph TrFlat grad Lflat
    hTrace hTraceComplete hAComplete κ εflat Λ hκ hκOne hΛ hDilation hMetricDefect hSigned
  exact ⟨W, Trace, hW, hTrace, hWClosed, hWComplete, hTraceClosed, hTraceComplete, avg, defect,
    hAvg, hDefect, hAClosed, hAComplete, hYClosed, hYComplete, grad, hGrad,
    κ, ε, 2 * Λ, hκ, hε, mul_nonneg (by norm_num) hΛ, hWhole⟩

#print axioms the_same_whole_dilation_has_its_actual_uniform_neumann_inverse

end KnotHolonomy.ProofExecution20261113.OriginalWholeDilationHasItsActualUniformNeumannInverse
