import KnotHolonomy.ProofExecution20261113.OriginalLocalMatrixFirstRowsHaveOneContinuousRepresentativeOnTheActualOpenSet
import KnotHolonomy.ProofExecution20261113.OriginalContinuousFirstComparisonRowsRecoverTheirActualClassicalDerivatives

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
set_option maxRecDepth 18000
set_option maxHeartbeats 48000000
open OriginalLocalMatrixFirstRowsHaveOneContinuousRepresentativeOnTheActualOpenSet
open OriginalContinuousFirstComparisonRowsRecoverTheirActualClassicalDerivatives
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (the_actual_special_unitary_chart_matrices_have_their_uniform_bounds)
set_option maxHeartbeats 54000000

namespace KnotHolonomy.ProofExecution20261113.OriginalIndividualGaugesHaveTheirPointwiseClassicalEquationsOnTheOpenCore

open private memLp_matrix_mul_top memLp_matrixRead isFiniteMeasure_restrict_of_subset_ball from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
open private isClosed_SU2 from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

/-- The same bound controls each matrix read on the restricted measure.
Continuity is only assumed inside O. -/
private theorem bounded_coefficient_read
    (O : Set E4) (hO : IsOpen O)
    (b : E4 → V) (hb : ContinuousOn b O)
    (B : ℝ) (hB : ∀ x ∈ O, ‖b x‖ ≤ B) :
    MemLp (fun x => matrixRead (b x)) ⊤ ((volume : Measure E4).restrict O) ∧
      ContinuousOn (fun x => matrixRead (b x)) O := by
  let η := (volume : Measure E4).restrict O
  have hmeas : AEStronglyMeasurable b η :=
    hb.aestronglyMeasurable hO.measurableSet
  have hbound : ∀ᵐ x ∂η, ‖b x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    exact hB x hx
  have htop : MemLp b ⊤ η :=
    memLp_top_of_bound hmeas B hbound
  refine ⟨memLp_matrixRead htop, ?_⟩
  obtain ⟨read, _, hread, _, _, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have heq : (fun x => matrixRead (b x)) = read ∘ b :=
    funext fun x => (hread (b x)).symm
  rw [heq]
  exact read.continuous.comp_continuousOn hb

/-- The order of the two products is fixed by the supplied weak equation.
Both products are essentially bounded, so the original L² derivative
itself lies in L⁶ on the bounded domain. -/
private theorem sixth_power_of_equation
    (O : Set E4) (hOB : O ⊆ Ball)
    (u b c p : E4 → Matrix2)
    (hu : MemLp u ⊤ ((volume : Measure E4).restrict O))
    (hb : MemLp b ⊤ ((volume : Measure E4).restrict O))
    (hc : MemLp c ⊤ ((volume : Measure E4).restrict O))
    (heq : ∀ᵐ x ∂(volume : Measure E4).restrict O,
      p x = u x * b x - c x * u x) :
    MemLp p 6 ((volume : Measure E4).restrict O) := by
  let η := (volume : Measure E4).restrict O
  letI : IsFiniteMeasure η :=
    isFiniteMeasure_restrict_of_subset_ball hOB
  have hleft : MemLp (fun x => u x * b x) ⊤ η :=
    memLp_matrix_mul_top hu hb
  have hright : MemLp (fun x => c x * u x) ⊤ η :=
    memLp_matrix_mul_top hc hu
  have hdifference : MemLp (fun x => u x * b x - c x * u x) ⊤ η :=
    hleft.sub hright
  have htransfer : (fun x => u x * b x - c x * u x) =ᵐ[η] p := by
    filter_upwards [heq] with x hx
    exact hx.symm
  have hp : MemLp p ⊤ η :=
    MemLp.ae_eq htransfer hdifference
  exact hp.mono_exponent le_top

/-- The closed constraint is imposed on the whole open set before
forming the subtype. Outside the open set use the identity element. -/
private theorem special_unitary_lift
    (O : Set E4) (hO : IsOpen O) (U : E4 → SU2)
    (P : Fin 4 → E4 → Matrix2)
    (hu : MemLp (fun x => (U x : Matrix2)) 6 ((volume : Measure E4).restrict O))
    (hP : ∀ j, MemLp (P j) 6 ((volume : Measure E4).restrict O) ∧
      overlapWeakDerivative O (fun x => (U x : Matrix2)) (P j) j) :
    ∃ W : E4 → SU2,
      (W =ᵐ[(volume : Measure E4).restrict O] U) ∧
      ContinuousOn (fun x => (W x : Matrix2)) O := by
  classical
  let η := (volume : Measure E4).restrict O
  let u (x : E4) : Matrix2 := U x
  obtain ⟨F, hF, hFu, _, hclosed⟩ :=
    the_first_weak_matrix_rows_in_sixth_power_have_one_continuous_value_on_the_whole_open_set
      O u P hO hu hP
  let Z := (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2)
  have huZ : ∀ᵐ x ∂η, u x ∈ Z :=
    Eventually.of_forall fun x => (U x).property
  have hFZ : MapsTo F O Z :=
    hclosed Z isClosed_SU2 huZ
  let W (x : E4) : SU2 :=
    if hx : x ∈ O then ⟨F x, hFZ hx⟩ else 1
  have hWF : EqOn (fun x => (W x : Matrix2)) F O := by
    intro x hx
    dsimp only [W]
    rw [dite_eq_left hx]
  have hWU : W =ᵐ[η] U := by
    filter_upwards [ae_restrict_mem hO.measurableSet, hFu] with x hx hxeq
    apply Subtype.ext
    exact (hWF hx).trans hxeq
  exact ⟨W, hWU, hF.congr hWF⟩

/-- Matrix multiplication is continuous for the chosen elementwise
matrix norm. Each entry uses a finite sum of complex products. -/
private theorem continuous_matrix_product
    (O : Set E4) (f g : E4 → Matrix2)
    (hf : ContinuousOn f O) (hg : ContinuousOn g O) :
    ContinuousOn (fun x => f x * g x) O := by
  intro x hx
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun k _ =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hf x hx) i) k).mul
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hg x hx) k) j)

/-- Read the continuous equation using the same representative on both
sides. The last equality is with the original weak derivative. -/
private theorem continuous_equation_rows
    (O : Set E4) (W U : E4 → SU2)
    (B C P : Fin 4 → E4 → Matrix2)
    (hWU : W =ᵐ[(volume : Measure E4).restrict O] U)
    (hW : ContinuousOn (fun x => (W x : Matrix2)) O)
    (hB : ∀ j, ContinuousOn (B j) O)
    (hC : ∀ j, ContinuousOn (C j) O)
    (hP : ∀ᵐ x ∂(volume : Measure E4).restrict O, ∀ j,
      P j x = (U x : Matrix2) * B j x - C j x * (U x : Matrix2)) :
    let D := fun j x => (W x : Matrix2) * B j x - C j x * (W x : Matrix2)
    (∀ j, ContinuousOn (D j) O) ∧
      ∀ j, D j =ᵐ[(volume : Measure E4).restrict O] P j := by
  intro D
  let H (x : E4) : Matrix2 := W x
  constructor
  · intro j
    have hleft : ContinuousOn (fun x => H x * B j x) O :=
      continuous_matrix_product O H (B j) hW (hB j)
    have hright : ContinuousOn (fun x => C j x * H x) O :=
      continuous_matrix_product O (C j) H (hC j) hW
    exact hleft.sub hright
  · intro j
    filter_upwards [hWU, hP] with x hx hpx
    change (W x : Matrix2) * B j x - C j x * (W x : Matrix2) = P j x
    rw [hx]
    exact (hpx j).symm

theorem one_special_unitary_representative_of_the_actual_weak_gauge_satisfies_the_full_classical_equation_at_every_interior_point :
  ∀ (O : Set E4) (G : GaugeSecondJet) (U : E4 → SU2)
    (A a : Fin 4 → E4 → V),
    let η := (volume : Measure E4).restrict O
    let e := S4StereographicMetric.basis
    IsOpen O → O ⊆ Ball → weakMatrixSecond G →
    ((fun x => G.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
    (∀ j, ContinuousOn (A j) O ∧ ContinuousOn (a j) O) →
    (∃ B : ℝ, ∀ j x, x ∈ O → ‖A j x‖ ≤ B ∧ ‖a j x‖ ≤ B) →
    (∀ᵐ x ∂η, ∀ j, G.2.1 j x = (U x : Matrix2) * matrixRead (A j x) -
      matrixRead (a j x) * (U x : Matrix2)) →
    ∃ W : E4 → SU2,
      (W =ᵐ[η] U) ∧ ContDiffOn ℝ 1 (fun x => (W x : Matrix2)) O ∧
      (∀ x ∈ O, ∀ j, fderiv ℝ (fun y => (W y : Matrix2)) x (e j) =
        (W x : Matrix2) * matrixRead (A j x) - matrixRead (a j x) * (W x : Matrix2)) ∧
      ∀ᵐ x ∂η, ∀ j, fderiv ℝ (fun y => (W y : Matrix2)) x (e j) = G.2.1 j x := by
  intro O G U A a η e hO hOB hweak hGU hcont hbound hequation
  letI : IsFiniteMeasure η :=
    isFiniteMeasure_restrict_of_subset_ball hOB
  let u (x : E4) : Matrix2 := U x
  let P (j : Fin 4) (x : E4) : Matrix2 := G.2.1 j x
  let b (j : Fin 4) (x : E4) := matrixRead (A j x)
  let c (j : Fin 4) (x : E4) := matrixRead (a j x)

  -- Restrict the supplied second jet, keeping its first derivative.
  obtain ⟨hu, hderiv⟩ :=
    the_actual_weak_gauges_restrict_to_their_original_overlap
      O G U hO hOB hweak hGU
  have huTop : MemLp u ⊤ η := hu
  have huSix : MemLp u 6 η :=
    huTop.mono_exponent le_top
  have hweakRows (j : Fin 4) : overlapWeakDerivative O u (P j) j :=
    (hderiv j).2

  -- Keep both coefficient reads in their original order.
  obtain ⟨B, hB⟩ := hbound
  have hsource (j : Fin 4) :
      MemLp (b j) ⊤ η ∧ ContinuousOn (b j) O :=
    bounded_coefficient_read O hO (A j) (hcont j).1 B
      (fun x hx => (hB j x hx).1)
  have htarget (j : Fin 4) :
      MemLp (c j) ⊤ η ∧ ContinuousOn (c j) O :=
    bounded_coefficient_read O hO (a j) (hcont j).2 B
      (fun x hx => (hB j x hx).2)
  have hpoint (j : Fin 4) :
      ∀ᵐ x ∂η, P j x = u x * b j x - c j x * u x := by
    filter_upwards [hequation] with x hx
    exact hx j
  have hSix (j : Fin 4) : MemLp (P j) 6 η :=
    sixth_power_of_equation O hOB u (b j) (c j) (P j)
      huTop (hsource j).1 (htarget j).1 (hpoint j)
  have hrows (j : Fin 4) :
      MemLp (P j) 6 η ∧ overlapWeakDerivative O u (P j) j :=
    ⟨hSix j, hweakRows j⟩

  -- The gauge constraint holds everywhere on O for this representative.
  obtain ⟨W, hWU, hW⟩ :=
    special_unitary_lift O hO U P huSix hrows
  let H (x : E4) : Matrix2 := W x
  have hHu : H =ᵐ[η] u := by
    filter_upwards [hWU] with x hx
    exact congrArg (fun z : SU2 => (z : Matrix2)) hx
  let D (j : Fin 4) (x : E4) : Matrix2 :=
    H x * b j x - c j x * H x
  obtain ⟨hD, hDP⟩ :=
    continuous_equation_rows O W U b c P hWU hW
      (fun j => (hsource j).2) (fun j => (htarget j).2) hequation

  -- Use the entire open domain for both arguments of the local
  -- derivative theorem. No smaller exceptional domain is needed.
  obtain ⟨hC1, _, hclassical⟩ :=
    a_continuous_pair_and_its_continuous_first_weak_rows_already_recover_the_actual_matrix_derivative
      O O u P H D hO (Subset.refl O) huTop hrows hW hD hHu hDP
  have hread (x : E4) (hx : x ∈ O) (j : Fin 4) :
      fderiv ℝ H x (e j) = H x * b j x - c j x * H x :=
    hclassical j x hx
  have hsame : ∀ᵐ x ∂η, ∀ j, fderiv ℝ H x (e j) = P j x := by
    have hcommon : ∀ᵐ x ∂η, ∀ j, D j x = P j x :=
      Filter.eventually_all.mpr hDP
    filter_upwards [ae_restrict_mem hO.measurableSet, hcommon] with x hx hmatch
    intro j
    exact (hclassical j x hx).trans (hmatch j)
  exact ⟨W, hWU, hC1, hread, hsame⟩

end KnotHolonomy.ProofExecution20261113.OriginalIndividualGaugesHaveTheirPointwiseClassicalEquationsOnTheOpenCore
