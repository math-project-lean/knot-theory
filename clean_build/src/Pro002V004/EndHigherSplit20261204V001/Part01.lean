import Pro002V004.OriginalActualBodyHigherAssembly
import Pro002V004.OriginalEndNativeTimeReferenceAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTupleBound
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrderedTensorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Geometry.Manifold.BumpFunction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
import Pro002V004.OriginalCompactLocalReferenceAssembly
import Pro002V004.OriginalReferenceRealizedRowsWithoutTargetFrame
import Mathlib.Order.Interval.Finset.Nat
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeScalarCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedBodyAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Pro002V004.OriginalEndFiniteOverlapEnergy
import Pro002V004.OriginalEndNativeSourceAndLocalSlot
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenEndNonempty

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit1

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open OriginalASDMeasuredPRO002AxisHigherAffineWeakTransport
open scoped Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace Pro002V004.OriginalEndQuantitativeAffineWeakRead

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev F (r : ℕ) := EuclideanSpace ℝ (Fin r)
abbrev Word := List (Fin 4)
abbrev Slots (r : ℕ) (O : Set V) :=
  Word → Lp (F r) 2 ((volume : Measure V).restrict O)

/-- The fixed affine chart has one actual ordered-jet bound before the
input weak field.  This retains the quantitative assertion of the pinned
two-sided affine transport theorem, together with its literal zero read. -/
theorem same_fixed_affine_coordinate_returns_all_weak_jets_with_one_bound
    (r : ℕ) (center : V) (L : V ≃L[ℝ] V) (U : Set V) (hU : IsOpen U)
    (k : ℕ) :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ jets : Slots r U, OrderedWeakJets U k jets →
      ∃ out : Slots r ((fun z : V => center+L z) ⁻¹' U),
        OrderedWeakJets ((fun z : V => center+L z) ⁻¹' U) k out ∧
        ((fun z => out [] z) =ᵐ[(volume : Measure V).restrict
          ((fun z : V => center+L z) ⁻¹' U)] fun z => jets [] (center+L z)) ∧
        (∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖out (List.ofFn i)‖) ≤
          Cbound * ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖ := by
  classical
  have hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap| :=
    abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  have hMap := same_affine_coordinate_pushes_volume_by_its_original_determinant center L
  change Measure.map (fun z : V => center+L z) volume = _ at hMap
  obtain ⟨pull,hPull,_hBack,hZero,_hBackZero,_hInv,_hBackInv,hAll⟩ :=
    OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets.the_same_affine_pullback_transports_the_whole_finite_ordered_weak_jet_in_both_directions
      r center L hJac hMap U hU
  obtain ⟨C,hC,hForward,_hBackward,hBound,_hBackBound⟩ := hAll k
  let Csum : ℝ := ∑ j : Fin (k+1), ∑ _i : Fin j.val → Fin 4, C
  have hCsum : 0 ≤ Csum := Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => hC.le))
  refine ⟨Csum+1,add_pos_of_nonneg_of_pos hCsum zero_lt_one,?_⟩
  intro jets hWeak
  let out := fun word : Word =>
    ∑ a : Fin word.length → Fin 4,
      (∏ j : Fin word.length,
        (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)) •
          pull (jets (List.ofFn a))
  have hOut : OrderedWeakJets ((fun z : V => center+L z) ⁻¹' U) k out := by
    intro word i hi v hv hc hs
    exact ((hForward jets).mp
      (fun word i hi v hv => hWeak word i hi v hv.1 hv.2.1 hv.2.2))
        word i hi v ⟨hv,hc,hs⟩
  have hZero' : out [] = pull (jets []) := hZero jets
  let E : ℝ := ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖
  have hE : 0 ≤ E := Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hOne (j : Fin (k+1)) (i : Fin j.val → Fin 4) :
      ‖out (List.ofFn i)‖ ≤ C*E := by
    have hj : j.val ≤ k := Nat.le_of_lt_succ j.isLt
    have hPart : (∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖) ≤ E :=
      Finset.single_le_sum
        (f := fun j : Fin (k+1) => ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖)
        (fun j _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
        (Finset.mem_univ j)
    exact (hBound jets j.val i hj).trans (mul_le_mul_of_nonneg_left hPart hC.le)
  refine ⟨out,hOut,?_,?_⟩
  · rw [hZero']
    exact hPull (jets [])
  · calc
      (∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖out (List.ofFn i)‖) ≤
          ∑ j : Fin (k+1), ∑ _i : Fin j.val → Fin 4, C*E :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => hOne j i))
      _ = Csum*E := by simp only [Csum,Finset.sum_mul]
      _ ≤ (Csum+1)*E := mul_le_mul_of_nonneg_right (by linarith) hE

end Pro002V004.OriginalEndQuantitativeAffineWeakRead
end -- close original file-level anonymous section
end EndHigherProofUnit1
