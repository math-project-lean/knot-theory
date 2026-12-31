import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedLocalSmoothGain
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (End signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain (Words)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalASDMeasuredPRO002SignedLocalSmoothGain (same_actual_signed_periodic_coefficients_raise_their_original_local_weak_order)
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option maxHeartbeats 78000000
set_option synthInstance.maxHeartbeats 1600000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalASDMeasuredPRO002SignedAllOrderPeriodicGain (same_actual_signed_primal_and_adjoint_gain_every_finite_periodic_order)
open private BodyE BodyF BodyM BodyH BodyT FirstGraph FirstSpace firstRead firstDeriv
  wordGraph wordRead wordGraph_mem wordRead_value WordSpace emptyWord wordFrequency
  bodyFc_apply bodyLattice bodyDifferential bodyFormalAdjoint wordFirst wordFirst_read
  prependWord from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
open private periodized_primal_row local_row_ae from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame
open private periodicDifferential_value periodicDifferential_integration_by_parts from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
open private bounded_mul_on_window from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyHasItsExactClosedWeakAdjoint
open private Weak flat Supported jetSize weak_support from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointBootstrapsOnItsSameNestedCutoffs
open private CompactGain weak_eq_of_zero_eq sqrt_norm_graph sqrt_norm_periodize
  nested_primal_gain from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs
open private body_transports periodic_to_body_step haarBox boxRead toTorus coefficient multiplier
  indexWord word_of_index word_length index_of_word word_injective wordProduct word_product from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
open private restrict_original_graph from
  KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedLocalSmoothGain
set_option maxHeartbeats 146000000
set_option maxRecDepth 58000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedPhysicalRowsControlTheSupportedFirstJetsByTheirZeroOrderValues

/-- At order zero a single physical field supplies every required value.
The extension to nonempty lists is immaterial because there is no weak
derivative test with strictly smaller order. -/
private theorem forcing_at_order_zero
    {O K : Set V}
    (f : Lp C 2 (flat O))
    (hf : Supported K f) :
    ∃ rhs : Slots O, Weak O 0 rhs ∧
      (∀ w : List (Fin 4), w.length ≤ 0 → Supported K (rhs w)) ∧
      rhs [] = f ∧ jetSize 0 rhs = ‖f‖ := by
  classical
  let rhs : Slots O := fun _ => f
  have hWeak : Weak O 0 rhs := by
    intro w i hw
    exact False.elim (Nat.not_lt_zero _ hw)
  have hSupport : ∀ w : List (Fin 4), w.length ≤ 0 → Supported K (rhs w) :=
    fun _ _ => hf
  refine ⟨rhs,hWeak,hSupport,rfl,?_⟩
  have hUnique (a : Words 0) : a = emptyWord 0 := by
    rcases a with ⟨k,t⟩
    have hk : k = (⟨0,Nat.succ_pos 0⟩ : Fin (0+1)) :=
      by
        apply Fin.ext
        change k.val = 0
        omega
    subst k
    have ht : t = (fun i : Fin 0 => (Fin.elim0 i : Fin 4)) := by
      funext i
      exact Fin.elim0 i
    subst t
    rfl
  change (∑ a : Words 0, ‖rhs (List.ofFn a.2)‖) = ‖f‖
  rw [Finset.sum_eq_single (emptyWord 0)]
  · intro a _ hne
    exact False.elim (hne (hUnique a))
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Read the zero and four singleton words from the very same element.
These identities will identify the differential before applying the gain. -/
private theorem first_graph_slots
    {O : Set V}
    (periodize : Lp C 2 (flat O) →L[ℝ] BodyH)
    (u : Slots O) (x : wordGraph 1)
    (hxSlots : ∀ a : Words 1,
      (x : WordSpace 1).ofLp a = periodize (u (List.ofFn a.2))) :
    firstRead (wordFirst 0 x) = periodize (u []) ∧
      ∀ j : Fin 4, firstDeriv j (wordFirst 0 x) = periodize (u [j]) := by
  constructor
  · rw [wordFirst_read,wordRead_value]
    simpa only [emptyWord,List.ofFn_zero] using hxSlots (emptyWord 1)
  · intro j
    change (x : WordSpace 1).ofLp (prependWord 0 j (emptyWord 0)) = _
    simpa only [prependWord,emptyWord,List.ofFn_succ,List.ofFn_zero,Fin.cases_zero] using
      hxSlots (prependWord 0 j (emptyWord 0))

/-- Convert the periodic estimate back to a budget of two physical norms.
The input field is charged only through its empty word. -/
private theorem estimate_from_zero_order_data
    {O : Set V}
    (periodize : Lp C 2 (flat O) →L[ℝ] BodyH)
    (v f : Lp C 2 (flat O))
    (y : wordGraph 0) (z : wordGraph 1)
    (c scale : ℝ) (hc : 0 < c)
    (hy : ‖y‖ ≤ Real.sqrt scale * ‖f‖)
    (hv : ‖periodize v‖ = Real.sqrt scale * ‖v‖)
    (hz : ‖z‖ ≤ c * (‖y‖ + ‖periodize v‖)) :
    ‖z‖ ≤ c * Real.sqrt scale * (‖v‖ + ‖f‖) := by
  calc
    ‖z‖ ≤ c * (‖y‖ + ‖periodize v‖) := hz
    _ ≤ c * (Real.sqrt scale * ‖f‖ + Real.sqrt scale * ‖v‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hy hv.le) hc.le
    _ = c * Real.sqrt scale * (‖v‖ + ‖f‖) := by ring

/-- Pull the estimate through the bounded physical restriction. Uniqueness
of the weak rows on the open window identifies all the entries with those
of the original family, even when the support has empty interior. -/
private theorem bound_original_slots
    {O : Set V} (hO : IsOpen O) (hCO : IsCompact (closure O))
    (back : BodyH →L[ℝ] Lp C 2 (flat O))
    (u out : Slots O) (hu : Weak O 1 u) (hOut : Weak O 1 out)
    (hZero : out [] = u [])
    (z : wordGraph 1)
    (hSlots : ∀ (w : List (Fin 4)) (hw : w.length ≤ 1),
      out w = back ((z : WordSpace 1).ofLp (indexWord 1 w hw)))
    (M budget : ℝ)
    (hz : ‖z‖ ≤ M * budget) :
    ∀ w : List (Fin 4), w.length ≤ 1 →
      ‖u w‖ ≤ (1 + ‖back‖) * M * budget := by
  intro w hw
  have hSame : out w = u w :=
    weak_eq_of_zero_eq hO hCO hOut hu hZero w hw
  have hSlot :
      ‖(z : WordSpace 1).ofLp (indexWord 1 w hw)‖ ≤ ‖z‖ :=
    PiLp.norm_apply_le (p := 2) (z : WordSpace 1) _
  calc
    ‖u w‖ = ‖out w‖ := congrArg norm hSame.symm
    _ = ‖back ((z : WordSpace 1).ofLp (indexWord 1 w hw))‖ :=
      congrArg norm (hSlots w hw)
    _ ≤ ‖back‖ * ‖(z : WordSpace 1).ofLp (indexWord 1 w hw)‖ :=
      back.le_opNorm _
    _ ≤ ‖back‖ * ‖z‖ :=
      mul_le_mul_of_nonneg_left hSlot (norm_nonneg _)
    _ ≤ (1 + ‖back‖) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    _ ≤ (1 + ‖back‖) * (M * budget) :=
      mul_le_mul_of_nonneg_left hz (add_nonneg zero_le_one (norm_nonneg _))
    _ = (1 + ‖back‖) * M * budget := (mul_assoc _ _ _).symm

theorem only_the_literal_zero_order_input_and_signed_forcing_are_needed_to_bound_the_supported_first_rows :
  ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) →
    ∀ (A : Fin 4 → V → End) (B : V → End),
    let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun j => (2 * Real.pi) * (n j : ℝ)) : V)
    (∀ j, ContDiff ℝ ∞ (A j)) → (∀ j n x, A j (x + lattice n) = A j x) →
    ContDiff ℝ ∞ B → (∀ n x, B (x + lattice n) = B x) →
    (∀ j x, ‖A j x - signedPrincipal (1 : Matrix (Fin 4) (Fin 4) ℝ) ε j‖ ≤ (1/16 : ℝ)) →
    ∀ (O K : Set V), IsOpen O → IsCompact (closure O) →
    O ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    IsCompact K → K ⊆ O →
    ∃ D : ℝ, 0 < D ∧
    ∀ (u : Slots O) (f : Lp C 2 ((volume : Measure V).restrict O)),
    OrderedWeakJets O 1 u →
    (∀ᵐ x ∂(volume : Measure V).restrict O, x ∉ K → u [] x = 0) →
    (∀ᵐ x ∂(volume : Measure V).restrict O, x ∉ K → f x = 0) →
    ((fun x => (∑ j : Fin 4, A j x (u [j] x)) + B x (u [] x)) =ᵐ[(volume : Measure V).restrict O]
      fun x => f x) →
    ∀ w : List (Fin 4), w.length ≤ 1 → ‖u w‖ ≤ D * (‖u []‖ + ‖f‖) := by
  classical
  intro ε hSign A B lattice hA hAp hB hBp hSmall O K hO hCO hBox hK hKO
  let _ : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let P := bodyDifferential A (fun j => (hA j).continuous) B hB.continuous
  have hGain := same_actual_signed_primal_and_adjoint_gain_every_finite_periodic_order
    ε hSign A hA hAp B hB hBp hSmall
  have hPair := periodicDifferential_integration_by_parts A hA hAp B hB.continuous
  have hRead := FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.1
  have hReader := FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.2.2.1
  have hOB : O ⊆ haarBox := fun x hx j => Ioo_subset_Ioc_self (hBox hx j)
  have hGraph : ∀ r z, z ∈ wordGraph r ↔
      ∀ (a : Words r) (i : Fin 3 × Fin 4) (k : Fin 4 → ℤ),
        coefficient (z.ofLp a) i k =
          (∏ j : Fin a.1.val, multiplier (a.2 j) k) *
            coefficient (z.ofLp (emptyWord r)) i k := by
    intro r z
    simpa only [bodyFc_apply,wordFrequency] using wordGraph_mem r z
  obtain ⟨periodize,back,hPeriodize,hBack,hLeft,hNorm,hRight,hTransport⟩ :=
    OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph.the_same_supported_body_weak_jets_and_periodic_fourier_graph_are_exactly_equivalent
      hRead hReader wordGraph hGraph O hO hBox
  obtain ⟨_p0,R0,_hp0,hR0,_hL0,_hN0,_hRt0,_hPair0,hQ⟩ :=
    body_transports hO.measurableSet hOB hRead hReader
  have hRestrict := restrict_original_graph O hO hBox back hBack hQ
  let scale : ℝ := (((2:ℝ)*Real.pi)^4)⁻¹
  have hScale : 0 < scale :=
    inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) _)
  obtain ⟨c,hc,hG⟩ := hGain 0
  let cost := (1 + ‖back‖) * (c * Real.sqrt scale)
  have hCost : 0 < cost :=
    mul_pos (by positivity) (mul_pos hc (Real.sqrt_pos.2 hScale))
  refine ⟨cost,hCost,?_⟩
  intro u f hu huSupport hfSupport hRow
  have huWeak : Weak O 1 u := hu
  have huAll := weak_support hO hCO hK.isClosed huWeak huSupport
  obtain ⟨x,hxSlots,_⟩ := (hTransport 1 K hK hKO).1 u huWeak huAll
  obtain ⟨rhs,hWeak,hSupported,hValue,hSize⟩ :=
    forcing_at_order_zero (O := O) (K := K) f hfSupport
  obtain ⟨y,hySlots,hyNorm⟩ := (hTransport 0 K hK hKO).1 rhs hWeak hSupported

  -- Identify both sides of the signed equation on the periodic graph.
  let ux : FirstGraph := wordFirst 0 x
  obtain ⟨hxZero,hxFirst⟩ := first_graph_slots periodize u x hxSlots
  change firstRead ux = periodize (u []) at hxZero
  change ∀ j : Fin 4, firstDeriv j ux = periodize (u [j]) at hxFirst
  have hPValue : (fun z => P ux z) =ᵐ[(volume : Measure BodyT)] fun z =>
      (∑ j : Fin 4, A j (boxRead z) (periodize (u [j]) z)) +
        B (boxRead z) (periodize (u []) z) := by
    have h := periodicDifferential_value A (fun j => (hA j).continuous) B hB.continuous ux
    change (fun z => P ux z) =ᵐ[(volume : Measure BodyT)] fun z =>
      (∑ j : Fin 4, A j (boxRead z) (firstDeriv j ux z)) +
        B (boxRead z) (firstRead ux z) at h
    simpa only [hxFirst,hxZero] using h
  have hP : P ux = periodize f :=
    periodized_primal_row hO.measurableSet hOB hRead periodize hPeriodize A A B B
      (fun _ _ => ⟨fun _ => rfl,rfl⟩) (fun j => u [j]) (u []) f
      (P ux) hRow.symm hPValue
  have hyZero : wordRead 0 y = periodize f := by
    rw [wordRead_value]
    simpa only [emptyWord,List.ofFn_zero,hValue] using hySlots (emptyWord 0)

  -- Only the zero-order periodic estimate is used.
  obtain ⟨z,hz,hzNorm⟩ := (hG (periodize (u [])) y).1 (by
    intro v
    rw [←hxZero,hyZero,←hP]
    exact (hPair ux v).symm)
  have hyBound : ‖y‖ ≤ Real.sqrt scale * ‖f‖ := by
    have h : ‖y‖ ≤ Real.sqrt scale * jetSize 0 rhs :=
      sqrt_norm_graph hScale.le hyNorm
    rw [hSize] at h
    exact h
  have huBound : ‖periodize (u [])‖ = Real.sqrt scale * ‖u []‖ :=
    sqrt_norm_periodize hScale.le periodize hNorm (u [])
  have hzBound := estimate_from_zero_order_data (O := O)
    periodize (u []) f y z c scale hc hyBound huBound hzNorm

  -- Restrict every entry and use the left inverse on the empty entry.
  obtain ⟨out,hOut,hOutZero,hOutSlots⟩ := hRestrict 1 z
  have hZero : out [] = u [] := by
    rw [hOutZero,hz]
    exact DFunLike.congr_fun hLeft (u [])
  exact bound_original_slots hO hCO back u out huWeak hOut hZero z hOutSlots
    (c * Real.sqrt scale) (‖u []‖ + ‖f‖) hzBound

end KnotHolonomy.ProofExecution20261113.OriginalSignedPhysicalRowsControlTheSupportedFirstJetsByTheirZeroOrderValues
