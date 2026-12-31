import KnotHolonomy.ProofExecution20261113.OriginalSignedPhysicalRowsControlTheSupportedFirstJetsByTheirZeroOrderValues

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
open OriginalSignedPhysicalRowsControlTheSupportedFirstJetsByTheirZeroOrderValues
open private compact_plateau from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame
open private compact_cut_data from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs
set_option maxHeartbeats 158000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedRowsGiveTheInteriorFirstEstimateWithoutAnyFirstOrderInputOnTheRight

/-- A plateau leaves the original field unchanged on the smaller open
set. This assertion uses the representatives of the actual restriction
maps on both sides of the identity. -/
private theorem plateau_restricts_to_identity
    {O P : Set V} (hP : IsOpen P) (hPO : P ⊆ O)
    (β : V → ℝ) (hβP : ∀ x ∈ P, β x = 1)
    (cut : Lp C 2 (flat O) →L[ℝ] Lp C 2 (flat O))
    (hcut : ∀ t : Lp C 2 (flat O),
      (fun x => cut t x) =ᵐ[flat O] fun x => β x • t x)
    (v : Lp C 2 (flat O)) :
    physicalRestriction O P hPO (cut v) = physicalRestriction O P hPO v := by
  have hMeasure : flat P ≤ flat O := Measure.restrict_mono hPO le_rfl
  have hCutP : (fun x => cut v x) =ᵐ[flat P] fun x => β x • v x :=
    ae_mono hMeasure (hcut v)
  have hOnP : ∀ᵐ x ∂flat P, x ∈ P := ae_restrict_mem hP.measurableSet
  apply Lp.ext
  filter_upwards [hOnP,hCutP,
    same_physical_restriction_has_the_literal_read O P hPO (cut v),
    same_physical_restriction_has_the_literal_read O P hPO v] with x hx hcv hleft hright
  rw [hleft,hright,hcv,hβP x hx,one_smul]

/-- On the open plateau, uniqueness applied after restriction identifies
the full first jet. Restriction can only decrease each physical norm. -/
private theorem restricted_rows_le_cut_rows
    {O P : Set V} (hCO : IsCompact (closure O))
    (hP : IsOpen P) (hPO : P ⊆ O)
    (u y : Slots O)
    (hu : OrderedWeakJets O 1 u)
    (hy : OrderedWeakJets O 1 y)
    (hZero : physicalRestriction O P hPO (y []) = physicalRestriction O P hPO (u [])) :
    ∀ w : List (Fin 4), w.length ≤ 1 →
      ‖physicalRestriction O P hPO (u w)‖ ≤ ‖y w‖ := by
  let R := physicalRestriction O P hPO
  let uP : Slots P := fun w => R (u w)
  let yP : Slots P := fun w => R (y w)
  have hCP : IsCompact (closure P) :=
    hCO.of_isClosed_subset isClosed_closure (closure_mono hPO)
  have huP : OrderedWeakJets P 1 uP :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch O P hPO 1 u hu
  have hyP : OrderedWeakJets P 1 yP :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch O P hPO 1 y hy
  have hSame := same_original_zero_read_determines_every_available_physical_weak_word
    P hP hCP 1 uP yP huP hyP hZero.symm
  have hR : ‖R‖ ≤ 1 := same_physical_restriction_is_norm_nonincreasing O P hPO
  intro w hw
  calc
    ‖physicalRestriction O P hPO (u w)‖ = ‖R (y w)‖ := congrArg norm (hSame w hw)
    _ ≤ ‖R‖ * ‖y w‖ := R.le_opNorm _
    _ ≤ 1 * ‖y w‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
    _ = ‖y w‖ := one_mul _

/-- Support of the differential follows from support of each of its
actual input slots. No derivative of the forcing is involved. -/
private theorem signed_row_supported
    {O K : Set V} (hO : IsOpen O) (hCO : IsCompact (closure O))
    (hK : IsClosed K)
    (A : Fin 4 → V → End) (B : V → End)
    (y : Slots O) (g : Lp C 2 (flat O))
    (hy : Weak O 1 y) (hZero : Supported K (y []))
    (hRow : (fun x => g x) =ᵐ[flat O]
      fun x => (∑ j : Fin 4, A j x (y [j] x)) + B x (y [] x)) :
    Supported K g := by
  have hAll := weak_support hO hCO hK hy hZero
  have hFirst : ∀ᵐ x ∂flat O, ∀ j : Fin 4, x ∉ K → y [j] x = 0 :=
    eventually_all.2 (fun j => hAll [j] (by simp))
  filter_upwards [hRow,hZero,hFirst] with x hx hv hd hxK
  have hSum : (∑ j : Fin 4, A j x (y [j] x)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hd j hxK,map_zero]
  rw [hx,hSum,hv hxK,map_zero,add_zero]

/-- The product rule costs one copy of the commutator on the input
and one copy of the cutoff on each of the two zero-order fields. -/
private theorem cutoff_budget
    {O : Set V}
    (cut comm : Lp C 2 (flat O) →L[ℝ] Lp C 2 (flat O))
    (v f : Lp C 2 (flat O)) :
    ‖cut v‖ + ‖cut f + comm v‖ ≤
      (1 + ‖cut‖ + ‖comm‖) * (‖v‖ + ‖f‖) := by
  have hExtra : 0 ≤ ‖comm‖ * ‖f‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    ‖cut v‖ + ‖cut f + comm v‖ ≤ ‖cut v‖ + (‖cut f‖ + ‖comm v‖) :=
      add_le_add le_rfl (norm_add_le _ _)
    _ ≤ ‖cut‖ * ‖v‖ + (‖cut‖ * ‖f‖ + ‖comm‖ * ‖v‖) :=
      add_le_add (cut.le_opNorm v) (add_le_add (cut.le_opNorm f) (comm.le_opNorm v))
    _ ≤ (1 + ‖cut‖ + ‖comm‖) * (‖v‖ + ‖f‖) := by
      nlinarith [norm_nonneg v,norm_nonneg f]

theorem the_interior_first_rows_of_the_original_signed_solution_are_controlled_by_its_two_zero_order_reads :
  ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) →
    ∀ (A : Fin 4 → V → End) (B : V → End),
    let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun j => (2 * Real.pi) * (n j : ℝ)) : V)
    (∀ j, ContDiff ℝ ∞ (A j)) → (∀ j n x, A j (x + lattice n) = A j x) →
    ContDiff ℝ ∞ B → (∀ n x, B (x + lattice n) = B x) →
    (∀ j x, ‖A j x - signedPrincipal (1 : Matrix (Fin 4) (Fin 4) ℝ) ε j‖ ≤ (1/16 : ℝ)) →
    ∀ (O K L P : Set V), IsOpen O → IsCompact (closure O) →
    O ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    IsCompact K → ∀ (hKO : K ⊆ O), IsCompact L → ∀ (hLK : L ⊆ interior K),
    IsOpen P → ∀ (hPL : P ⊆ L),
    let hPO : P ⊆ O := hPL.trans (hLK.trans (interior_subset.trans hKO))
    ∃ D : ℝ, 0 < D ∧
    ∀ (u : Slots O) (f : Lp C 2 ((volume : Measure V).restrict O)),
    OrderedWeakJets O 1 u →
    ((fun x => (∑ j : Fin 4, A j x (u [j] x)) + B x (u [] x)) =ᵐ[(volume : Measure V).restrict O]
      fun x => f x) →
    ∀ w : List (Fin 4), w.length ≤ 1 →
      ‖physicalRestriction O P hPO (u w)‖ ≤ D * (‖u []‖ + ‖f‖) := by
  classical
  intro ε hSign A B lattice hA hAp hB hBp hSmall
  intro O K L P hO hCO hBox hK hKO hL hLK hP hPL hPO

  -- Fix the supported estimate before choosing the solution.
  obtain ⟨D,hD,hEstimate⟩ :=
    only_the_literal_zero_order_input_and_signed_forcing_are_needed_to_bound_the_supported_first_rows
      ε hSign A B hA hAp hB hBp hSmall O K hO hCO hBox hK hKO

  -- Realize the signed expression as an actual L² row on O.
  choose Amap hAmap using fun j : Fin 4 =>
    bounded_mul_on_window (volume : Measure BodyE) hO hCO (subset_univ (closure O))
      (hA j).continuous.continuousOn
  obtain ⟨Bmap,hBmap⟩ :=
    bounded_mul_on_window (volume : Measure BodyE) hO hCO (subset_univ (closure O))
      hB.continuous.continuousOn
  let Q : Slots O → Lp BodyF 2 (flat O) := fun u =>
    (∑ j : Fin 4, Amap j (u [j])) + Bmap (u [])
  have hQRow (u : Slots O) : (fun x => Q u x) =ᵐ[flat O]
      fun x => (∑ j : Fin 4, A j x (u [j] x)) + B x (u [] x) :=
    local_row_ae Amap Bmap A B hAmap hBmap (fun j => u [j]) (u [])

  -- Cut and commutator are chosen once for the entire family of inputs.
  obtain ⟨β,hβ,hβc,hβs,hβL⟩ := compact_plateau isOpen_interior hL hLK
  have hβK : tsupport β ⊆ K := hβs.trans interior_subset
  have hβP : ∀ x ∈ P, β x = 1 := by
    intro x hx
    have hxOne : x ∈ {z : V | β z = 1} := interior_subset (hβL (hPL hx))
    exact hxOne
  obtain ⟨cut,comm,_hSmoothC,_hSmoothD,_hC,_hComm,hcut,_hcomm,hLeib⟩ :=
    compact_cut_data hO hCO A A B hA (fun _ _ _ => rfl)
      Amap Bmap hAmap hBmap β hβ
  have hCutSupport (t : Lp C 2 (flat O)) : Supported K (cut t) := by
    filter_upwards [hcut t] with x hx hxK
    have hb : β x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hxK (hβK hs))
    rw [hx,hb,zero_smul]
  let cost := 1 + ‖cut‖ + ‖comm‖
  have hCost : 0 < cost :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)) (norm_nonneg _)
  refine ⟨D * cost,mul_pos hD hCost,?_⟩

  intro u f hu hRow
  have huQ : Q u = f := Lp.ext ((hQRow u).trans hRow)
  obtain ⟨y,hy,hyZero,hyRow⟩ := hLeib u hu
  change Q y = cut (Q u) + comm (u []) at hyRow
  rw [huQ] at hyRow
  have hySupported : Supported K (y []) := by
    rw [hyZero]
    exact hCutSupport (u [])
  have hgSupported : Supported K (Q y) :=
    signed_row_supported hO hCO hK.isClosed A B y (Q y) hy hySupported (hQRow y)
  have hSupported := hEstimate y (Q y) hy hySupported hgSupported (hQRow y).symm

  -- Equality at the empty word on P suffices for every original first row.
  have hSame : physicalRestriction O P hPO (y []) =
      physicalRestriction O P hPO (u []) := by
    rw [hyZero]
    exact plateau_restricts_to_identity hP hPO β hβP cut hcut (u [])
  have hRestricted := restricted_rows_le_cut_rows hCO hP hPO u y hu hy hSame

  -- Charge the commutator only against the undifferentiated input.
  have hBudget : ‖y []‖ + ‖Q y‖ ≤ cost * (‖u []‖ + ‖f‖) := by
    rw [hyZero,hyRow]
    exact cutoff_budget cut comm (u []) f
  intro w hw
  calc
    ‖physicalRestriction O P hPO (u w)‖ ≤ ‖y w‖ := hRestricted w hw
    _ ≤ D * (‖y []‖ + ‖Q y‖) := hSupported w hw
    _ ≤ D * (cost * (‖u []‖ + ‖f‖)) :=
      mul_le_mul_of_nonneg_left hBudget hD.le
    _ = D * cost * (‖u []‖ + ‖f‖) := (mul_assoc _ _ _).symm

end KnotHolonomy.ProofExecution20261113.OriginalSignedRowsGiveTheInteriorFirstEstimateWithoutAnyFirstOrderInputOnTheRight
