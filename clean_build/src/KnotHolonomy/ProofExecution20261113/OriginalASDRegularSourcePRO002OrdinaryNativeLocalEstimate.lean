import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicBodyEstimate
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryPeriodicRowIdentification

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicBodyEstimate
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryPeriodicRowIdentification
open scoped Topology ContDiff BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeLocalEstimate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local notation "End12" => BodyValue →L[ℝ] BodyValue

/-- The original zero-plus-four-slot graph controls exactly the same five
restricted physical reads. The restriction is the given left inverse of the
given periodization; no new graph or native return map is selected. -/
theorem same_actual_first_graph_controls_its_restricted_five_reads
    {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (periodize : W →L[ℝ] PeriodicBodyL2)
    (restrictBody : PeriodicBodyL2 →L[ℝ] W)
    (hInverse : restrictBody.comp periodize = ContinuousLinearMap.id ℝ W)
    (read : X →L[ℝ] actualRieszFirstBodyGraph)
    (J : X →L[ℝ] W) (D : Fin 4 → X →L[ℝ] W)
    (hZero : ∀ x, actualRieszFirstBodyValue (read x) = periodize (J x))
    (hSlots : ∀ x i,
      (read x : ActualFirstBodySpace).ofLp (some i) = periodize (D i x)) :
    ∀ x, ‖J x‖ + ∑ i : Fin 4, ‖D i x‖ ≤ (5 * ‖restrictBody‖) * ‖read x‖ := by
  intro x
  have hInverseApply (f : W) : restrictBody (periodize f) = f :=
    DFunLike.congr_fun hInverse f
  have hSlotNorm (i : Option (Fin 4)) :
      ‖(read x : ActualFirstBodySpace).ofLp i‖ ≤ ‖read x‖ :=
    PiLp.norm_apply_le (read x).val i
  have hZeroReturn : restrictBody (actualRieszFirstBodyValue (read x)) = J x := by
    rw [hZero]
    exact hInverseApply (J x)
  have hZeroNorm : ‖J x‖ ≤ ‖restrictBody‖ * ‖read x‖ := by
    calc
      ‖J x‖ = ‖restrictBody (actualRieszFirstBodyValue (read x))‖ :=
        congrArg norm hZeroReturn.symm
      _ ≤ ‖restrictBody‖ * ‖actualRieszFirstBodyValue (read x)‖ :=
        restrictBody.le_opNorm _
      _ ≤ ‖restrictBody‖ * ‖read x‖ :=
        mul_le_mul_of_nonneg_left (hSlotNorm none) (norm_nonneg restrictBody)
  have hDerivativeNorm (i : Fin 4) : ‖D i x‖ ≤ ‖restrictBody‖ * ‖read x‖ := by
    have hReturn : restrictBody ((read x : ActualFirstBodySpace).ofLp (some i)) = D i x := by
      rw [hSlots]
      exact hInverseApply (D i x)
    calc
      ‖D i x‖ = ‖restrictBody ((read x : ActualFirstBodySpace).ofLp (some i))‖ :=
        congrArg norm hReturn.symm
      _ ≤ ‖restrictBody‖ * ‖(read x : ActualFirstBodySpace).ofLp (some i)‖ :=
        restrictBody.le_opNorm _
      _ ≤ ‖restrictBody‖ * ‖read x‖ :=
        mul_le_mul_of_nonneg_left (hSlotNorm (some i)) (norm_nonneg restrictBody)
  have hSum := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin 4) _ => hDerivativeNorm i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  have hSum4 : (∑ i : Fin 4, ‖D i x‖) ≤ (4 : ℝ) * (‖restrictBody‖ * ‖read x‖) := by
    simpa using hSum
  calc
    _ ≤ ‖restrictBody‖ * ‖read x‖ + 4 * (‖restrictBody‖ * ‖read x‖) :=
      add_le_add hZeroNorm hSum4
    _ = _ := by ring

/-- The same completed native read inherits the original periodic primal
estimate and the original compact zeroth-read remainder. This is a left
estimate for the supplied native cutoff M; fresh inverse-output admission is
a separate obligation. -/
theorem same_periodic_native_read_has_its_native_compact_remainder_estimate
    {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (O : Set (Model 4))
    (M : X →L[ℝ] Z)
    (J : X →L[ℝ] OrdinaryWindowL2 O)
    (D : Fin 4 → X →L[ℝ] OrdinaryWindowL2 O)
    (Cnative : ℝ) (hCnative : 0 < Cnative)
    (hNative : ∀ x, ‖M x‖ ≤ Cnative * (‖J x‖ + ∑ i : Fin 4, ‖D i x‖))
    (periodize : OrdinaryWindowL2 O →L[ℝ] PeriodicBodyL2)
    (restrictBody : PeriodicBodyL2 →L[ℝ] OrdinaryWindowL2 O)
    (hInverse : restrictBody.comp periodize = ContinuousLinearMap.id ℝ _)
    (read : X →L[ℝ] actualRieszFirstBodyGraph)
    (hZero : ∀ x, actualRieszFirstBodyValue (read x) = periodize (J x))
    (hSlots : ∀ x i,
      (read x : ActualFirstBodySpace).ofLp (some i) = periodize (D i x))
    (A : Fin 4 → Model 4 → End12) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (B : Model 4 → End12) (hB : Continuous B)
    (hSmall : ∀ i z, ‖A i z - actualBodyPrincipalCoefficient 1 i‖ ≤ (1 / 16 : ℝ))
    (R : X →L[ℝ] OrdinaryWindowL2 O)
    (hRow : (actualPeriodicFirstBodyOperator A (fun i => (hA i).continuous) B hB).comp read =
      periodize.comp R) :
    IsCompactOperator (actualRieszFirstBodyValue.comp read) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x,
      ‖M x‖ ≤ C * (‖R x‖ + ‖actualRieszFirstBodyValue (read x)‖) := by
  have hReads := same_actual_first_graph_controls_its_restricted_five_reads
    periodize restrictBody hInverse read J D hZero hSlots
  obtain ⟨hCompact, c, hc, hPrimal⟩ :=
    same_actual_periodic_primal_has_its_original_compact_remainder_estimate A hA B hB hSmall
  let c₀ : ℝ := Cnative * (5 * (‖restrictBody‖ + 1))
  have hc₀ : 0 < c₀ := mul_pos hCnative (by positivity)
  have hNativeGraph (x : X) : ‖M x‖ ≤ c₀ * ‖read x‖ := by
    have hCoefficient : Cnative * (5 * ‖restrictBody‖) ≤ c₀ := by
      dsimp only [c₀]
      apply mul_le_mul_of_nonneg_left _ hCnative.le
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 5)
      exact le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)
    calc
      ‖M x‖ ≤ Cnative * (‖J x‖ + ∑ i : Fin 4, ‖D i x‖) := hNative x
      _ ≤ Cnative * ((5 * ‖restrictBody‖) * ‖read x‖) :=
        mul_le_mul_of_nonneg_left (hReads x) hCnative.le
      _ = (Cnative * (5 * ‖restrictBody‖)) * ‖read x‖ := by ring
      _ ≤ c₀ * ‖read x‖ :=
        mul_le_mul_of_nonneg_right hCoefficient (norm_nonneg (read x))
  let C : ℝ := c₀ * c * (‖periodize‖ + 1)
  refine ⟨hCompact.comp_clm read, C, mul_pos (mul_pos hc₀ hc) (by positivity), ?_⟩
  intro x
  have hRowApply : actualPeriodicFirstBodyOperator A (fun i => (hA i).continuous) B hB
      (read x) = periodize (R x) := DFunLike.congr_fun hRow x
  have hp := hPrimal (read x)
  rw [hRowApply] at hp
  have hPeriodizeNorm : ‖periodize (R x)‖ ≤ ‖periodize‖ * ‖R x‖ :=
    periodize.le_opNorm (R x)
  have hInner : ‖periodize (R x)‖ + ‖actualRieszFirstBodyValue (read x)‖ ≤
      (‖periodize‖ + 1) * (‖R x‖ + ‖actualRieszFirstBodyValue (read x)‖) := by
    calc
      _ ≤ ‖periodize‖ * ‖R x‖ + ‖actualRieszFirstBodyValue (read x)‖ :=
        add_le_add hPeriodizeNorm (le_rfl :
          ‖actualRieszFirstBodyValue (read x)‖ ≤ ‖actualRieszFirstBodyValue (read x)‖)
      _ ≤ _ := by
        have hLeft : ‖periodize‖ * ‖R x‖ ≤ (‖periodize‖ + 1) * ‖R x‖ :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) (norm_nonneg (R x))
        have hRight : ‖actualRieszFirstBodyValue (read x)‖ ≤
            (‖periodize‖ + 1) * ‖actualRieszFirstBodyValue (read x)‖ := by
          have hOne : (1 : ℝ) ≤ ‖periodize‖ + 1 :=
            le_add_of_nonneg_left (norm_nonneg periodize)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne
            (norm_nonneg (actualRieszFirstBodyValue (read x)))
        exact (add_le_add hLeft hRight).trans_eq (mul_add _ _ _).symm
  calc
    ‖M x‖ ≤ c₀ * ‖read x‖ := hNativeGraph x
    _ ≤ c₀ * (c * (‖periodize (R x)‖ + ‖actualRieszFirstBodyValue (read x)‖)) :=
      mul_le_mul_of_nonneg_left hp hc₀.le
    _ ≤ c₀ * (c * ((‖periodize‖ + 1) *
        (‖R x‖ + ‖actualRieszFirstBodyValue (read x)‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInner hc.le) hc₀.le
    _ = C * (‖R x‖ + ‖actualRieszFirstBodyValue (read x)‖) := by
      dsimp only [C]
      ring

/-- The actual supported ordinary weak rows supply the graph, the exact
periodic operator identity, and the native compact-remainder estimate in one
construction. Its hypotheses retain the actual native first-norm estimate
and literal physical coefficients; geometric normalization is not assumed
to follow merely from this functional-analytic bridge. -/
theorem same_supported_ordinary_row_supplies_its_native_local_compact_estimate
    {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (O K : Set (Model 4)) (hO : IsOpen O) (hOBox : O ⊆ physicalOpenBox)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (M : X →L[ℝ] Z)
    (J : X →L[ℝ] OrdinaryWindowL2 O)
    (D : Fin 4 → X →L[ℝ] OrdinaryWindowL2 O)
    (R : X →L[ℝ] OrdinaryWindowL2 O)
    (hw : ∀ x, ActualOrdinaryWindowWeak O (J x) (fun i => D i x))
    (hs : ∀ x, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
      z ∉ K → J x z = 0 ∧ ∀ i, D i x z = 0)
    (Cnative : ℝ) (hCnative : 0 < Cnative)
    (hNative : ∀ x, ‖M x‖ ≤ Cnative * (‖J x‖ + ∑ i : Fin 4, ‖D i x‖))
    (Aphys Aper : Fin 4 → Model 4 → End12)
    (Bphys Bper : Model 4 → End12)
    (hAper : ∀ i, ContDiff ℝ ∞ (Aper i)) (hBper : Continuous Bper)
    (hA : ∀ z ∈ K, ∀ i, Aper i z = Aphys i z)
    (hB : ∀ z ∈ K, Bper z = Bphys z)
    (hSmall : ∀ i z, ‖Aper i z - actualBodyPrincipalCoefficient 1 i‖ ≤ (1 / 16 : ℝ))
    (hRow : ∀ x, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
      R x z = (∑ i : Fin 4, Aphys i z (D i x z)) + Bphys z (J x z)) :
    ∃ (periodize : OrdinaryWindowL2 O →L[ℝ] PeriodicBodyL2)
      (restrictBody : PeriodicBodyL2 →L[ℝ] OrdinaryWindowL2 O)
      (read : X →L[ℝ] actualRieszFirstBodyGraph),
      (∀ f, (fun z => periodize f z) =ᵐ[volume]
        fun z => O.indicator (fun q => f q) (physicalBoxRead z)) ∧
      (∀ u, (fun q => restrictBody u q) =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun q => u (physicalToTorus q)) ∧
      restrictBody.comp periodize = ContinuousLinearMap.id ℝ _ ∧
      (∀ x, actualRieszFirstBodyValue (read x) = periodize (J x)) ∧
      (∀ x i, (read x : ActualFirstBodySpace).ofLp (some i) = periodize (D i x)) ∧
      (actualPeriodicFirstBodyOperator Aper (fun i => (hAper i).continuous) Bper hBper).comp read =
        periodize.comp R ∧
      IsCompactOperator J ∧
      IsCompactOperator (actualRieszFirstBodyValue.comp read) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x,
        ‖M x‖ ≤ C * (‖R x‖ + ‖actualRieszFirstBodyValue (read x)‖) := by
  obtain ⟨periodize, restrictBody, read, hPeriodize, hRestrict, hInverse,
      hZero, hSlots, hReturn, _⟩ :=
    same_restricted_ordinary_read_enters_the_original_riesz_first_graph
      O K hO hOBox hK hKO J D hw hs
  have hSame := same_completed_physical_row_intertwines_the_original_periodic_operator
    O K hO.measurableSet periodize hPeriodize Aphys Aper Bphys Bper
    (fun i => (hAper i).continuous) hBper hA hB read J D R hZero hSlots hs hRow
  obtain ⟨hCompact, C, hC, hBound⟩ :=
    same_periodic_native_read_has_its_native_compact_remainder_estimate
      O M J D Cnative hCnative hNative periodize restrictBody hInverse read hZero hSlots
      Aper hAper Bper hBper hSmall R hSame
  have hJ : J = restrictBody.comp (actualRieszFirstBodyValue.comp read) := by
    ext x : 1
    exact (hReturn x).symm
  have hJCompact : IsCompactOperator J := by
    rw [hJ]
    exact hCompact.clm_comp restrictBody
  exact ⟨periodize, restrictBody, read, hPeriodize, hRestrict, hInverse, hZero,
    hSlots, hSame, hJCompact, hCompact, C, hC, hBound⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeLocalEstimate
