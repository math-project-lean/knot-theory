import KnotHolonomy.ProofExecution20261113.OriginalEachSupportedAdjointPairGainsOneOrderInThatSamePeriodicGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedLocalSmoothGain

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (V C End signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open scoped Topology ContDiff InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open OriginalEachSupportedAdjointPairGainsOneOrderInThatSamePeriodicGraph
open private bodyLattice wordGraph wordRead wordGraph_mem wordRead_value
  WordSpace Words emptyWord wordFrequency bodyFc_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
open private jetSize from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointBootstrapsOnItsSameNestedCutoffs
open private sqrt_norm_graph sqrt_norm_periodize from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs
open private body_transports haarBox coefficient multiplier indexWord from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
open private restrict_original_graph from
  KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedLocalSmoothGain

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSupportedPhysicalAdjointGainsAllTheActualOrderedWeakJets

/-- From a supported L² adjoint solution and the supported weak jets of
its right hand side, recover all slots of the next physical order. -/
theorem supported_adjoint_gains_all_ordered_weak_jets :
    ∀ (O K : Set V), IsOpen O → IsCompact (closure O) → IsCompact K → K ⊆ O →
      O ⊆ {x : V | ∀ j : Fin 4, x.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
    ∀ χ : V → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      K ⊆ interior {x | χ x = 1} →
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    ∀ (A : Fin 4 → V → End) (B : V → End) (_hA : ∀ j, ContDiff ℝ ∞ (A j)),
      (∀ j n x, A j (x + bodyLattice n) = A j x) →
    ∀ (_hB : ContDiff ℝ ∞ B),
      (∀ n x, B (x + bodyLattice n) = B x) →
      (∀ j x, ‖A j x - signedPrincipal 1 ε j‖ ≤ 1 / 16) →
    let μ := (volume : Measure V).restrict O
    let H := Lp C 2 μ
    let Adj := fun u g : H =>
      ∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
        (∫ z, ⟪(∑ j, A j z (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
          B z (v z), u z⟫_ℝ ∂μ) = ∫ z, ⟪v z, g z⟫_ℝ ∂μ
    ∀ r : ℕ, ∃ D > (0 : ℝ), ∀ (y : H) (rhs : List (Fin 4) → H),
      (∀ᵐ x ∂μ, x ∉ K → y x = 0) → OrderedWeakJets O r rhs →
      (∀ w : List (Fin 4), w.length ≤ r → ∀ᵐ x ∂μ, x ∉ K → rhs w x = 0) →
      Adj y (rhs []) →
      ∃ jets : List (Fin 4) → H, OrderedWeakJets O (r+1) jets ∧ jets [] = y ∧
        ∀ word : List (Fin 4), word.length ≤ r+1 →
          ‖jets word‖ ≤ D * (‖y‖ +
            ∑ a : (Σ k : Fin (r+1), Fin k.val → Fin 4), ‖rhs (List.ofFn a.2)‖) := by
  classical
  intro O K hO _hOc hK hKO hBox χ hχ hc hs hone ε hSign A B hA hAp hB hBp hSmall μ H Adj n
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
  obtain ⟨periodize,back,hPeriodize,hBack,hLeft,hNorm,_hRight,hTransport⟩ :=
    OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph.the_same_supported_body_weak_jets_and_periodic_fourier_graph_are_exactly_equivalent
      hRead hReader wordGraph hGraph O hO hBox
  obtain ⟨_p0,_R0,_hp0,_hR0,_hL0,_hN0,_hRt0,_hPair0,hQ⟩ :=
    body_transports hO.measurableSet hOB hRead hReader
  have hRestrict := restrict_original_graph O hO hBox back hBack hQ
  let scale : ℝ := (((2:ℝ)*Real.pi)^4)⁻¹
  have hScale : 0 < scale := inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) _)
  obtain ⟨c, hc', hGain⟩ := supported_adjoint_pair_gains_one_periodic_order
    O K hO hKO hBox χ hχ hc hs hone ε hSign A B hA hAp hB hBp hSmall
    periodize hPeriodize hNorm n
  let cost := (1 + ‖back‖) * (c * Real.sqrt scale)
  have hCost : 0 < cost := mul_pos (by positivity)
    (mul_pos hc' (Real.sqrt_pos.2 hScale))
  refine ⟨cost, hCost, ?_⟩
  intro y rhs hy hrhs hsupp hadj
  obtain ⟨f, hfSlots, hfNorm⟩ := (hTransport n K hK hKO).1 rhs hrhs hsupp
  have hfZero : wordRead n f = periodize (rhs []) := by
    rw [wordRead_value]
    simpa only [emptyWord, List.ofFn_zero] using hfSlots (emptyWord n)
  have hzSupport : ∀ᵐ x ∂μ, x ∉ K → rhs [] x = 0 := hsupp [] (Nat.zero_le n)
  obtain ⟨z, hz, hzNorm⟩ := hGain y (rhs []) f hy hzSupport hadj hfZero
  obtain ⟨out, hOut, hOutZero, hOutSlots⟩ := hRestrict (n+1) z
  have hZero : out [] = y := by
    change wordRead (n+1) z = periodize y at hz
    rw [hOutZero, hz]
    exact DFunLike.congr_fun hLeft y
  refine ⟨out, hOut, hZero, ?_⟩
  have hfBound : ‖f‖ ≤ Real.sqrt scale * jetSize n rhs :=
    sqrt_norm_graph hScale.le hfNorm
  have huBound : ‖periodize y‖ = Real.sqrt scale * ‖y‖ :=
    sqrt_norm_periodize hScale.le periodize hNorm y
  have hBudget : 0 ≤ ‖y‖ + jetSize n rhs := by
    apply add_nonneg (norm_nonneg _)
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hzBound : ‖z‖ ≤ c * Real.sqrt scale * (‖y‖+jetSize n rhs) := by
    calc
      _ ≤ c * (‖f‖+‖periodize y‖) := hzNorm
      _ ≤ c * (Real.sqrt scale * jetSize n rhs + Real.sqrt scale * ‖y‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hfBound huBound.le) hc'.le
      _ = _ := by ring
  intro word hw
  calc
    ‖out word‖ = ‖back ((z : WordSpace (n+1)).ofLp (indexWord (n+1) word hw))‖ :=
      congrArg norm (hOutSlots word hw)
    _ ≤ ‖back‖ * ‖(z : WordSpace (n+1)).ofLp (indexWord (n+1) word hw)‖ := back.le_opNorm _
    _ ≤ ‖back‖ * ‖z‖ := mul_le_mul_of_nonneg_left
      (PiLp.norm_apply_le (p := 2) (z : WordSpace (n+1)) _) (norm_nonneg _)
    _ ≤ ‖back‖ * (c * Real.sqrt scale * (‖y‖+jetSize n rhs)) :=
      mul_le_mul_of_nonneg_left hzBound (norm_nonneg _)
    _ ≤ cost * (‖y‖+jetSize n rhs) := by
      dsimp only [cost]
      nlinarith [mul_nonneg (mul_nonneg hc'.le (Real.sqrt_nonneg scale)) hBudget]

private theorem checkedExpected :
  ∀ (O K : Set V), IsOpen O → IsCompact (closure O) → IsCompact K → K ⊆ O →
      O ⊆ {x : V | ∀ j : Fin 4, x.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
    ∀ χ : V → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      K ⊆ interior {x | χ x = 1} →
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    ∀ (A : Fin 4 → V → End) (B : V → End) (_hA : ∀ j, ContDiff ℝ ∞ (A j)),
      (∀ j n x, A j (x + bodyLattice n) = A j x) →
    ∀ (_hB : ContDiff ℝ ∞ B),
      (∀ n x, B (x + bodyLattice n) = B x) →
      (∀ j x, ‖A j x - signedPrincipal 1 ε j‖ ≤ 1 / 16) →
    let μ := (volume : Measure V).restrict O
    let H := Lp C 2 μ
    let Adj := fun u g : H =>
      ∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
        (∫ z, ⟪(∑ j, A j z (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
          B z (v z), u z⟫_ℝ ∂μ) = ∫ z, ⟪v z, g z⟫_ℝ ∂μ
    ∀ r : ℕ, ∃ D > (0 : ℝ), ∀ (y : H) (rhs : List (Fin 4) → H),
      (∀ᵐ x ∂μ, x ∉ K → y x = 0) → OrderedWeakJets O r rhs →
      (∀ w : List (Fin 4), w.length ≤ r → ∀ᵐ x ∂μ, x ∉ K → rhs w x = 0) →
      Adj y (rhs []) →
      ∃ jets : List (Fin 4) → H, OrderedWeakJets O (r+1) jets ∧ jets [] = y ∧
        ∀ word : List (Fin 4), word.length ≤ r+1 →
          ‖jets word‖ ≤ D * (‖y‖ +
            ∑ a : (Σ k : Fin (r+1), Fin k.val → Fin 4), ‖rhs (List.ofFn a.2)‖) := supported_adjoint_gains_all_ordered_weak_jets

end KnotHolonomy.ProofExecution20261113.OriginalOneSupportedPhysicalAdjointGainsAllTheActualOrderedWeakJets
