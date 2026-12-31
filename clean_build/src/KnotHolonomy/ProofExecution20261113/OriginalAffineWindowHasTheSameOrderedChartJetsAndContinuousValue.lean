import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
import KnotHolonomy.ProofExecution20261113.OriginalActualCompactNativeChartJetsHaveTheirContinuousValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (E4 Flat OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots (affineTensorSlotRead)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open OriginalActualCompactNativeChartJetsHaveTheirContinuousValue
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 30000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineWindowHasTheSameOrderedChartJetsAndContinuousValue

/-- Both measures give the same pairing with a test supported in the smaller set.
Only the small measure is used when replacing the representative of the row. -/
private theorem pairing_on_the_smaller_set
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U W : Set E4} (hWU : W ⊆ U)
    (u : Lp F 2 (Flat U)) (w : Lp F 2 (Flat W))
    (hRead : (fun x => w x) =ᵐ[Flat W] fun x => u x)
    (v : E4 → F) (hs : tsupport v ⊆ W) :
    (∫ x, inner ℝ (w x) (v x) ∂(Flat W)) =
      ∫ x, inner ℝ (u x) (v x) ∂(Flat U) := by
  have hFull (S : Set E4) (hS : W ⊆ S) :
      (∫ x in S, inner ℝ (u x) (v x)) =
        ∫ x, inner ℝ (u x) (v x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hOutside : x ∉ tsupport v := by
      intro h
      exact hx (hS (hs h))
    have hz : v x = 0 :=
      image_eq_zero_of_notMem_tsupport hOutside
    rw [hz, inner_zero_right]
  calc
    _ = ∫ x in W, inner ℝ (u x) (v x) := by
      apply integral_congr_ae
      filter_upwards [hRead] with x hx
      rw [hx]
    _ = ∫ x, inner ℝ (u x) (v x) :=
      hFull W (Subset.refl W)
    _ = ∫ x in U, inner ℝ (u x) (v x) :=
      (hFull U hWU).symm

/-- Restriction keeps the representative of every word, including words
outside the range of the differential identities. -/
private theorem restrict_all_ordered_rows
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U W : Set E4} (hWU : W ⊆ U) (k : ℕ)
    (u : List (Fin 4) → Lp F 2 (Flat U))
    (hu : OrderedWeakJets U k u) :
    ∃ J : List (Fin 4) → Lp F 2 (Flat W),
      OrderedWeakJets W k J ∧
      ∀ word, (fun x => J word x) =ᵐ[Flat W] fun x => u word x := by
  have hMeasure : Flat W ≤ Flat U :=
    Measure.restrict_mono hWU le_rfl
  have hMem (word : List (Fin 4)) :
      MemLp (fun x => u word x) 2 (Flat W) :=
    (Lp.memLp (u word)).mono_measure hMeasure
  let J (word : List (Fin 4)) : Lp F 2 (Flat W) :=
    (hMem word).toLp (fun x => u word x)
  have hJ (word : List (Fin 4)) :
      (fun x => J word x) =ᵐ[Flat W] fun x => u word x :=
    (hMem word).coeFn_toLp
  refine ⟨J, ?_, hJ⟩
  intro word i hi v hv hc hs
  let e : E4 := EuclideanSpace.single i (1 : ℝ)
  let dv : E4 → F := fun x => fderiv ℝ v x e
  -- The support condition must be checked for the right pairing as well.
  -- No regularity of the boundary of W is used.
  have hdv : tsupport dv ⊆ W := by
    have hd : tsupport (fun x => fderiv ℝ v x e) ⊆ tsupport v :=
      tsupport_fderiv_apply_subset ℝ e
    exact hd.trans hs
  have hLeft :
      (∫ x, inner ℝ (J (i :: word) x) (v x) ∂(Flat W)) =
        ∫ x, inner ℝ (u (i :: word) x) (v x) ∂(Flat U) :=
    pairing_on_the_smaller_set hWU
      (u (i :: word)) (J (i :: word)) (hJ (i :: word)) v hs
  have hRight :
      (∫ x, inner ℝ (J word x) (dv x) ∂(Flat W)) =
        ∫ x, inner ℝ (u word x) (dv x) ∂(Flat U) :=
    pairing_on_the_smaller_set hWU
      (u word) (J word) (hJ word) dv hdv
  calc
    _ = ∫ x, inner ℝ (u (i :: word) x) (v x) ∂(Flat U) :=
      hLeft
    _ = -(∫ x, inner ℝ (u word x) (dv x) ∂(Flat U)) :=
      hu word i hi v hv hc (hs.trans hWU)
    _ = -(∫ x, inner ℝ (J word x) (dv x) ∂(Flat W)) :=
      congrArg Neg.neg hRight.symm

/-- First transport the rows on the entire inverse image. The coefficient
product acts on derivative indices and the slot map acts on the values. -/
private theorem affine_rows_on_the_inverse_image
    (p k : ℕ) (center : E4) (L : E4 ≃L[ℝ] E4)
    (O : Set E4) (hO : IsOpen O)
    (jets : List (Fin 4) → Lp (FullRead p) 2 (Flat O))
    (hj : OrderedWeakJets O k jets) :
    let θ := fun z : E4 => center + L z
    let U := θ ⁻¹' O
    let T := affineTensorSlotRead p L.toContinuousLinearMap
    ∃ u : List (Fin 4) → Lp (FullRead p) 2 (Flat U),
      OrderedWeakJets U k u ∧
      ((fun z => u [] z) =ᵐ[Flat U] fun z => T (jets [] (θ z))) := by
  classical
  intro θ U T
  obtain ⟨pull, hPull, hOrders⟩ :=
    same_actual_affine_normalization_reads_all_ordered_tensor_jets
      p center L O hO
  -- The pullback of the empty row is taken before applying the tensor map.
  -- For positive order each summand uses a word of the very same length.
  let slots := T.compLpL 2 (Flat U)
  let u (word : List (Fin 4)) : Lp (FullRead p) 2 (Flat U) :=
    slots
      (∑ a : Fin word.length → Fin 4,
        (∏ j : Fin word.length,
          (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)) •
          pull (jets (List.ofFn a)))
  have hRows :
      OrderedWeakJets U k u ∧ u [] = slots (pull (jets [])) :=
    hOrders k jets hj
  refine ⟨u, hRows.1, ?_⟩
  have hSlot :
      (fun z => slots (pull (jets [])) z) =ᵐ[Flat U]
        fun z => T (pull (jets []) z) :=
    T.coeFn_compLpL (pull (jets []))
  have hBase :
      (fun z => pull (jets []) z) =ᵐ[Flat U]
        fun z => jets [] (θ z) :=
    hPull (jets [])
  have hMapped :
      (fun z => T (pull (jets []) z)) =ᵐ[Flat U]
        fun z => T (jets [] (θ z)) := by
    filter_upwards [hBase] with z hz
    exact congrArg (fun a => T a) hz
  have hZero :
      (fun z => u [] z) =ᵐ[Flat U]
        fun z => slots (pull (jets [])) z := by
    exact Eventually.of_forall fun z => congrArg (fun a : Lp (FullRead p) 2 (Flat U) => a z) hRows.2
  exact hZero.trans (hSlot.trans hMapped)

/-- Apply the order-three estimate to exactly the same family. In particular
the finite sum in the estimate uses the original norms on the half ball. -/
private theorem continuous_row_on_an_inner_compact_set
    (p k : ℕ) (hk : 3 ≤ k)
    (Q : Set E4) (hQ : IsCompact Q)
    (hQW : Q ⊆ Metric.ball (0 : E4) (1/2))
    (J : List (Fin 4) →
      Lp (FullRead p) 2 (Flat (Metric.ball (0 : E4) (1/2))))
    (hJ : OrderedWeakJets (Metric.ball (0 : E4) (1/2)) k J) :
    ∃ f : E4 → FullRead p, Continuous f ∧
      (f =ᵐ[Flat Q] fun z => J [] z) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C := by
  have hThree :
      OrderedWeakJets (Metric.ball (0 : E4) (1/2)) 3 J := by
    intro word i hi
    have hLen : word.length < k :=
      lt_of_lt_of_le hi hk
    exact hJ word i hLen
  have hr : (0 : ℝ) < 1/2 := by norm_num
  have hBall :
      Metric.closedBall (0 : E4) (1/2) ⊆ Metric.ball (0 : E4) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨D, hD, hEstimate⟩ :=
    the_actual_ordered_h3_chart_rows_have_their_same_continuous_zero_value
      (FullRead p) 0 (1/2) Q hr hBall hQ hQW
  obtain ⟨f, hf, hValue, hBound, _⟩ :=
    hEstimate J hThree
  let cost : ℝ :=
    ∑ j : Fin 4, ∑ a : Fin j.val → Fin 4, ‖J (List.ofFn a)‖
  have hCost : 0 ≤ cost := by
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro a _
    exact norm_nonneg _
  have hUniform (z : E4) : ‖f z‖ ≤ D * cost := by
    calc
      ‖f z‖ ≤ D *
          ∑ j : Fin 4, ∑ a : Fin j.val → Fin 4, ‖J (List.ofFn a)‖ :=
        hBound z
      _ = D * cost := rfl
  have hNonnegative : 0 ≤ D * cost :=
    mul_nonneg hD.le hCost
  exact ⟨f, hf, hValue, D * cost, hNonnegative, hUniform⟩

/-- Use the same pointwise read on both windows. The outer read is retained
for further weak identities and the inner read uses the continuous function. -/
private theorem two_window_reads
    (p k : ℕ) (hk : 3 ≤ k)
    (U : Set E4) (hWU : Metric.ball (0 : E4) (1/2) ⊆ U)
    (u : List (Fin 4) → Lp (FullRead p) 2 (Flat U))
    (hu : OrderedWeakJets U k u)
    (g : E4 → FullRead p)
    (hg : (fun z => u [] z) =ᵐ[Flat U] g) :
    let W := Metric.ball (0 : E4) (1/2)
    let Q := Metric.closedBall (0 : E4) (1/4)
    ∃ J : List (Fin 4) → Lp (FullRead p) 2 (Flat W),
      OrderedWeakJets W k J ∧
      ((fun z => J [] z) =ᵐ[Flat W] g) ∧
      ∃ f : E4 → FullRead p, Continuous f ∧
        (f =ᵐ[Flat Q] g) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C := by
  intro W Q
  obtain ⟨J, hJ, hRead⟩ :=
    restrict_all_ordered_rows hWU k u hu
  have hMeasure : Flat W ≤ Flat U :=
    Measure.restrict_mono hWU le_rfl
  have hOuterFilter : ae (Flat W) ≤ ae (Flat U) :=
    ae_mono hMeasure
  have hOnW : (fun z => u [] z) =ᵐ[Flat W] g :=
    hg.filter_mono hOuterFilter
  have hOuter : (fun z => J [] z) =ᵐ[Flat W] g :=
    (hRead []).trans hOnW
  have hQ : IsCompact Q :=
    isCompact_closedBall (0 : E4) (1/4)
  have hQW : Q ⊆ W :=
    Metric.closedBall_subset_ball (by norm_num)
  have hInnerMeasure : Flat Q ≤ Flat W :=
    Measure.restrict_mono hQW le_rfl
  have hInner : (fun z => J [] z) =ᵐ[Flat Q] g :=
    hOuter.filter_mono (ae_mono hInnerMeasure)
  obtain ⟨f, hf, hValue, hBound⟩ :=
    continuous_row_on_an_inner_compact_set p k hk Q hQ hQW J hJ
  have hActual : f =ᵐ[Flat Q] g :=
    hValue.trans hInner
  exact ⟨J, hJ, hOuter, f, hf, hActual, hBound⟩

theorem the_affine_normalization_preserves_every_ordered_row_and_gives_the_literal_continuous_tensor_on_the_inner_window :
  ∀ (p k : ℕ) (center : E4) (L : E4 ≃L[ℝ] E4) (O : Set E4),
    let θ := fun z : E4 => center + L z
    let W := Metric.ball (0 : E4) (1/2)
    let Q := Metric.closedBall (0 : E4) (1/4)
    let T := affineTensorSlotRead p L.toContinuousLinearMap
    3 ≤ k → IsOpen O → MapsTo θ W O →
    ∀ jets : List (Fin 4) → Lp (FullRead p) 2 (Flat O),
      OrderedWeakJets O k jets →
      ∃ J : List (Fin 4) → Lp (FullRead p) 2 (Flat W),
        OrderedWeakJets W k J ∧
        ((fun z => J [] z) =ᵐ[Flat W] fun z => T (jets [] (θ z))) ∧
        ∃ f : E4 → FullRead p, Continuous f ∧
          (f =ᵐ[Flat Q] fun z => T (jets [] (θ z))) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C := by
  intro p k center L O θ W Q T hk hO hMap jets hj
  let U := θ ⁻¹' O
  have hWU : W ⊆ U := by
    intro z hz
    exact hMap hz
  obtain ⟨u, hu, hZero⟩ :=
    affine_rows_on_the_inverse_image p k center L O hO jets hj
  let g : E4 → FullRead p :=
    fun z => T (jets [] (θ z))
  have hg : (fun z => u [] z) =ᵐ[Flat U] g :=
    hZero
  obtain ⟨J, hJ, hWeakValue, f, hf, hContinuousValue, C, hC, hBound⟩ :=
    two_window_reads p k hk U hWU u hu g hg
  refine ⟨J, hJ, ?_, f, hf, ?_, C, hC, hBound⟩
  · show (fun z => J [] z) =ᵐ[Flat W] fun z => T (jets [] (θ z))
    exact hWeakValue
  · show f =ᵐ[Flat Q] fun z => T (jets [] (θ z))
    exact hContinuousValue

end KnotHolonomy.ProofExecution20261113.OriginalAffineWindowHasTheSameOrderedChartJetsAndContinuousValue
