import KnotHolonomy.ProofExecution20261113.OriginalAffineWindowHasTheSameOrderedChartJetsAndContinuousValue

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
open OriginalAffineWindowHasTheSameOrderedChartJetsAndContinuousValue

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineOneFormAndReferenceHaveTheirActualContinuousConnectionRows

/-- For one covariant slot the entire ordered index is its unique entry.
Reindex before using the read, so no summand over the four directions is lost. -/
private theorem one_slot_as_four_directions
    (L : E4 ≃L[ℝ] E4) (u : FullRead 1) (j : Fin 4) (c : Fin Colors) :
    (affineTensorSlotRead 1 L.toContinuousLinearMap u).ofLp (![j], c) =
      ∑ i : Fin 4, (L (EuclideanSpace.single j (1 : ℝ))).ofLp i *
        u.ofLp (![i], c) := by
  classical
  let e := Equiv.funUnique (Fin 1) (Fin 4)
  change (∑ β : Fin 1 → Fin 4,
    (∏ t : Fin 1, (L (EuclideanSpace.single ((![j] : Fin 1 → Fin 4) t)
      (1 : ℝ))).ofLp (β t)) * u.ofLp (β, c)) = _
  refine Fintype.sum_equiv e _ _ ?_
  intro β
  have hβ : (![e β] : Fin 1 → Fin 4) = β := by
    funext t
    fin_cases t
    rfl
  rw [Fin.prod_univ_one, hβ]
  rfl

/-- The real scalar coordinate of the adjoint basis commutes with the
finite weighted difference of the connection and its reference. -/
private theorem weighted_difference_coordinate
    (w : Fin 4 → ℝ)
    (A r : Fin 4 → ASDAdjoint.AdjointModel)
    (c : Fin Colors) :
    let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    b.repr ((∑ i, w i • A i) - (∑ i, w i • r i)) c =
      ∑ i, w i * b.repr (A i - r i) c := by
  intro b
  let P : ASDAdjoint.AdjointModel →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) c).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  change P ((∑ i, w i • A i) - (∑ i, w i • r i)) =
    ∑ i, w i * P (A i - r i)
  rw [← Finset.sum_sub_distrib, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_sub, map_smul, smul_eq_mul]

/-- The physical difference can be recovered continuously by inverting
the very basis used to state the coefficient identities. -/
private theorem decode_continuous_rows
    (g : E4 → FullRead 1) (hg : Continuous g) :
    let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    ∃ R : Fin 4 → E4 → ASDAdjoint.AdjointModel,
      (∀ j, Continuous (R j)) ∧
      ∀ j z (v : ASDAdjoint.AdjointModel),
        (∀ c : Fin Colors, (g z).ofLp (![j], c) = b.repr v c) →
        R j z = v := by
  intro b
  let coords (j : Fin 4) (z : E4) : EuclideanSpace ℝ (Fin Colors) :=
    WithLp.toLp 2 (fun c : Fin Colors => (g z).ofLp (![j], c))
  have hCoords (j : Fin 4) : Continuous (coords j) := by
    have hc (c : Fin Colors) : Continuous (fun z : E4 => (g z).ofLp (![j], c)) :=
      (EuclideanSpace.proj (𝕜 := ℝ)
        ((![j], c) : TensorHSReadout.Index 4 Colors 1)).continuous.comp hg
    have hAll : Continuous (fun z : E4 => fun c : Fin Colors =>
        (g z).ofLp (![j], c)) :=
      continuous_pi hc
    exact (PiLp.continuous_toLp 2 (fun _ : Fin Colors => ℝ)).comp hAll
  let R (j : Fin 4) (z : E4) := b.repr.symm (coords j z)
  refine ⟨R, ?_, ?_⟩
  · intro j
    exact b.repr.symm.continuous.comp (hCoords j)
  · intro j z v hv
    have h : coords j z = b.repr v := by
      apply PiLp.ext
      intro c
      exact hv c
    change b.repr.symm (coords j z) = v
    rw [h, b.repr.symm_apply_apply]

/-- A single bound serves all directions, including directions in which the
reference or the transformed difference vanishes identically. -/
private theorem common_bound_on_the_compact_window
    (Q : Set E4) (hQ : IsCompact Q)
    (f : Fin 4 → E4 → ASDAdjoint.AdjointModel)
    (hf : ∀ j, ContinuousOn (f j) Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j z, z ∈ Q → ‖f j z‖ ≤ C := by
  classical
  have hOne (j : Fin 4) :
      ∃ C : ℝ, ∀ z ∈ Q, ‖f j z‖ ≤ C :=
    hQ.exists_bound_of_continuousOn (hf j)
  choose C hC using hOne
  refine ⟨∑ i, |C i|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro j z hz
  calc
    ‖f j z‖ ≤ C j := hC j z hz
    _ ≤ |C j| := le_abs_self _
    _ ≤ ∑ i, |C i| :=
      Finset.single_le_sum (f := fun i => |C i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

theorem the_affine_one_form_and_reference_have_one_continuous_representative_of_the_actual_connection_on_the_quarter_ball :
  ∀ (k : ℕ) (center : E4) (L : E4 ≃L[ℝ] E4) (O : Set E4),
    let θ := fun z : E4 => center + L z
    let W := Metric.ball (0 : E4) (1/2)
    let Q := Metric.closedBall (0 : E4) (1/4)
    let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    let e := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)
    3 ≤ k → IsOpen O → MapsTo θ W O →
    ∀ (jets : List (Fin 4) → Lp (FullRead 1) 2 (Flat O))
      (r A : Fin 4 → E4 → ASDAdjoint.AdjointModel),
      OrderedWeakJets O k jets → (∀ j, ContinuousOn (r j) O) →
      (∀ᵐ y ∂(Flat O), ∀ j (c : Fin Colors),
        (jets [] y).ofLp (![j], c) = b.repr (A j y - r j y) c) →
      let act := fun (F : Fin 4 → E4 → ASDAdjoint.AdjointModel) (j : Fin 4) (z : E4) =>
        ∑ i : Fin 4, (L (e j)).ofLp i • F i (θ z)
      (∃ J : List (Fin 4) → Lp (FullRead 1) 2 (Flat W),
        OrderedWeakJets W k J ∧
        ∀ᵐ z ∂(Flat W), ∀ j (c : Fin Colors),
          (J [] z).ofLp (![j], c) = b.repr (act A j z - act r j z) c) ∧
      ∃ f : Fin 4 → E4 → ASDAdjoint.AdjointModel,
        (∀ j, ContinuousOn (f j) Q) ∧
        (∀ᵐ z ∂(Flat Q), ∀ j, f j z = act A j z) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ j z, z ∈ Q → ‖f j z‖ ≤ C := by
  classical
  intro k center L O θ W Q b e hk hO hMap jets r A hj hr hInput act
  let U := θ ⁻¹' O
  let T := affineTensorSlotRead 1 L.toContinuousLinearMap
  have hWU : W ⊆ U := by
    intro z hz
    exact hMap hz
  have hQW : Q ⊆ W :=
    Metric.closedBall_subset_ball (by norm_num)
  have hFlatW : Flat W ≤ Flat U :=
    Measure.restrict_mono hWU le_rfl
  have hFlatQ : Flat Q ≤ Flat W :=
    Measure.restrict_mono hQW le_rfl
  have hTransport :=
    same_original_affine_coordinate_is_nonsingular_on_its_actual_restrictions
      center L O
  have hOnU :
      ∀ᵐ z ∂(Flat U), ∀ j (c : Fin Colors),
        (jets [] (θ z)).ofLp (![j], c) =
          b.repr (A j (θ z) - r j (θ z)) c :=
    hTransport.ae hInput
  have hOnW :
      ∀ᵐ z ∂(Flat W), ∀ j (c : Fin Colors),
        (jets [] (θ z)).ofLp (![j], c) =
          b.repr (A j (θ z) - r j (θ z)) c :=
    hOnU.filter_mono (ae_mono hFlatW)
  have hSlots :
      ∀ᵐ z ∂(Flat W), ∀ j (c : Fin Colors),
        (T (jets [] (θ z))).ofLp (![j], c) =
          b.repr (act A j z - act r j z) c := by
    filter_upwards [hOnW] with z hz
    intro j c
    let w : Fin 4 → ℝ := fun i => (L (e j)).ofLp i
    calc
      _ = ∑ i : Fin 4, w i * (jets [] (θ z)).ofLp (![i], c) :=
        one_slot_as_four_directions L (jets [] (θ z)) j c
      _ = ∑ i : Fin 4, w i * b.repr (A i (θ z) - r i (θ z)) c := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hz i c]
      _ = b.repr (act A j z - act r j z) c :=
        (weighted_difference_coordinate w
          (fun i => A i (θ z)) (fun i => r i (θ z)) c).symm
  obtain ⟨J, hJ, hJRead, g, hg, hgRead, _⟩ :=
    the_affine_normalization_preserves_every_ordered_row_and_gives_the_literal_continuous_tensor_on_the_inner_window
      1 k center L O hk hO hMap jets hj
  constructor
  · refine ⟨J, hJ, ?_⟩
    filter_upwards [hJRead, hSlots] with z hRow hSlot
    intro j c
    rw [hRow]
    exact hSlot j c
  have hInner :
      ∀ᵐ z ∂(Flat Q), ∀ j (c : Fin Colors),
        (T (jets [] (θ z))).ofLp (![j], c) =
          b.repr (act A j z - act r j z) c :=
    hSlots.filter_mono (ae_mono hFlatQ)
  have hθ : Continuous θ :=
    continuous_const.add L.continuous
  have hMapQ : MapsTo θ Q O := by
    intro z hz
    exact hMap (hQW hz)
  have hRef (j : Fin 4) : ContinuousOn (act r j) Q := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hw : ContinuousOn (fun _ : E4 => ((L (e j)).ofLp i : ℝ)) Q :=
      continuousOn_const
    exact hw.smul ((hr i).comp hθ.continuousOn hMapQ)
  obtain ⟨R, hR, hDecode⟩ := decode_continuous_rows g hg
  let f (j : Fin 4) (z : E4) := R j z + act r j z
  have hf (j : Fin 4) : ContinuousOn (f j) Q :=
    (hR j).continuousOn.add (hRef j)
  have hQ : IsCompact Q :=
    isCompact_closedBall (0 : E4) (1/4)
  refine ⟨f, hf, ?_, common_bound_on_the_compact_window Q hQ f hf⟩
  filter_upwards [hgRead, hInner] with z hValue hSlot
  intro j
  have hDifference : R j z = act A j z - act r j z := by
    apply hDecode j z
    intro c
    rw [hValue]
    exact hSlot j c
  change R j z + act r j z = act A j z
  rw [hDifference, sub_add_cancel]

end KnotHolonomy.ProofExecution20261113.OriginalAffineOneFormAndReferenceHaveTheirActualContinuousConnectionRows
