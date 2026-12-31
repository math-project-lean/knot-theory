import KnotHolonomy.ProofExecution20261113.OriginalEndPhysicalSlicesControlTheirValueAndJetByScalarCurlDivEnergy
import KnotHolonomy.ProofExecution20261113.OriginalEndBoundedScalarCurlHasItsActualAxisGreenPairing

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators Matrix InnerProductSpace Classical
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalEndPhysicalSlicesShareTheSameScalarHilbertGapAndGreenPairing

private theorem scalar_pairing
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (f g : P → ℝ) (u v : Lp ℝ 2 μ)
    (hu : ∀ᵐ q ∂μ, u q = f q)
    (hv : ∀ᵐ q ∂μ, v q = g q) :
    Integrable (fun q => ⟪f q, g q⟫_ℝ) μ ∧
    (∫ q, ⟪f q, g q⟫_ℝ ∂μ) = ⟪u, v⟫_ℝ := by
  have hPair :
      (fun q => ⟪u q, v q⟫_ℝ) =ᵐ[μ] (fun q => ⟪f q, g q⟫_ℝ) := by
    filter_upwards [hu, hv] with q hq hq'
    exact congrArg₂ (fun x y : ℝ => ⟪x, y⟫_ℝ) hq hq'
  constructor
  · exact (L2.integrable_inner (𝕜 := ℝ) u v).congr hPair
  · calc
      _ = ∫ q, ⟪u q, v q⟫_ℝ ∂μ :=
        (integral_congr_ae hPair).symm
      _ = ⟪u, v⟫_ℝ := (L2.inner_def _ _).symm

private theorem finite_pairing
    {P ι : Type*} [MeasurableSpace P] [Fintype ι] {μ : Measure P}
    (f g : P → EuclideanSpace ℝ ι)
    (U V : ι → Lp ℝ 2 μ)
    (hU : ∀ i, ∀ᵐ q ∂μ, U i q = f q i)
    (hV : ∀ i, ∀ᵐ q ∂μ, V i q = g q i) :
    (∫ q, ⟪f q, g q⟫_ℝ ∂μ) = ∑ i, ⟪U i, V i⟫_ℝ := by
  let term := fun (i : ι) (q : P) => ⟪f q i, g q i⟫_ℝ
  have hTerm (i : ι) :
      Integrable (term i) μ ∧
      (∫ q, term i q ∂μ) = ⟪U i, V i⟫_ℝ :=
    scalar_pairing (fun q => f q i) (fun q => g q i)
      (U i) (V i) (hU i) (hV i)
  have hPoint (q : P) :
      ⟪f q, g q⟫_ℝ = ∑ i, term i q := by
    exact PiLp.inner_apply (𝕜 := ℝ) (f q) (g q)
  calc
    _ = ∫ q, ∑ i, term i q ∂μ :=
      integral_congr_ae (Eventually.of_forall hPoint)
    _ = ∑ i, ∫ q, term i q ∂μ :=
      integral_finsetSum _ (fun i _ => (hTerm i).1)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hTerm i).2

private theorem difference_read
    {P ι : Type*} [MeasurableSpace P] [Fintype ι] {μ : Measure P}
    (f g : P → EuclideanSpace ℝ ι)
    (U V : ι → Lp ℝ 2 μ)
    (hU : ∀ i, ∀ᵐ q ∂μ, U i q = f q i)
    (hV : ∀ i, ∀ᵐ q ∂μ, V i q = g q i) :
    ∀ i, ∀ᵐ q ∂μ, (U i - V i) q = (f q - g q) i := by
  intro i
  filter_upwards [Lp.coeFn_sub (U i) (V i), hU i, hV i] with q hq hu hv
  calc
    _ = U i q - V i q := hq
    _ = f q i - g q i := congrArg₂ (· - ·) hu hv
    _ = _ := rfl

private theorem difference_energy
    {P ι : Type*} [MeasurableSpace P] [Fintype ι] {μ : Measure P}
    (f g : P → EuclideanSpace ℝ ι)
    (U V : ι → Lp ℝ 2 μ)
    (hU : ∀ i, ∀ᵐ q ∂μ, U i q = f q i)
    (hV : ∀ i, ∀ᵐ q ∂μ, V i q = g q i) :
    (∫ q, ‖f q - g q‖ ^ 2 ∂μ) = ∑ i, ‖U i - V i‖ ^ 2 := by
  let w := fun q => f q - g q
  let W := fun i => U i - V i
  have hW : ∀ i, ∀ᵐ q ∂μ, W i q = w q i :=
    difference_read f g U V hU hV
  calc
    _ = ∫ q, ⟪w q, w q⟫_ℝ ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun q => (real_inner_self_eq_norm_sq (w q)).symm)
    _ = ∑ i, ⟪W i, W i⟫_ℝ := finite_pairing w w W W hW hW
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact real_inner_self_eq_norm_sq (W i)

private theorem first_difference_identity
    {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U U' R R' : ι → E)
    (hCross : (∑ i, ⟪U i, R' i⟫_ℝ) = ∑ i, ⟪U' i, R i⟫_ℝ) :
    (∑ i, ⟪U i, R i⟫_ℝ) - (∑ i, ⟪U' i, R' i⟫_ℝ) =
      ∑ i, ⟪U i - U' i, R i + R' i⟫_ℝ := by
  have hExpand :
      (∑ i, ⟪U i - U' i, R i + R' i⟫_ℝ) =
        ((∑ i, ⟪U i, R i⟫_ℝ) + (∑ i, ⟪U i, R' i⟫_ℝ)) -
        ((∑ i, ⟪U' i, R i⟫_ℝ) + (∑ i, ⟪U' i, R' i⟫_ℝ)) := by
    simp_rw [inner_sub_left, inner_add_right, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hExpand, hCross]
  ring

private theorem second_difference_identity
    {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U U' R R' : ι → E)
    (hCross : (∑ i, ⟪U i, R' i⟫_ℝ) = ∑ i, ⟪U' i, R i⟫_ℝ) :
    (∑ i, ⟪U i, R i⟫_ℝ) - (∑ i, ⟪U' i, R' i⟫_ℝ) =
      ∑ i, ⟪U i + U' i, R i - R' i⟫_ℝ := by
  have hExpand :
      (∑ i, ⟪U i + U' i, R i - R' i⟫_ℝ) =
        ((∑ i, ⟪U i, R i⟫_ℝ) - (∑ i, ⟪U i, R' i⟫_ℝ)) +
        ((∑ i, ⟪U' i, R i⟫_ℝ) - (∑ i, ⟪U' i, R' i⟫_ℝ)) := by
    simp_rw [inner_add_left, inner_sub_right, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hExpand, hCross]
  ring

private theorem green_pairing_in_coordinates
    {P ι : Type*} [MeasurableSpace P] [Fintype ι] {μ : Measure P}
    (u v r s : P → EuclideanSpace ℝ ι)
    (hGreen : (∫ q, ⟪u q, s q⟫_ℝ ∂μ) = ∫ q, ⟪v q, r q⟫_ℝ ∂μ)
    (U U' R R' : ι → Lp ℝ 2 μ)
    (hU : ∀ i, ∀ᵐ q ∂μ, U i q = u q i)
    (hU' : ∀ i, ∀ᵐ q ∂μ, U' i q = v q i)
    (hR : ∀ i, ∀ᵐ q ∂μ, R i q = r q i)
    (hR' : ∀ i, ∀ᵐ q ∂μ, R' i q = s q i) :
    (∑ i, ⟪U i, R' i⟫_ℝ) = (∑ i, ⟪U' i, R i⟫_ℝ) ∧
    (∫ q, ⟪u q, s q⟫_ℝ ∂μ) = (∑ i, ⟪U i, R' i⟫_ℝ) ∧
    (∫ q, ⟪v q, r q⟫_ℝ ∂μ) = (∑ i, ⟪U' i, R i⟫_ℝ) ∧
    (∑ i, ⟪U i, R i⟫_ℝ) - (∑ i, ⟪U' i, R' i⟫_ℝ) =
      (∑ i, ⟪U i - U' i, R i + R' i⟫_ℝ) ∧
    (∑ i, ⟪U i, R i⟫_ℝ) - (∑ i, ⟪U' i, R' i⟫_ℝ) =
      (∑ i, ⟪U i + U' i, R i - R' i⟫_ℝ) := by
  have hLeft := finite_pairing u s U R' hU hR'
  have hRight := finite_pairing v r U' R hU' hR
  have hCross : (∑ i, ⟪U i, R' i⟫_ℝ) = ∑ i, ⟪U' i, R i⟫_ℝ := by
    calc
      _ = ∫ q, ⟪u q, s q⟫_ℝ ∂μ := hLeft.symm
      _ = ∫ q, ⟪v q, r q⟫_ℝ ∂μ := hGreen
      _ = _ := hRight
  exact ⟨hCross, hLeft, hRight,
    first_difference_identity U U' R R' hCross,
    second_difference_identity U U' R R' hCross⟩

theorem physical_slices_share_the_same_scalar_hilbert_gap_and_green_pairing :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let L := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) =>
      ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let readZero := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : L)
    let readJet := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g Dref (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let rot := fun (a : F) (q : P) =>
      let j := readJet a q
      (WithLp.toLp 2 (![j (1,2) - j (2,1), j (2,0) - j (0,2), j (0,1) - j (1,0)] :
        Fin 3 → ℝ) : L)
    let div := fun (a : F) (q : P) => -(∑ i : Fin 3, readJet a q (i,i))
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      (∀ a : F, CovariantSobolev.SmoothTensor ℝ (T a) →
        MemLp (readZero a) 2 μ → MemLp (readJet a) 2 μ →
        (∃ A : ℝ, ∀ q : P, ‖readZero a q‖ ≤ A) →
        MemLp (rot a) 2 μ ∧ MemLp (div a) 2 μ ∧
        (∀ i : Fin 3, MemLp (fun q => readZero a q i) 2 μ) ∧
        (∀ i : Fin 3, MemLp (fun q => rot a q i) 2 μ) ∧
        (∀ ij : Fin 3 × Fin 3, MemLp (fun q => readJet a q ij) 2 μ) ∧
        δ * (∫ q, ‖readZero a q‖ ^ 2 ∂μ) ≤
          (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        (∫ q, ‖readZero a q‖ ^ 2 ∂μ) + (∫ q, ‖readJet a q‖ ^ 2 ∂μ) ≤
          D ^ 2 * (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        Integrable (fun q => ‖rot a q‖ ^ 2 + div a q ^ 2) μ ∧
        (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) =
          (∑ i : Fin 3, ∫ q, rot a q i ^ 2 ∂μ) + (∫ q, div a q ^ 2 ∂μ) ∧
        (∫ q, ‖readZero a q‖ ^ 2 ∂μ) = ∑ i : Fin 3, ∫ q, readZero a q i ^ 2 ∂μ ∧
        (∫ q, ‖readJet a q‖ ^ 2 ∂μ) = ∑ ij : Fin 3 × Fin 3, ∫ q, readJet a q ij ^ 2 ∂μ ∧
        (∀ i : Fin 3, δ * (∫ q, readZero a q i ^ 2 ∂μ) ≤
          ∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        (∀ ij : Fin 3 × Fin 3, (∫ q, readJet a q ij ^ 2 ∂μ) ≤
          D ^ 2 * (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ)) ∧
        (∀ i : Fin 3, (∫ q, rot a q i ^ 2 ∂μ) ≤
          ∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        ∀ U R : Fin 3 → Lp ℝ 2 μ,
          (∀ i, ∀ᵐ q ∂μ, U i q = readZero a q i) →
          (∀ i, ∀ᵐ q ∂μ, R i q = rot a q i) →
          (∫ q, ‖readZero a q‖ ^ 2 ∂μ) = ∑ i, ‖U i‖ ^ 2 ∧
          (∫ q, ‖rot a q‖ ^ 2 ∂μ) = ∑ i, ‖R i‖ ^ 2 ∧
          (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) =
            (∑ i, ‖R i‖ ^ 2) + (∫ q, div a q ^ 2 ∂μ) ∧
          δ * (∑ i, ‖U i‖ ^ 2) ≤
            (∑ i, ‖R i‖ ^ 2) + (∫ q, div a q ^ 2 ∂μ) ∧
          (∑ i, ‖U i‖ ^ 2) + (∫ q, ‖readJet a q‖ ^ 2 ∂μ) ≤
            D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + (∫ q, div a q ^ 2 ∂μ)) ∧
          ∀ (J : Fin 3 × Fin 3 → Lp ℝ 2 μ) (W : Lp ℝ 2 μ),
            (∀ ij, ∀ᵐ q ∂μ, J ij q = readJet a q ij) →
            (∀ᵐ q ∂μ, W q = div a q) →
            (∫ q, ‖readJet a q‖ ^ 2 ∂μ) = (∑ ij, ‖J ij‖ ^ 2) ∧
            (∫ q, div a q ^ 2 ∂μ) = ‖W‖ ^ 2 ∧
            δ * (∑ i, ‖U i‖ ^ 2) ≤ (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 ∧
            (∑ i, ‖U i‖ ^ 2) + (∑ ij, ‖J ij‖ ^ 2) ≤
              D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2)) ∧
      ∀ a b : F, CovariantSobolev.SmoothTensor ℝ (T a) →
        CovariantSobolev.SmoothTensor ℝ (T b) →
        MemLp (readZero a) 2 μ → MemLp (readJet a) 2 μ →
        MemLp (readZero b) 2 μ → MemLp (readJet b) 2 μ →
        (∃ A : ℝ, ∀ q : P, ‖readZero a q‖ ≤ A) →
        (∃ B : ℝ, ∀ q : P, ‖readZero b q‖ ≤ B) →
        ∀ U U' R R' : Fin 3 → Lp ℝ 2 μ,
          (∀ i, ∀ᵐ q ∂μ, U i q = readZero a q i) →
          (∀ i, ∀ᵐ q ∂μ, U' i q = readZero b q i) →
          (∀ i, ∀ᵐ q ∂μ, R i q = rot a q i) →
          (∀ i, ∀ᵐ q ∂μ, R' i q = rot b q i) →
          (∑ i, ⟪U i, R' i⟫_ℝ) = (∑ i, ⟪U' i, R i⟫_ℝ) ∧
          Integrable (fun q => ⟪readZero a q, rot b q⟫_ℝ) μ ∧
          Integrable (fun q => ⟪readZero b q, rot a q⟫_ℝ) μ ∧
          (∫ q, ⟪readZero a q, rot b q⟫_ℝ ∂μ) = (∑ i, ⟪U i, R' i⟫_ℝ) ∧
          (∫ q, ⟪readZero b q, rot a q⟫_ℝ ∂μ) = (∑ i, ⟪U' i, R i⟫_ℝ) ∧
          (∫ q, ‖readZero a q - readZero b q‖ ^ 2 ∂μ) = ∑ i, ‖U i - U' i‖ ^ 2 ∧
          (∫ q, ‖rot a q - rot b q‖ ^ 2 ∂μ) = ∑ i, ‖R i - R' i‖ ^ 2 ∧
          (∑ i, ⟪U i, R i⟫_ℝ) - (∑ i, ⟪U' i, R' i⟫_ℝ) =
            (∑ i, ⟪U i - U' i, R i + R' i⟫_ℝ) ∧
          (∑ i, ⟪U i, R i⟫_ℝ) - (∑ i, ⟪U' i, R' i⟫_ℝ) =
            (∑ i, ⟪U i + U' i, R i - R' i⟫_ℝ) ∧
          (∫ q, ⟪readZero a q, rot a q⟫_ℝ ∂μ) -
            (∫ q, ⟪readZero b q, rot b q⟫_ℝ ∂μ) =
            (∑ i, ⟪U i - U' i, R i + R' i⟫_ℝ) ∧
          (∫ q, ⟪readZero a q, rot a q⟫_ℝ ∂μ) -
            (∫ q, ⟪readZero b q, rot b q⟫_ℝ ∂μ) =
            (∑ i, ⟪U i + U' i, R i - R' i⟫_ℝ) := by
  intro K n hnPos hn P μ g e Dref L V F T readZero readJet rot div
  obtain ⟨D, δ, hD, hδ, hSingle⟩ :=
    OriginalEndPhysicalSlicesControlTheirValueAndJetByScalarCurlDivEnergy.physical_slices_control_their_value_and_jet_by_scalar_curl_div_energy
      K n hnPos hn
  refine ⟨D, δ, hD, hδ, hSingle, ?_⟩
  intro a b ha hb ha₀ ha₁ hb₀ hb₁ hBoundA hBoundB U U' R R' hU hU' hR hR'
  have hRotA : MemLp (rot a) 2 μ :=
    (hSingle a ha ha₀ ha₁ hBoundA).1
  have hRotB : MemLp (rot b) 2 μ :=
    (hSingle b hb hb₀ hb₁ hBoundB).1
  obtain ⟨A, hA⟩ := hBoundA
  have hNonneg : 0 ≤ max A 0 := le_max_right _ _
  have hMax (q : P) : ‖readZero a q‖ ≤ max A 0 :=
    (hA q).trans (le_max_left _ _)
  obtain ⟨hIntAB, hIntBA, hGreen⟩ :=
    OriginalEndBoundedScalarCurlHasItsActualAxisGreenPairing.the_original_end_bounded_scalar_curl_has_its_actual_axis_green_pairing
      K n hnPos hn a b ha hb ha₀ hb₀ hRotA hRotB (max A 0) hNonneg hMax
  have hPhysical :
      (∫ q, ⟪readZero a q, rot b q⟫_ℝ ∂μ) =
        ∫ q, ⟪readZero b q, rot a q⟫_ℝ ∂μ := hGreen
  obtain ⟨hCross, hAB, hBA, hDiffU, hDiffR⟩ :=
    green_pairing_in_coordinates (readZero a) (readZero b) (rot a) (rot b)
      hPhysical U U' R R' hU hU' hR hR'
  have hValue :
      (∫ q, ‖readZero a q - readZero b q‖ ^ 2 ∂μ) =
        ∑ i, ‖U i - U' i‖ ^ 2 :=
    difference_energy (readZero a) (readZero b) U U' hU hU'
  have hCurl :
      (∫ q, ‖rot a q - rot b q‖ ^ 2 ∂μ) =
        ∑ i, ‖R i - R' i‖ ^ 2 :=
    difference_energy (rot a) (rot b) R R' hR hR'
  have hSelfA :
      (∫ q, ⟪readZero a q, rot a q⟫_ℝ ∂μ) = ∑ i, ⟪U i, R i⟫_ℝ :=
    finite_pairing (readZero a) (rot a) U R hU hR
  have hSelfB :
      (∫ q, ⟪readZero b q, rot b q⟫_ℝ ∂μ) = ∑ i, ⟪U' i, R' i⟫_ℝ :=
    finite_pairing (readZero b) (rot b) U' R' hU' hR'
  have hChange := congrArg₂ (fun x y : ℝ => x - y) hSelfA hSelfB
  exact ⟨hCross, hIntAB, hIntBA, hAB, hBA, hValue, hCurl, hDiffU, hDiffR,
    hChange.trans hDiffU, hChange.trans hDiffR⟩

private theorem checkedExpected :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let L := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) =>
      ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let readZero := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : L)
    let readJet := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g Dref (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let rot := fun (a : F) (q : P) =>
      let j := readJet a q
      (WithLp.toLp 2 (![j (1,2) - j (2,1), j (2,0) - j (0,2), j (0,1) - j (1,0)] :
        Fin 3 → ℝ) : L)
    let div := fun (a : F) (q : P) => -(∑ i : Fin 3, readJet a q (i,i))
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      (∀ a : F, CovariantSobolev.SmoothTensor ℝ (T a) →
        MemLp (readZero a) 2 μ → MemLp (readJet a) 2 μ →
        (∃ A : ℝ, ∀ q : P, ‖readZero a q‖ ≤ A) →
        MemLp (rot a) 2 μ ∧ MemLp (div a) 2 μ ∧
        (∀ i : Fin 3, MemLp (fun q => readZero a q i) 2 μ) ∧
        (∀ i : Fin 3, MemLp (fun q => rot a q i) 2 μ) ∧
        (∀ ij : Fin 3 × Fin 3, MemLp (fun q => readJet a q ij) 2 μ) ∧
        δ * (∫ q, ‖readZero a q‖ ^ 2 ∂μ) ≤
          (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        (∫ q, ‖readZero a q‖ ^ 2 ∂μ) + (∫ q, ‖readJet a q‖ ^ 2 ∂μ) ≤
          D ^ 2 * (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        Integrable (fun q => ‖rot a q‖ ^ 2 + div a q ^ 2) μ ∧
        (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) =
          (∑ i : Fin 3, ∫ q, rot a q i ^ 2 ∂μ) + (∫ q, div a q ^ 2 ∂μ) ∧
        (∫ q, ‖readZero a q‖ ^ 2 ∂μ) = ∑ i : Fin 3, ∫ q, readZero a q i ^ 2 ∂μ ∧
        (∫ q, ‖readJet a q‖ ^ 2 ∂μ) = ∑ ij : Fin 3 × Fin 3, ∫ q, readJet a q ij ^ 2 ∂μ ∧
        (∀ i : Fin 3, δ * (∫ q, readZero a q i ^ 2 ∂μ) ≤
          ∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        (∀ ij : Fin 3 × Fin 3, (∫ q, readJet a q ij ^ 2 ∂μ) ≤
          D ^ 2 * (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ)) ∧
        (∀ i : Fin 3, (∫ q, rot a q i ^ 2 ∂μ) ≤
          ∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        ∀ U R : Fin 3 → Lp ℝ 2 μ,
          (∀ i, ∀ᵐ q ∂μ, U i q = readZero a q i) →
          (∀ i, ∀ᵐ q ∂μ, R i q = rot a q i) →
          (∫ q, ‖readZero a q‖ ^ 2 ∂μ) = ∑ i, ‖U i‖ ^ 2 ∧
          (∫ q, ‖rot a q‖ ^ 2 ∂μ) = ∑ i, ‖R i‖ ^ 2 ∧
          (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) =
            (∑ i, ‖R i‖ ^ 2) + (∫ q, div a q ^ 2 ∂μ) ∧
          δ * (∑ i, ‖U i‖ ^ 2) ≤
            (∑ i, ‖R i‖ ^ 2) + (∫ q, div a q ^ 2 ∂μ) ∧
          (∑ i, ‖U i‖ ^ 2) + (∫ q, ‖readJet a q‖ ^ 2 ∂μ) ≤
            D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + (∫ q, div a q ^ 2 ∂μ)) ∧
          ∀ (J : Fin 3 × Fin 3 → Lp ℝ 2 μ) (W : Lp ℝ 2 μ),
            (∀ ij, ∀ᵐ q ∂μ, J ij q = readJet a q ij) →
            (∀ᵐ q ∂μ, W q = div a q) →
            (∫ q, ‖readJet a q‖ ^ 2 ∂μ) = (∑ ij, ‖J ij‖ ^ 2) ∧
            (∫ q, div a q ^ 2 ∂μ) = ‖W‖ ^ 2 ∧
            δ * (∑ i, ‖U i‖ ^ 2) ≤ (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 ∧
            (∑ i, ‖U i‖ ^ 2) + (∑ ij, ‖J ij‖ ^ 2) ≤
              D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2)) ∧
      ∀ a b : F, CovariantSobolev.SmoothTensor ℝ (T a) →
        CovariantSobolev.SmoothTensor ℝ (T b) →
        MemLp (readZero a) 2 μ → MemLp (readJet a) 2 μ →
        MemLp (readZero b) 2 μ → MemLp (readJet b) 2 μ →
        (∃ A : ℝ, ∀ q : P, ‖readZero a q‖ ≤ A) →
        (∃ B : ℝ, ∀ q : P, ‖readZero b q‖ ≤ B) →
        ∀ U U' R R' : Fin 3 → Lp ℝ 2 μ,
          (∀ i, ∀ᵐ q ∂μ, U i q = readZero a q i) →
          (∀ i, ∀ᵐ q ∂μ, U' i q = readZero b q i) →
          (∀ i, ∀ᵐ q ∂μ, R i q = rot a q i) →
          (∀ i, ∀ᵐ q ∂μ, R' i q = rot b q i) →
          (∑ i, ⟪U i, R' i⟫_ℝ) = (∑ i, ⟪U' i, R i⟫_ℝ) ∧
          Integrable (fun q => ⟪readZero a q, rot b q⟫_ℝ) μ ∧
          Integrable (fun q => ⟪readZero b q, rot a q⟫_ℝ) μ ∧
          (∫ q, ⟪readZero a q, rot b q⟫_ℝ ∂μ) = (∑ i, ⟪U i, R' i⟫_ℝ) ∧
          (∫ q, ⟪readZero b q, rot a q⟫_ℝ ∂μ) = (∑ i, ⟪U' i, R i⟫_ℝ) ∧
          (∫ q, ‖readZero a q - readZero b q‖ ^ 2 ∂μ) = ∑ i, ‖U i - U' i‖ ^ 2 ∧
          (∫ q, ‖rot a q - rot b q‖ ^ 2 ∂μ) = ∑ i, ‖R i - R' i‖ ^ 2 ∧
          (∑ i, ⟪U i, R i⟫_ℝ) - (∑ i, ⟪U' i, R' i⟫_ℝ) =
            (∑ i, ⟪U i - U' i, R i + R' i⟫_ℝ) ∧
          (∑ i, ⟪U i, R i⟫_ℝ) - (∑ i, ⟪U' i, R' i⟫_ℝ) =
            (∑ i, ⟪U i + U' i, R i - R' i⟫_ℝ) ∧
          (∫ q, ⟪readZero a q, rot a q⟫_ℝ ∂μ) -
            (∫ q, ⟪readZero b q, rot b q⟫_ℝ ∂μ) =
            (∑ i, ⟪U i - U' i, R i + R' i⟫_ℝ) ∧
          (∫ q, ⟪readZero a q, rot a q⟫_ℝ ∂μ) -
            (∫ q, ⟪readZero b q, rot b q⟫_ℝ ∂μ) =
            (∑ i, ⟪U i + U' i, R i - R' i⟫_ℝ) := physical_slices_share_the_same_scalar_hilbert_gap_and_green_pairing

end KnotHolonomy.ProofExecution20261113.OriginalEndPhysicalSlicesShareTheSameScalarHilbertGapAndGreenPairing
