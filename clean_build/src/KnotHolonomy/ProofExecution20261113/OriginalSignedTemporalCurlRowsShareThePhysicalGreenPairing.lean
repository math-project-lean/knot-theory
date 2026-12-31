import KnotHolonomy.ProofExecution20261113.OriginalSignedTemporalRowsInheritThePhysicalScalarGapAndJetBound
import KnotHolonomy.ProofExecution20261113.OriginalEndPhysicalSlicesShareTheSameScalarHilbertGapAndGreenPairing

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
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice
open OriginalEndPhysicalSlicesShareTheSameScalarHilbertGapAndGreenPairing
open OriginalSignedTemporalRowsInheritThePhysicalScalarGapAndJetBound

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedTemporalCurlRowsShareThePhysicalGreenPairing

private theorem double_difference_read
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (σ : ℝ) (f g : ℝ → P → ℝ)
    (u v : Lp (Lp ℝ 2 μ) 2 AxialLength)
    (hu : ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, u t q = σ * f t q)
    (hv : ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, v t q = σ * g t q) :
    ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, (u - v) t q = σ * (f t q - g t q) := by
  filter_upwards [hu, hv, Lp.coeFn_sub u v] with t ht ht' hsub
  change (u - v) t = u t - v t at hsub
  rw [hsub]
  filter_upwards [ht, ht', Lp.coeFn_sub (u t) (v t)] with q hq hq' he
  change (u t - v t) q = u t q - v t q at he
  rw [he, hq, hq', mul_sub]

private theorem spatial_negative_sum_read
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {ι : Type*} [Fintype ι]
    (σ : ℝ) (f : ι → P → ℝ) (u : ι → Lp ℝ 2 μ)
    (hu : ∀ i, ∀ᵐ q ∂μ, u i q = σ * f i q) :
    ∀ᵐ q ∂μ, (-(∑ i, u i) : Lp ℝ 2 μ) q = σ * (-(∑ i, f i q)) := by
  have ha : ∀ᵐ q ∂μ, ∀ i, u i q = σ * f i q := ae_all_iff.mpr hu
  filter_upwards [ha, Lp.coeFn_neg (∑ i, u i),
    Lp.coeFn_fun_finsetSum Finset.univ u] with q hq hneg hsum
  change (-(∑ i, u i) : Lp ℝ 2 μ) q = -((∑ i, u i) q) at hneg
  change (∑ i, u i) q = ∑ i, u i q at hsum
  rw [hneg, hsum, mul_neg, Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => hq i)

private theorem double_negative_sum_read
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {ι : Type*} [Fintype ι]
    (σ : ℝ) (f : ι → ℝ → P → ℝ)
    (u : ι → Lp (Lp ℝ 2 μ) 2 AxialLength)
    (hu : ∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, u i t q = σ * f i t q) :
    ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ,
      (-(∑ i, u i) : Lp (Lp ℝ 2 μ) 2 AxialLength) t q =
        σ * (-(∑ i, f i t q)) := by
  have ha : ∀ᵐ t ∂AxialLength, ∀ i, ∀ᵐ q ∂μ, u i t q = σ * f i t q :=
    ae_all_iff.mpr hu
  filter_upwards [ha, Lp.coeFn_neg (∑ i, u i),
    Lp.coeFn_fun_finsetSum Finset.univ u] with t ht hneg hsum
  change (-(∑ i, u i) : Lp (Lp ℝ 2 μ) 2 AxialLength) t =
    -((∑ i, u i) t) at hneg
  change (∑ i, u i) t = ∑ i, u i t at hsum
  rw [hneg, hsum]
  exact spatial_negative_sum_read σ (fun i => f i t) (fun i => u i t) ht

private theorem signed_curl_components
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (σ : ℝ) (j : ℝ → P → EuclideanSpace ℝ (Fin 3 × Fin 3))
    (Y : Fin 3 × Fin 3 → Lp (Lp ℝ 2 μ) 2 AxialLength)
    (hY : ∀ ij, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, Y ij t q = σ * j t q ij) :
    ∀ i : Fin 3, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ,
      (![Y (1,2) - Y (2,1), Y (2,0) - Y (0,2), Y (0,1) - Y (1,0)] i) t q =
        σ * (![j t q (1,2) - j t q (2,1), j t q (2,0) - j t q (0,2),
          j t q (0,1) - j t q (1,0)] i) := by
  have hd (k l : Fin 3 × Fin 3) :
      ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ,
        (Y k - Y l) t q = σ * (j t q k - j t q l) :=
    double_difference_read σ (fun t q => j t q k) (fun t q => j t q l)
      (Y k) (Y l) (hY k) (hY l)
  intro i
  fin_cases i
  · exact hd (1,2) (2,1)
  · exact hd (2,0) (0,2)
  · exact hd (0,1) (1,0)

private theorem signed_divergence_component
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (σ : ℝ) (j : ℝ → P → EuclideanSpace ℝ (Fin 3 × Fin 3))
    (Y : Fin 3 × Fin 3 → Lp (Lp ℝ 2 μ) 2 AxialLength)
    (hY : ∀ ij, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, Y ij t q = σ * j t q ij) :
    ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ,
      (-(∑ i : Fin 3, Y (i,i)) : Lp (Lp ℝ 2 μ) 2 AxialLength) t q =
        σ * (-(∑ i : Fin 3, j t q (i,i))) := by
  exact double_negative_sum_read σ
    (fun (i : Fin 3) t q => j t q (i,i))
    (fun i => Y (i,i)) (fun i => hY (i,i))

private theorem cancel_sign_pairing
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (σ : ℝ) (hσ : |σ| = 1) (u r : Fin 3 → H) :
    (∑ i, ⟪σ • u i, σ • r i⟫_ℝ) = ∑ i, ⟪u i, r i⟫_ℝ := by
  have hs : σ * σ = 1 := by
    rw [← sq, ← sq_abs, hσ, one_pow]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hs, one_mul]

private theorem cancel_sign_distance
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (σ : ℝ) (hσ : |σ| = 1) (u v : Fin 3 → H) :
    (∑ i, ‖σ • u i - σ • v i‖ ^ 2) =
      ∑ i, ‖u i - v i‖ ^ 2 := by
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, hσ, one_mul]

private theorem cancel_sign_first_difference
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (σ : ℝ) (hσ : |σ| = 1) (u v r s : Fin 3 → H)
    (h :
      (∑ i, ⟪σ • u i, σ • r i⟫_ℝ) - (∑ i, ⟪σ • v i, σ • s i⟫_ℝ) =
        ∑ i, ⟪σ • u i - σ • v i, σ • r i + σ • s i⟫_ℝ) :
    (∑ i, ⟪u i, r i⟫_ℝ) - (∑ i, ⟪v i, s i⟫_ℝ) =
      ∑ i, ⟪u i - v i, r i + s i⟫_ℝ := by
  rw [cancel_sign_pairing σ hσ u r, cancel_sign_pairing σ hσ v s] at h
  refine h.trans ?_
  calc
    _ = ∑ i, ⟪σ • (u i - v i), σ • (r i + s i)⟫_ℝ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [smul_sub, smul_add]
    _ = _ := cancel_sign_pairing σ hσ (fun i => u i - v i) (fun i => r i + s i)

private theorem cancel_sign_second_difference
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (σ : ℝ) (hσ : |σ| = 1) (u v r s : Fin 3 → H)
    (h :
      (∑ i, ⟪σ • u i, σ • r i⟫_ℝ) - (∑ i, ⟪σ • v i, σ • s i⟫_ℝ) =
        ∑ i, ⟪σ • u i + σ • v i, σ • r i - σ • s i⟫_ℝ) :
    (∑ i, ⟪u i, r i⟫_ℝ) - (∑ i, ⟪v i, s i⟫_ℝ) =
      ∑ i, ⟪u i + v i, r i - s i⟫_ℝ := by
  rw [cancel_sign_pairing σ hσ u r, cancel_sign_pairing σ hσ v s] at h
  refine h.trans ?_
  calc
    _ = ∑ i, ⟪σ • (u i + v i), σ • (r i - s i)⟫_ℝ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [smul_add, smul_sub]
    _ = _ := cancel_sign_pairing σ hσ (fun i => u i + v i) (fun i => r i - s i)

theorem signed_temporal_curl_rows_share_the_physical_green_pairing :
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
    let H := Lp ℝ 2 μ
    let X := Lp H 2 AxialLength
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ (σ : ℝ) (a : ℝ → F) (U R : Fin 3 → X) (Y : Fin 3 × Fin 3 → X) (W : X),
        |σ| = 1 →
        (∀ t : ℝ, 1 < t → CovariantSobolev.SmoothTensor ℝ (T (a t))) →
        (∀ t : ℝ, 1 < t → ∃ A : ℝ, ∀ q : P, ‖readZero (a t) q‖ ≤ A) →
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, U i t q = σ * readZero (a t) q i) →
        (∀ ij, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, Y ij t q = σ * readJet (a t) q ij) →
        let curlRows := fun y : Fin 3 × Fin 3 → X =>
          (![y (1,2) - y (2,1), y (2,0) - y (0,2), y (0,1) - y (1,0)] : Fin 3 → X)
        let conclusion : Prop :=
          (∀ᵐ t ∂AxialLength, MemLp (readZero (a t)) 2 μ) ∧
          (∀ᵐ t ∂AxialLength, MemLp (readJet (a t)) 2 μ) ∧
          (∀ᵐ t ∂AxialLength,
            δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) ∧
          (∀ᵐ t ∂AxialLength,
            (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
              D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) ∧
          (Integrable (fun t => ∫ q, ‖readZero (a t) q‖ ^ 2 ∂μ) AxialLength ∧
            (∫ t, (∫ q, ‖readZero (a t) q‖ ^ 2 ∂μ) ∂AxialLength) = ∑ i, ‖U i‖ ^ 2) ∧
          (Integrable (fun t => ∫ q, ‖readJet (a t) q‖ ^ 2 ∂μ) AxialLength ∧
            (∫ t, (∫ q, ‖readJet (a t) q‖ ^ 2 ∂μ) ∂AxialLength) = ∑ ij, ‖Y ij‖ ^ 2) ∧
          (Integrable (fun t => ∫ q, ‖rot (a t) q‖ ^ 2 ∂μ) AxialLength ∧
            (∫ t, (∫ q, ‖rot (a t) q‖ ^ 2 ∂μ) ∂AxialLength) = ∑ i, ‖R i‖ ^ 2) ∧
          (Integrable (fun t => ∫ q, div (a t) q ^ 2 ∂μ) AxialLength ∧
            (∫ t, (∫ q, div (a t) q ^ 2 ∂μ) ∂AxialLength) = ‖W‖ ^ 2) ∧
          (Integrable (fun t => ∫ q, ‖rot (a t) q‖ ^ 2 + div (a t) q ^ 2 ∂μ) AxialLength ∧
            (∫ t, (∫ q, ‖rot (a t) q‖ ^ 2 + div (a t) q ^ 2 ∂μ) ∂AxialLength) =
              (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2) ∧
          δ * (∑ i, ‖U i‖ ^ 2) ≤ (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 ∧
          (∑ i, ‖U i‖ ^ 2) + (∑ ij, ‖Y ij‖ ^ 2) ≤
            D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2) ∧
          (∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
            ∀ t s, good t → good s →
              (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ) ∧
          ∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
            ∀ t s, good t → good s →
              (∫ q, ⟪readZero (a t) q, rot (a s) q⟫_ℝ ∂μ) =
                (∑ i, ⟪U i t, R i s⟫_ℝ) ∧
              (∫ q, ⟪readZero (a t) q, rot (a s) q⟫_ℝ ∂μ) =
                (∫ q, ⟪readZero (a s) q, rot (a t) q⟫_ℝ ∂μ) ∧
              (∫ q, ‖readZero (a t) q - readZero (a s) q‖ ^ 2 ∂μ) =
                (∑ i, ‖U i t - U i s‖ ^ 2) ∧
              (∫ q, ‖rot (a t) q - rot (a s) q‖ ^ 2 ∂μ) =
                (∑ i, ‖R i t - R i s‖ ^ 2) ∧
              (∑ i, ⟪U i t, R i t⟫_ℝ) - (∑ i, ⟪U i s, R i s⟫_ℝ) =
                (∑ i, ⟪U i t - U i s, R i t + R i s⟫_ℝ) ∧
              (∑ i, ⟪U i t, R i t⟫_ℝ) - (∑ i, ⟪U i s, R i s⟫_ℝ) =
                (∑ i, ⟪U i t + U i s, R i t - R i s⟫_ℝ)
        ((∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, R i t q = σ * rot (a t) q i) →
          (∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, W t q = σ * div (a t) q) → conclusion) ∧
        ((∀ i, R i = curlRows Y i) → W = -(∑ i : Fin 3, Y (i,i)) → conclusion) := by
  intro K n hnPos hn P μ g e Dref L V F T readZero readJet rot div H X
  obtain ⟨D, δ, hD, hδ, hRows⟩ :=
    signed_temporal_rows_inherit_the_physical_scalar_gap_and_jet_bound K n hnPos hn
  obtain ⟨_D, _δ, _hD, _hδ, _hSingle, hPair⟩ :=
    physical_slices_share_the_same_scalar_hilbert_gap_and_green_pairing K n hnPos hn
  refine ⟨D, δ, hD, hδ, ?_⟩
  intro σ a U R Y W hσ ha hb hU hY curlRows conclusion
  have hDirect :
      (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, R i t q = σ * rot (a t) q i) →
      (∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, W t q = σ * div (a t) q) →
      conclusion := by
    intro hR hW
    obtain ⟨hz, hj, hgap, hjet, hvInt, hjInt, hrInt, hwInt, heInt, hgAll, hjAll, hRead⟩ :=
      hRows σ a U R Y W hσ ha hb hU hY hR hW
    let good := fun t : ℝ =>
      1 < t ∧
      MemLp (readZero (a t)) 2 μ ∧
      MemLp (readJet (a t)) 2 μ ∧
      (∀ i, ∀ᵐ q ∂μ, (σ • U i t : H) q = readZero (a t) q i) ∧
      (∀ i, ∀ᵐ q ∂μ, (σ • R i t : H) q = rot (a t) q i)
    have hGood : ∀ᵐ t ∂AxialLength, good t := by
      filter_upwards [hz, hj, hRead] with t ht ht' hr
      exact ⟨hr.1, ht, ht', hr.2.1, hr.2.2.1⟩
    have hBoth (t s : ℝ) (ht : good t) (hs : good s) :
        (∑ i, ⟪U i t, R i s⟫_ℝ) = (∑ i, ⟪U i s, R i t⟫_ℝ) ∧
        (∫ q, ⟪readZero (a t) q, rot (a s) q⟫_ℝ ∂μ) =
          (∑ i, ⟪U i t, R i s⟫_ℝ) ∧
        (∫ q, ⟪readZero (a t) q, rot (a s) q⟫_ℝ ∂μ) =
          (∫ q, ⟪readZero (a s) q, rot (a t) q⟫_ℝ ∂μ) ∧
        (∫ q, ‖readZero (a t) q - readZero (a s) q‖ ^ 2 ∂μ) =
          (∑ i, ‖U i t - U i s‖ ^ 2) ∧
        (∫ q, ‖rot (a t) q - rot (a s) q‖ ^ 2 ∂μ) =
          (∑ i, ‖R i t - R i s‖ ^ 2) ∧
        (∑ i, ⟪U i t, R i t⟫_ℝ) - (∑ i, ⟪U i s, R i s⟫_ℝ) =
          (∑ i, ⟪U i t - U i s, R i t + R i s⟫_ℝ) ∧
        (∑ i, ⟪U i t, R i t⟫_ℝ) - (∑ i, ⟪U i s, R i s⟫_ℝ) =
          (∑ i, ⟪U i t + U i s, R i t - R i s⟫_ℝ) := by
      obtain ⟨ht1, htz, htj, htu, htr⟩ := ht
      obtain ⟨hs1, hsz, hsj, hsu, hsr⟩ := hs
      obtain ⟨hCross, _hInt, _hInt', hLeft, hRight, hdu, hdr,
          hFirst, hSecond, _hPhysical⟩ :=
        hPair (a t) (a s) (ha t ht1) (ha s hs1) htz htj hsz hsj
          (hb t ht1) (hb s hs1)
          (fun i => σ • U i t) (fun i => σ • U i s)
          (fun i => σ • R i t) (fun i => σ • R i s)
          htu hsu htr hsr
      have hts := cancel_sign_pairing σ hσ (fun i => U i t) (fun i => R i s)
      have hst := cancel_sign_pairing σ hσ (fun i => U i s) (fun i => R i t)
      exact ⟨hts.symm.trans (hCross.trans hst), hLeft.trans hts,
        hLeft.trans (hCross.trans hRight.symm),
        hdu.trans (cancel_sign_distance σ hσ
          (fun i => U i t) (fun i => U i s)),
        hdr.trans (cancel_sign_distance σ hσ
          (fun i => R i t) (fun i => R i s)),
        cancel_sign_first_difference σ hσ
          (fun i => U i t) (fun i => U i s) (fun i => R i t) (fun i => R i s)
          hFirst,
        cancel_sign_second_difference σ hσ
          (fun i => U i t) (fun i => U i s) (fun i => R i t) (fun i => R i s)
          hSecond⟩
    exact ⟨hz, hj, hgap, hjet, hvInt, hjInt, hrInt, hwInt, heInt, hgAll, hjAll,
      ⟨good, hGood, fun t s ht hs => (hBoth t s ht hs).1⟩,
      ⟨good, hGood, fun t s ht hs => (hBoth t s ht hs).2⟩⟩
  refine ⟨hDirect, ?_⟩
  intro hR hW
  apply hDirect
  · intro i
    rw [hR i]
    exact signed_curl_components σ (fun t => readJet (a t)) Y hY i
  · rw [hW]
    exact signed_divergence_component σ (fun t => readJet (a t)) Y hY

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
    let H := Lp ℝ 2 μ
    let X := Lp H 2 AxialLength
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ (σ : ℝ) (a : ℝ → F) (U R : Fin 3 → X) (Y : Fin 3 × Fin 3 → X) (W : X),
        |σ| = 1 →
        (∀ t : ℝ, 1 < t → CovariantSobolev.SmoothTensor ℝ (T (a t))) →
        (∀ t : ℝ, 1 < t → ∃ A : ℝ, ∀ q : P, ‖readZero (a t) q‖ ≤ A) →
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, U i t q = σ * readZero (a t) q i) →
        (∀ ij, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, Y ij t q = σ * readJet (a t) q ij) →
        let curlRows := fun y : Fin 3 × Fin 3 → X =>
          (![y (1,2) - y (2,1), y (2,0) - y (0,2), y (0,1) - y (1,0)] : Fin 3 → X)
        let conclusion : Prop :=
          (∀ᵐ t ∂AxialLength, MemLp (readZero (a t)) 2 μ) ∧
          (∀ᵐ t ∂AxialLength, MemLp (readJet (a t)) 2 μ) ∧
          (∀ᵐ t ∂AxialLength,
            δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) ∧
          (∀ᵐ t ∂AxialLength,
            (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
              D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) ∧
          (Integrable (fun t => ∫ q, ‖readZero (a t) q‖ ^ 2 ∂μ) AxialLength ∧
            (∫ t, (∫ q, ‖readZero (a t) q‖ ^ 2 ∂μ) ∂AxialLength) = ∑ i, ‖U i‖ ^ 2) ∧
          (Integrable (fun t => ∫ q, ‖readJet (a t) q‖ ^ 2 ∂μ) AxialLength ∧
            (∫ t, (∫ q, ‖readJet (a t) q‖ ^ 2 ∂μ) ∂AxialLength) = ∑ ij, ‖Y ij‖ ^ 2) ∧
          (Integrable (fun t => ∫ q, ‖rot (a t) q‖ ^ 2 ∂μ) AxialLength ∧
            (∫ t, (∫ q, ‖rot (a t) q‖ ^ 2 ∂μ) ∂AxialLength) = ∑ i, ‖R i‖ ^ 2) ∧
          (Integrable (fun t => ∫ q, div (a t) q ^ 2 ∂μ) AxialLength ∧
            (∫ t, (∫ q, div (a t) q ^ 2 ∂μ) ∂AxialLength) = ‖W‖ ^ 2) ∧
          (Integrable (fun t => ∫ q, ‖rot (a t) q‖ ^ 2 + div (a t) q ^ 2 ∂μ) AxialLength ∧
            (∫ t, (∫ q, ‖rot (a t) q‖ ^ 2 + div (a t) q ^ 2 ∂μ) ∂AxialLength) =
              (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2) ∧
          δ * (∑ i, ‖U i‖ ^ 2) ≤ (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 ∧
          (∑ i, ‖U i‖ ^ 2) + (∑ ij, ‖Y ij‖ ^ 2) ≤
            D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2) ∧
          (∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
            ∀ t s, good t → good s →
              (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ) ∧
          ∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
            ∀ t s, good t → good s →
              (∫ q, ⟪readZero (a t) q, rot (a s) q⟫_ℝ ∂μ) =
                (∑ i, ⟪U i t, R i s⟫_ℝ) ∧
              (∫ q, ⟪readZero (a t) q, rot (a s) q⟫_ℝ ∂μ) =
                (∫ q, ⟪readZero (a s) q, rot (a t) q⟫_ℝ ∂μ) ∧
              (∫ q, ‖readZero (a t) q - readZero (a s) q‖ ^ 2 ∂μ) =
                (∑ i, ‖U i t - U i s‖ ^ 2) ∧
              (∫ q, ‖rot (a t) q - rot (a s) q‖ ^ 2 ∂μ) =
                (∑ i, ‖R i t - R i s‖ ^ 2) ∧
              (∑ i, ⟪U i t, R i t⟫_ℝ) - (∑ i, ⟪U i s, R i s⟫_ℝ) =
                (∑ i, ⟪U i t - U i s, R i t + R i s⟫_ℝ) ∧
              (∑ i, ⟪U i t, R i t⟫_ℝ) - (∑ i, ⟪U i s, R i s⟫_ℝ) =
                (∑ i, ⟪U i t + U i s, R i t - R i s⟫_ℝ)
        ((∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, R i t q = σ * rot (a t) q i) →
          (∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, W t q = σ * div (a t) q) → conclusion) ∧
        ((∀ i, R i = curlRows Y i) → W = -(∑ i : Fin 3, Y (i,i)) → conclusion) := signed_temporal_curl_rows_share_the_physical_green_pairing

end KnotHolonomy.ProofExecution20261113.OriginalSignedTemporalCurlRowsShareThePhysicalGreenPairing
