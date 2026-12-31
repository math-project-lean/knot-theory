import KnotHolonomy.ProofExecution20261113.OriginalEndPhysicalSlicesShareTheSameScalarHilbertGapAndGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalTheScalarProductReadGivesEveryOpenTimeSlice
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedTemporalRowsInheritThePhysicalScalarGapAndJetBound

private theorem sign_product
    (σ : ℝ) (hσ : |σ| = 1) : σ * σ = 1 := by
  calc
    σ * σ = σ ^ 2 := (sq σ).symm
    _ = |σ| ^ 2 := (sq_abs σ).symm
    _ = 1 := by rw [hσ, one_pow]

private theorem unsigned_scalar
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (σ : ℝ) (hσ : |σ| = 1)
    (u : Lp ℝ 2 μ) (f : P → ℝ)
    (hu : ∀ᵐ q ∂μ, u q = σ * f q) :
    ∀ᵐ q ∂μ, (σ • u : Lp ℝ 2 μ) q = f q := by
  filter_upwards [Lp.coeFn_smul σ u, hu] with q he hq
  change (σ • u : Lp ℝ 2 μ) q = σ * u q at he
  rw [he, hq, ← mul_assoc, sign_product σ hσ, one_mul]

private theorem unsigned_coordinates
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {ι : Type*} [Fintype ι]
    (σ : ℝ) (hσ : |σ| = 1)
    (u : ι → Lp ℝ 2 μ) (f : P → EuclideanSpace ℝ ι)
    (hu : ∀ i, ∀ᵐ q ∂μ, u i q = σ * f q i) :
    MemLp f 2 μ ∧
    ∀ i, ∀ᵐ q ∂μ, (σ • u i : Lp ℝ 2 μ) q = f q i := by
  have hRead : ∀ i, ∀ᵐ q ∂μ, (σ • u i : Lp ℝ 2 μ) q = f q i :=
    fun i => unsigned_scalar σ hσ (u i) (fun q => f q i) (hu i)
  refine ⟨memLp_piLp_iff.mpr ?_, hRead⟩
  intro i
  exact MemLp.ae_eq (f := ⇑(σ • u i : Lp ℝ 2 μ)) (hRead i) (Lp.memLp _)

private theorem simultaneous_unsigned_coordinates
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {ι : Type*} [Fintype ι]
    (σ : ℝ) (hσ : |σ| = 1)
    (u : ι → Lp (Lp ℝ 2 μ) 2 AxialLength)
    (f : ℝ → P → EuclideanSpace ℝ ι)
    (hu : ∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, u i t q = σ * f t q i) :
    ∀ᵐ t ∂AxialLength,
      MemLp (f t) 2 μ ∧
      ∀ i, ∀ᵐ q ∂μ, (σ • u i t : Lp ℝ 2 μ) q = f t q i := by
  have hAll :
      ∀ᵐ t ∂AxialLength, ∀ i, ∀ᵐ q ∂μ, u i t q = σ * f t q i :=
    ae_all_iff.mpr hu
  filter_upwards [hAll] with t ht
  exact unsigned_coordinates σ hσ (fun i => u i t) (f t) ht

private theorem unsigned_norm_sq
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (σ : ℝ) (hσ : |σ| = 1) (u : H) :
    ‖σ • u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]

private theorem unsigned_sum_sq
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} [Fintype ι]
    (σ : ℝ) (hσ : |σ| = 1) (u : ι → H) :
    (∑ i, ‖σ • u i‖ ^ 2) = ∑ i, ‖u i‖ ^ 2 := by
  exact Finset.sum_congr rfl fun i _ => unsigned_norm_sq σ hσ (u i)

private theorem transfer_signed_energies
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (σ : ℝ) (hσ : |σ| = 1) (D δ : ℝ)
    (u r : Fin 3 → H) (y : Fin 3 × Fin 3 → H) (w : H)
    (z j c d E : ℝ)
    (hz : z = ∑ i, ‖σ • u i‖ ^ 2)
    (hj : j = ∑ ij, ‖σ • y ij‖ ^ 2)
    (hc : c = ∑ i, ‖σ • r i‖ ^ 2)
    (hd : d = ‖σ • w‖ ^ 2)
    (he : E = (∑ i, ‖σ • r i‖ ^ 2) + d)
    (hgap : δ * z ≤ E)
    (hjet : z + j ≤ D ^ 2 * E) :
    δ * (∑ i, ‖u i‖ ^ 2) ≤ (∑ i, ‖r i‖ ^ 2) + ‖w‖ ^ 2 ∧
    (∑ i, ‖u i‖ ^ 2) + (∑ ij, ‖y ij‖ ^ 2) ≤
      D ^ 2 * ((∑ i, ‖r i‖ ^ 2) + ‖w‖ ^ 2) ∧
    z = (∑ i, ‖u i‖ ^ 2) ∧
    j = (∑ ij, ‖y ij‖ ^ 2) ∧
    c = (∑ i, ‖r i‖ ^ 2) ∧
    d = ‖w‖ ^ 2 ∧
    E = (∑ i, ‖r i‖ ^ 2) + ‖w‖ ^ 2 := by
  have hz' := hz.trans (unsigned_sum_sq σ hσ u)
  have hj' := hj.trans (unsigned_sum_sq σ hσ y)
  have hc' := hc.trans (unsigned_sum_sq σ hσ r)
  have hd' := hd.trans (unsigned_norm_sq σ hσ w)
  have he' : E = (∑ i, ‖r i‖ ^ 2) + ‖w‖ ^ 2 :=
    he.trans (congrArg₂ (fun x y : ℝ => x + y) (unsigned_sum_sq σ hσ r) hd')
  rw [hz', he'] at hgap
  rw [hz', hj', he'] at hjet
  exact ⟨hgap, hjet, hz', hj', hc', hd', he'⟩

private theorem integrate_row_square
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : Lp H 2 AxialLength) :
    (∫ t, ‖u t‖ ^ 2 ∂AxialLength) = ‖u‖ ^ 2 := by
  calc
    _ = ∫ t, ⟪u t, u t⟫_ℝ ∂AxialLength := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => (real_inner_self_eq_norm_sq (u t)).symm
    _ = ⟪u, u⟫_ℝ := (L2.inner_def _ _).symm
    _ = _ := real_inner_self_eq_norm_sq u

private theorem integrate_actual_rows
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι]
    (u : ι → Lp H 2 AxialLength)
    (z : ℝ → ℝ)
    (hz : ∀ᵐ t ∂AxialLength, z t = ∑ i, ‖u i t‖ ^ 2) :
    Integrable z AxialLength ∧
    (∫ t, z t ∂AxialLength) = ∑ i, ‖u i‖ ^ 2 := by
  have hInt (i : ι) : Integrable (fun t => ‖u i t‖ ^ 2) AxialLength :=
    (Lp.memLp (u i)).norm.integrable_sq
  have he : z =ᵐ[AxialLength] fun t => ∑ i, ‖u i t‖ ^ 2 := hz
  constructor
  · have hs : Integrable (fun t => ∑ i, ‖u i t‖ ^ 2) AxialLength :=
      integrable_finsetSum _ fun i _ => hInt i
    exact hs.congr he.symm
  · calc
      _ = ∫ t, ∑ i, ‖u i t‖ ^ 2 ∂AxialLength := integral_congr_ae he
      _ = ∑ i, ∫ t, ‖u i t‖ ^ 2 ∂AxialLength :=
        integral_finsetSum _ fun i _ => hInt i
      _ = _ := Finset.sum_congr rfl fun i _ => integrate_row_square (u i)

private theorem integrate_actual_divergence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : Lp H 2 AxialLength) (d : ℝ → ℝ)
    (hd : ∀ᵐ t ∂AxialLength, d t = ‖w t‖ ^ 2) :
    Integrable d AxialLength ∧
    (∫ t, d t ∂AxialLength) = ‖w‖ ^ 2 := by
  have hw : Integrable (fun t => ‖w t‖ ^ 2) AxialLength :=
    (Lp.memLp w).norm.integrable_sq
  have hEq : d =ᵐ[AxialLength] fun t => ‖w t‖ ^ 2 := hd
  exact ⟨hw.congr hEq.symm, (integral_congr_ae hEq).trans (integrate_row_square w)⟩

private theorem integrate_curl_div
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : Fin 3 → Lp H 2 AxialLength) (w : Lp H 2 AxialLength)
    (E : ℝ → ℝ)
    (he : ∀ᵐ t ∂AxialLength, E t = (∑ i, ‖r i t‖ ^ 2) + ‖w t‖ ^ 2) :
    Integrable E AxialLength ∧
    (∫ t, E t ∂AxialLength) = (∑ i, ‖r i‖ ^ 2) + ‖w‖ ^ 2 := by
  have hr := integrate_actual_rows r (fun t => ∑ i, ‖r i t‖ ^ 2)
    (Eventually.of_forall fun _ => rfl)
  have hw : Integrable (fun t => ‖w t‖ ^ 2) AxialLength :=
    (Lp.memLp w).norm.integrable_sq
  have hEq : E =ᵐ[AxialLength] fun t => (∑ i, ‖r i t‖ ^ 2) + ‖w t‖ ^ 2 := he
  refine ⟨(hr.1.add hw).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, integral_add hr.1 hw, hr.2, integrate_row_square w]

private theorem integrate_gap_and_jet
    (D δ : ℝ) (z j E : ℝ → ℝ)
    (hz : Integrable z AxialLength)
    (hj : Integrable j AxialLength)
    (he : Integrable E AxialLength)
    (h : ∀ᵐ t ∂AxialLength, δ * z t ≤ E t ∧ z t + j t ≤ D ^ 2 * E t) :
    δ * (∫ t, z t ∂AxialLength) ≤ (∫ t, E t ∂AxialLength) ∧
    (∫ t, z t ∂AxialLength) + (∫ t, j t ∂AxialLength) ≤
      D ^ 2 * (∫ t, E t ∂AxialLength) := by
  constructor
  · rw [← integral_const_mul]
    exact integral_mono_ae (hz.const_mul δ) he (h.mono fun _ ht => ht.1)
  · rw [← integral_add hz hj, ← integral_const_mul]
    exact integral_mono_ae (hz.add hj) (he.const_mul (D ^ 2)) (h.mono fun _ ht => ht.2)

theorem signed_temporal_rows_inherit_the_physical_scalar_gap_and_jet_bound :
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
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, R i t q = σ * rot (a t) q i) →
        (∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, W t q = σ * div (a t) q) →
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
        ∀ᵐ t ∂AxialLength,
          1 < t ∧
          (∀ i, ∀ᵐ q ∂μ, (σ • U i t : H) q = readZero (a t) q i) ∧
          (∀ i, ∀ᵐ q ∂μ, (σ • R i t : H) q = rot (a t) q i) ∧
          (∫ q, ‖readZero (a t) q‖ ^ 2 ∂μ) = (∑ i, ‖U i t‖ ^ 2) ∧
          (∫ q, ‖readJet (a t) q‖ ^ 2 ∂μ) = (∑ ij, ‖Y ij t‖ ^ 2) ∧
          (∫ q, ‖rot (a t) q‖ ^ 2 ∂μ) = (∑ i, ‖R i t‖ ^ 2) ∧
          (∫ q, div (a t) q ^ 2 ∂μ) = ‖W t‖ ^ 2 ∧
          (∫ q, ‖rot (a t) q‖ ^ 2 + div (a t) q ^ 2 ∂μ) =
            (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 := by
  intro K n hnPos hn P μ g e Dref L V F T readZero readJet rot div H X
  obtain ⟨D, δ, hD, hδ, hSingle, _hPair⟩ :=
    physical_slices_share_the_same_scalar_hilbert_gap_and_green_pairing K n hnPos hn
  refine ⟨D, δ, hD, hδ, ?_⟩
  intro σ a U R Y W hσ ha hb hU hY hR hW
  have hZero := simultaneous_unsigned_coordinates σ hσ U
    (fun t => readZero (a t)) hU
  have hJet := simultaneous_unsigned_coordinates σ hσ Y
    (fun t => readJet (a t)) hY
  have hCurl := simultaneous_unsigned_coordinates σ hσ R
    (fun t => rot (a t)) hR
  have hDiv : ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, (σ • W t : H) q = div (a t) q := by
    filter_upwards [hW] with t ht
    exact unsigned_scalar σ hσ (W t) (div (a t)) ht
  have hTime : ∀ᵐ t ∂AxialLength, 1 < t := ae_restrict_mem measurableSet_Ioi
  have hAll : ∀ᵐ t ∂AxialLength,
      δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 ∧
      (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
        D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) ∧
      (∫ q, ‖readZero (a t) q‖ ^ 2 ∂μ) = (∑ i, ‖U i t‖ ^ 2) ∧
      (∫ q, ‖readJet (a t) q‖ ^ 2 ∂μ) = (∑ ij, ‖Y ij t‖ ^ 2) ∧
      (∫ q, ‖rot (a t) q‖ ^ 2 ∂μ) = (∑ i, ‖R i t‖ ^ 2) ∧
      (∫ q, div (a t) q ^ 2 ∂μ) = ‖W t‖ ^ 2 ∧
      (∫ q, ‖rot (a t) q‖ ^ 2 + div (a t) q ^ 2 ∂μ) =
        (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 := by
    filter_upwards [hTime, hZero, hJet, hCurl, hDiv] with t ht hz hj hc hd
    obtain ⟨_hrot, _hdiv, _hz, _hc, _hj, hgap, hjet, _hint, _hsplit,
        _hv, _hdj, _hvle, _hjle, _hcle, hRead⟩ :=
      hSingle (a t) (ha t ht) hz.1 hj.1 (hb t ht)
    obtain ⟨hv, hr, he, _hg, _hb, hFull⟩ :=
      hRead (fun i => σ • U i t) (fun i => σ • R i t) hz.2 hc.2
    obtain ⟨hy, hw, _hg', _hb'⟩ :=
      hFull (fun ij => σ • Y ij t) (σ • W t) hj.2 hd
    exact transfer_signed_energies σ hσ D δ
      (fun i => U i t) (fun i => R i t) (fun ij => Y ij t) (W t)
      (∫ q, ‖readZero (a t) q‖ ^ 2 ∂μ)
      (∫ q, ‖readJet (a t) q‖ ^ 2 ∂μ)
      (∫ q, ‖rot (a t) q‖ ^ 2 ∂μ)
      (∫ q, div (a t) q ^ 2 ∂μ)
      (∫ q, ‖rot (a t) q‖ ^ 2 + div (a t) q ^ 2 ∂μ)
      hv hy hr hw he hgap hjet
  have hValueIntegral := integrate_actual_rows U
    (fun t => ∫ q, ‖readZero (a t) q‖ ^ 2 ∂μ)
    (hAll.mono fun _ h => h.2.2.1)
  have hJetIntegral := integrate_actual_rows Y
    (fun t => ∫ q, ‖readJet (a t) q‖ ^ 2 ∂μ)
    (hAll.mono fun _ h => h.2.2.2.1)
  have hCurlIntegral := integrate_actual_rows R
    (fun t => ∫ q, ‖rot (a t) q‖ ^ 2 ∂μ)
    (hAll.mono fun _ h => h.2.2.2.2.1)
  have hDivIntegral := integrate_actual_divergence W
    (fun t => ∫ q, div (a t) q ^ 2 ∂μ)
    (hAll.mono fun _ h => h.2.2.2.2.2.1)
  have hEnergyIntegral := integrate_curl_div R W
    (fun t => ∫ q, ‖rot (a t) q‖ ^ 2 + div (a t) q ^ 2 ∂μ)
    (hAll.mono fun _ h => h.2.2.2.2.2.2)
  have hGlobal := integrate_gap_and_jet D δ
    (fun t => ∫ q, ‖readZero (a t) q‖ ^ 2 ∂μ)
    (fun t => ∫ q, ‖readJet (a t) q‖ ^ 2 ∂μ)
    (fun t => ∫ q, ‖rot (a t) q‖ ^ 2 + div (a t) q ^ 2 ∂μ)
    hValueIntegral.1 hJetIntegral.1 hEnergyIntegral.1 (by
      filter_upwards [hAll] with t ht
      obtain ⟨hg, hj, hz, hy, _hr, _hw, he⟩ := ht
      rw [hz, hy, he]
      exact ⟨hg, hj⟩)
  rw [hValueIntegral.2, hJetIntegral.2, hEnergyIntegral.2] at hGlobal
  refine ⟨hZero.mono fun _ h => h.1, hJet.mono fun _ h => h.1,
    hAll.mono fun _ h => h.1, hAll.mono fun _ h => h.2.1,
    hValueIntegral, hJetIntegral, hCurlIntegral, hDivIntegral,
    hEnergyIntegral, hGlobal.1, hGlobal.2, ?_⟩
  filter_upwards [hTime, hZero, hCurl, hAll] with t ht hz hc h
  exact ⟨ht, hz.2, hc.2, h.2.2⟩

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
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, R i t q = σ * rot (a t) q i) →
        (∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, W t q = σ * div (a t) q) →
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
        ∀ᵐ t ∂AxialLength,
          1 < t ∧
          (∀ i, ∀ᵐ q ∂μ, (σ • U i t : H) q = readZero (a t) q i) ∧
          (∀ i, ∀ᵐ q ∂μ, (σ • R i t : H) q = rot (a t) q i) ∧
          (∫ q, ‖readZero (a t) q‖ ^ 2 ∂μ) = (∑ i, ‖U i t‖ ^ 2) ∧
          (∫ q, ‖readJet (a t) q‖ ^ 2 ∂μ) = (∑ ij, ‖Y ij t‖ ^ 2) ∧
          (∫ q, ‖rot (a t) q‖ ^ 2 ∂μ) = (∑ i, ‖R i t‖ ^ 2) ∧
          (∫ q, div (a t) q ^ 2 ∂μ) = ‖W t‖ ^ 2 ∧
          (∫ q, ‖rot (a t) q‖ ^ 2 + div (a t) q ^ 2 ∂μ) =
            (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 := signed_temporal_rows_inherit_the_physical_scalar_gap_and_jet_bound

end KnotHolonomy.ProofExecution20261113.OriginalSignedTemporalRowsInheritThePhysicalScalarGapAndJetBound
