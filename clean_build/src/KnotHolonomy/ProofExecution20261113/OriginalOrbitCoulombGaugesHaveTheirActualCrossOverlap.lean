import KnotHolonomy.ProofExecution20261113.OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck
import KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeKeepsItsActualOrthogonalJets
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrbitCoulombGaugesHaveTheirActualCrossOverlap

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative overlapGaugeValue overlapRelativeW26)
open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck (orbitCoverOpen orbitCoverGauge)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets
  (rotatedMatrixFirst rotatedNativeForm rotatedNativeOrderedJet)

def LocalGaugeRowsOn (W : Set E4) (U : E4 → SU2)
    (P : Fin 4 → E4 → Matrix2) (A a : Fin 4 → E4 → V) : Prop :=
  let μ : Measure E4 := volume.restrict W
  MemLp (fun x => (U x : Matrix2)) ⊤ μ ∧
  (∀ i, MemLp (P i) 2 μ ∧ overlapWeakDerivative W (fun x => (U x : Matrix2)) (P i) i) ∧
  ∀ᵐ x ∂μ, ∀ i, P i x =
    (U x : Matrix2) * matrixRead (A i x) - matrixRead (a i x) * (U x : Matrix2)

def LocalNativeRowsOn (W : Set E4) (a : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) : Prop :=
  let μ : Measure E4 := volume.restrict W
  (∀ i, MemLp (a i) ⊤ μ) ∧
  ∀ j i, MemLp (J j i) 6 μ ∧
    overlapWeakDerivative W (fun x => matrixRead (a i x)) (fun x => matrixRead (J j i x)) j

def rotatedGauge (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2) (U : E4 → SU2) (x : E4) : SU2 :=
  τ * U (R x) * τ⁻¹

def ExpectedActualRotatedGaugeKeepsItsOwnL2GaugeRead : Prop :=
  ∀ (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2) (W : Set E4) (U : E4 → SU2)
    (P : Fin 4 → E4 → Matrix2) (A a : Fin 4 → E4 → V),
    IsOpen W → LocalGaugeRowsOn W U P A a →
    LocalGaugeRowsOn (R ⁻¹' W) (rotatedGauge R τ U) (rotatedMatrixFirst 0 R τ P)
      (rotatedNativeForm 0 R τ A) (rotatedNativeForm 0 R τ a)

def ExpectedActualRotatedGaugeKeepsItsOwnNativeL6Jet : Prop :=
  ∀ (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2) (W : Set E4) (a : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V),
    IsOpen W → W ⊆ Ball → LocalNativeRowsOn W a J →
    LocalNativeRowsOn (R ⁻¹' W) (rotatedNativeForm 0 R τ a)
      (rotatedNativeOrderedJet 0 R τ J)

def ExpectedActualSameDeckOrbitHasItsCommonNativeRelativeJetOnCrossOverlaps : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u)
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ)
    (W : I → Set E4) (U : ℕ → I → E4 → SU2)
    (P : ℕ → I → Fin 4 → E4 → Matrix2)
    (A : ℕ → Fin 4 → E4 → V) (a : ℕ → I → Fin 4 → E4 → V)
    (J : ℕ → I → Fin 4 → Fin 4 → E4 → V),
    let τ := actualFiniteDeckLift ν ell
    let L := fun i (x : E4) => c i + r i • x
    let L' := fun q : DeckGroup ν × I => fun x : E4 => O q.1 (c q.2) + r q.2 • x
    let W' := orbitCoverOpen O W
    let U' := fun n => orbitCoverGauge O τ (U n)
    let a' := fun n (q : DeckGroup ν × I) => rotatedNativeForm 0 (O q.1).symm (τ q.1) (a n q.2)
    let J' := fun n (q : DeckGroup ν × I) => rotatedNativeOrderedJet 0 (O q.1).symm (τ q.1) (J n q.2)
    let T := fun i j : DeckGroup ν × I => fun x : E4 =>
      (r j.2)⁻¹ • (L' i x - O j.1 (c j.2))
    let X := fun i j : DeckGroup ν × I => W' i ∩ T i j ⁻¹' W' j
    (∀ i, 0 < r i ∧ IsOpen (W i) ∧ W i ⊆ Ball) →
    (∀ n i, LocalGaugeRowsOn (W i) (U n i) (P n i)
      (fun k x => r i • A n k (L i x)) (a n i) ∧ LocalNativeRowsOn (W i) (a n i) (J n i)) →
    (∀ n (q : DeckGroup ν × I), ∀ᵐ x ∂((volume : Measure E4).restrict (W' q)), ∀ k,
      rotatedNativeForm 0 (O q.1).symm (τ q.1) (A n) k (L' q x) = A n k (L' q x)) →
    (∀ i j, IsOpen (X i j) ∧ L' i '' X i j = L' i '' W' i ∩ L' j '' W' j) ∧
    ∀ n i j,
      overlapRelativeW26 (X i j) (overlapGaugeValue (U' n i) (U' n j ∘ T i j)) (a' n i)
        (fun k x => (r i.2 / r j.2) • a' n j k (T i j x)) (J' n i)
        (fun l k x => (r i.2 / r j.2)^2 • J' n j l k (T i j x))

open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeRow)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets
open private inverse_test_support from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
open private isFiniteMeasure_restrict_of_subset_ball memLp_matrixRead from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
open private orthogonalAffineHomeomorph inverse_test_direction matrixConjugation
  weighted_weak second_is_weighted_first read_rotated_native_form read_rotated_native_jet from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeKeepsItsActualOrthogonalJets

local instance : ContinuousENorm Matrix2 := SeminormedAddGroup.toContinuousENorm

private theorem orthogonalAffine_zero (R : E4 ≃ₗᵢ[ℝ] E4) :
    actualOrthogonalAffine 0 R = (R : E4 → E4) := by
  funext x
  exact zero_add (R x)

private theorem rotated_gauge_matrix (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2) (U : E4 → SU2) :
    (fun x => (rotatedGauge R τ U x : Matrix2)) =
      rotatedMatrixValue 0 R τ (fun x => (U x : Matrix2)) := by
  funext x
  unfold rotatedMatrixValue
  rw [orthogonalAffine_zero]
  rfl

private theorem tested_integrable {ν : Measure E4} {f : E4 → Matrix2} {ψ : E4 → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p ν) (hψ : Continuous ψ)
    (h : Integrable (fun x => ‖ψ x • f x‖) ν) :
    Integrable (fun x => ψ x • f x) ν :=
  (integrable_norm_iff (hψ.aestronglyMeasurable.smul hf.aestronglyMeasurable)).mp h

private theorem transformed_weak_rows (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4)
    (τ : SU2) {W : Set E4} (hW : IsOpen W) {f : E4 → Matrix2}
    {P : Fin 4 → E4 → Matrix2} {p q : ℝ≥0∞} (hf : MemLp f p (volume.restrict W))
    (hP : ∀ i, MemLp (P i) q (volume.restrict W) ∧ overlapWeakDerivative W f (P i) i)
    (i : Fin 4) :
    overlapWeakDerivative (actualOrthogonalAffine t R ⁻¹' W)
      (rotatedMatrixValue t R τ f) (rotatedMatrixFirst t R τ P i) i := by
  intro φ hφ hφcs hφsupp
  let e := orthogonalAffineHomeomorph t R
  let ψ : E4 → ℝ := φ ∘ e.symm
  let ν : Measure E4 := volume.restrict W
  let ν' : Measure E4 := volume.restrict (actualOrthogonalAffine t R ⁻¹' W)
  let L := matrixConjugation τ
  let c : Fin 4 → ℝ := fun j => rotationEntry R j i
  obtain ⟨hEmbed, _, hMeasure, _⟩ :=
    the_actual_orthogonal_affine_keeps_its_own_restricted_volume t R W hW.measurableSet
  have hψ : ContDiff ℝ ∞ ψ := by
    change ContDiff ℝ ∞ (φ ∘ fun y => R.symm (y - t))
    exact hφ.comp (R.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const))
  have hψcs : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    rw [inverse_test_support e φ]
    exact hφcs.image e.continuous
  have hψsupp : tsupport ψ ⊆ W := by
    rw [inverse_test_support e φ]
    rintro y ⟨x, hx, rfl⟩
    exact hφsupp hx
  let left : Fin 4 → E4 → Matrix2 := fun j y => ψ y • P j y
  let right : Fin 4 → E4 → Matrix2 := fun j y => direction ψ j y • f y
  have hWeak (j : Fin 4) :
      Integrable (left j) ν ∧ Integrable (right j) ν ∧
      (∫ y, left j y ∂ν) = -(∫ y, right j y ∂ν) := by
    obtain ⟨hl, hr, heq⟩ := (hP j).2 ψ hψ hψcs hψsupp
    exact ⟨tested_integrable (hP j).1 hψ.continuous hl,
      tested_integrable hf ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) hr, heq⟩
  have hPull {g : E4 → Matrix2} (hg : Integrable g ν) :
      Integrable (fun x => L (g (e x))) ν' :=
    L.integrable_comp (hMeasure.integrable_comp_of_integrable hg)
  have hInt {g : E4 → Matrix2} (hg : Integrable g ν) :
      (∫ x, L (g (e x)) ∂ν') = L (∫ y, g y ∂ν) := by
    have hg' : Integrable (fun x => g (e x)) ν' :=
      hMeasure.integrable_comp_of_integrable hg
    calc
      _ = L (∫ x, g (e x) ∂ν') := L.integral_comp_comm hg'
      _ = _ := congrArg L (hMeasure.integral_comp hEmbed g)
  have hLeft (x : E4) :
      φ x • rotatedMatrixFirst t R τ P i x = ∑ j : Fin 4, c j • L (left j (e x)) := by
    change φ x • (∑ j : Fin 4, c j • L (P j (e x))) = _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hEval : ψ (e x) = φ x := congrArg φ (e.symm_apply_apply x)
    simp only [left, hEval, map_smul, smul_comm (φ x)]
  have hRight (x : E4) :
      direction φ i x • rotatedMatrixValue t R τ f x = ∑ j : Fin 4, c j • L (right j (e x)) := by
    change direction φ i x • L (f (e x)) = _
    rw [inverse_test_direction t R hφ i x, Finset.sum_smul]
    simp only [right, map_smul, smul_assoc, c, ψ, e]
  have hLeftInt (j : Fin 4) : Integrable (fun x => c j • L (left j (e x))) ν' :=
    (hPull (hWeak j).1).smul (c j)
  have hRightInt (j : Fin 4) : Integrable (fun x => c j • L (right j (e x))) ν' :=
    (hPull (hWeak j).2.1).smul (c j)
  simp only [hLeft, hRight]
  refine ⟨(integrable_finsetSum _ fun j _ => hLeftInt j).norm,
    (integrable_finsetSum _ fun j _ => hRightInt j).norm, ?_⟩
  rw [integral_finsetSum _ (fun j _ => hLeftInt j), integral_finsetSum _ (fun j _ => hRightInt j),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_smul, integral_smul, hInt (hWeak j).1, hInt (hWeak j).2.1, (hWeak j).2.2,
      map_neg, smul_neg]

private theorem transformed_value_memLp (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    {W : Set E4} (hW : MeasurableSet W) {f : E4 → Matrix2}
    {p : ℝ≥0∞} (hf : MemLp f p (volume.restrict W)) :
    MemLp (rotatedMatrixValue t R τ f) p (volume.restrict (actualOrthogonalAffine t R ⁻¹' W)) :=
  (matrixConjugation τ).comp_memLp'
    (hf.comp_measurePreserving
      (the_actual_orthogonal_affine_keeps_its_own_restricted_volume t R W hW).2.2.1)

private theorem weighted_memLp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ν : Measure E4} {f : Fin 4 → E4 → Y} {p : ℝ≥0∞}
    (c : Fin 4 → ℝ) (hf : ∀ i, MemLp (f i) p ν) :
    MemLp (fun x => ∑ i : Fin 4, c i • f i x) p ν :=
  memLp_finsetSum (f := fun i x => c i • f i x) Finset.univ fun i _ =>
    (hf i).const_smul (c i)

theorem the_actual_rotated_gauge_keeps_its_own_l2_gauge_read :
    ExpectedActualRotatedGaugeKeepsItsOwnL2GaugeRead := by
  intro R τ W U P A a hW hRows
  obtain ⟨hU, hP, hRead⟩ := hRows
  let D := actualOrthogonalAffine 0 R
  let μ' : Measure E4 := volume.restrict (D ⁻¹' W)
  let f : E4 → Matrix2 := fun x => (U x : Matrix2)
  have hValue : MemLp (rotatedMatrixValue 0 R τ f) ⊤ μ' :=
    transformed_value_memLp 0 R τ hW.measurableSet hU
  have hFirst (i : Fin 4) : MemLp (rotatedMatrixFirst 0 R τ P i) 2 μ' ∧
      overlapWeakDerivative (D ⁻¹' W) (rotatedMatrixValue 0 R τ f)
        (rotatedMatrixFirst 0 R τ P i) i :=
    ⟨weighted_memLp (Y := Matrix2) (fun j => rotationEntry R j i)
      (fun j => transformed_value_memLp 0 R τ hW.measurableSet (hP j).1),
      transformed_weak_rows 0 R τ hW hU hP i⟩
  have hMeasure : MeasurePreserving D μ' (volume.restrict W) :=
    (the_actual_orthogonal_affine_keeps_its_own_restricted_volume 0 R W hW.measurableSet).2.2.1
  let G := overlapRelativeRow f a A
  have hRead' : ∀ᵐ x ∂μ', ∀ i, P i (D x) = G i (D x) :=
    hMeasure.quasiMeasurePreserving.ae
      (show ∀ᵐ x ∂volume.restrict W, ∀ i, P i x = G i x from hRead)
  have hRowEq : ∀ᵐ x ∂μ', ∀ i, rotatedMatrixFirst 0 R τ P i x =
      overlapRelativeRow (rotatedMatrixValue 0 R τ f)
        (rotatedNativeForm 0 R τ a) (rotatedNativeForm 0 R τ A) i x := by
    filter_upwards [hRead'] with x hx i
    calc
      _ = rotatedMatrixFirst 0 R τ G i x := by
        simp only [rotatedMatrixFirst, rotatedMatrixValue, show actualOrthogonalAffine 0 R = D from rfl, hx]
      _ = _ := ((the_actual_rotated_relative_rows_keep_their_two_ordered_physical_formulas
        0 R τ f a A (fun _ _ _ => 0) (fun _ _ _ => 0)).1 i x).symm
  rw [LocalGaugeRowsOn, rotated_gauge_matrix R τ U]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [μ', D, orthogonalAffine_zero] using hValue
  · simpa only [μ', D, orthogonalAffine_zero] using hFirst
  · have hGaugeAt (x : E4) : (rotatedGauge R τ U x : Matrix2) =
        rotatedMatrixValue 0 R τ f x := congrFun (rotated_gauge_matrix R τ U) x
    simpa only [μ', D, orthogonalAffine_zero, overlapRelativeRow, ← hGaugeAt] using hRowEq

theorem the_actual_rotated_gauge_keeps_its_own_native_l6_jet :
    ExpectedActualRotatedGaugeKeepsItsOwnNativeL6Jet := by
  intro R τ W a J hW hBall hRows
  obtain ⟨ha, hJ⟩ := hRows
  let D := actualOrthogonalAffine 0 R
  let μ : Measure E4 := volume.restrict W
  let μ' : Measure E4 := volume.restrict (D ⁻¹' W)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict_of_subset_ball hBall
  let C : V →L[ℝ] V := (actualAd τ).toContinuousLinearEquiv.toContinuousLinearMap
  have hMeasure : MeasurePreserving D μ' μ :=
    (the_actual_orthogonal_affine_keeps_its_own_restricted_volume 0 R W hW.measurableSet).2.2.1
  have hNative {p : ℝ≥0∞} {f : E4 → V} (hf : MemLp f p μ) :
      MemLp (fun x => actualAd τ (f (D x))) p μ' :=
    C.comp_memLp' (hf.comp_measurePreserving hMeasure)
  have hTop (i : Fin 4) : MemLp (rotatedNativeForm 0 R τ a i) ⊤ μ' :=
    memLp_finsetSum (f := fun b x => rotationEntry R b i • actualAd τ (a b (D x)))
      Finset.univ fun b _ =>
      (hNative (ha b)).const_smul (rotationEntry R b i)
  have hJet (j i : Fin 4) : MemLp (rotatedNativeOrderedJet 0 R τ J j i) 6 μ' :=
    memLp_finsetSum (f := fun k x => ∑ b : Fin 4,
      (rotationEntry R k j * rotationEntry R b i) • actualAd τ (J k b (D x)))
      Finset.univ fun k _ =>
    memLp_finsetSum (f := fun b x =>
      (rotationEntry R k j * rotationEntry R b i) • actualAd τ (J k b (D x)))
      Finset.univ fun b _ =>
      (hNative (hJ k b).1).const_smul (rotationEntry R k j * rotationEntry R b i)
  have hMatrix (b : Fin 4) :=
    (the_actual_orthogonal_gauge_read_keeps_the_same_first_weak_rows
      0 R τ W (fun x => matrixRead (a b x)) (fun k x => matrixRead (J k b x)) hW
      ((memLp_matrixRead (ha b)).mono_exponent le_top)
      (fun k => ⟨memLp_matrixRead (hJ k b).1, (hJ k b).2⟩)).2
  have hWeak (j i : Fin 4) :
      overlapWeakDerivative (D ⁻¹' W)
        (fun x => matrixRead (rotatedNativeForm 0 R τ a i x))
        (fun x => matrixRead (rotatedNativeOrderedJet 0 R τ J j i x)) j := by
    have hReadA := funext (read_rotated_native_form 0 R τ a i)
    have hReadJ := funext (read_rotated_native_jet 0 R τ J j i)
    rw [hReadA, hReadJ, second_is_weighted_first]
    exact weighted_weak (fun b => rotationEntry R b i)
      (fun b => (hMatrix b).1) (fun b => ((hMatrix b).2 j).1)
      (fun b => ((hMatrix b).2 j).2)
  refine ⟨?_, fun j i => ⟨?_, ?_⟩⟩
  · simpa only [μ', D, orthogonalAffine_zero] using hTop
  · simpa only [μ', D, orthogonalAffine_zero] using hJet j i
  · simpa only [D, orthogonalAffine_zero] using hWeak j i

open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_domains_transport_their_same_open_sets
    the_same_actual_different_coulomb_charts_return_their_common_native_relative_w26)
open private overlapWeakDerivative_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

private theorem rotated_normalized_source (O : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (c : E4) (r : ℝ) (A : Fin 4 → E4 → V) :
    rotatedNativeForm 0 O.symm τ (fun k x => r • A k (c + r • x)) =
      fun k x => r • rotatedNativeForm 0 O.symm τ A k (O c + r • x) := by
  funext k x
  have hPoint : c + r • O.symm x = O.symm (O c + r • x) := by
    rw [O.symm.map_add, O.symm.map_smul, O.symm_apply_apply]
  simp only [rotatedNativeForm, actualOrthogonalAffine, zero_add, hPoint, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => smul_comm (rotationEntry O.symm b k) r _

theorem the_same_actual_deck_orbit_has_its_common_native_relative_jet_on_cross_overlaps :
    ExpectedActualSameDeckOrbitHasItsCommonNativeRelativeJetOnCrossOverlaps.{u} := by
  intro ν ell hν I O c r W U P A a J τ L L' W' U' a' J' T X hW hRows hEquiv
  let P' := fun n (q : DeckGroup ν × I) =>
    rotatedMatrixFirst 0 (O q.1).symm (τ q.1) (P n q.2)
  have hWindow (q : DeckGroup ν × I) : W' q = (O q.1).symm ⁻¹' W q.2 := by
    change O q.1 '' W q.2 = _
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (O q.1).symm (O q.1 y) ∈ W q.2
      rwa [LinearIsometryEquiv.symm_apply_apply]
    · intro hx
      exact ⟨(O q.1).symm x, hx, (O q.1).apply_symm_apply x⟩
  have hOpen (q : DeckGroup ν × I) : IsOpen (W' q) := by
    rw [hWindow]
    exact (hW q.2).2.1.preimage (O q.1).symm.continuous
  have hBall (q : DeckGroup ν × I) : W' q ⊆ Ball := by
    intro x hx
    rw [hWindow] at hx
    have hInside : (O q.1).symm x ∈ Ball := (hW q.2).2.2 hx
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hInside
  have hGauge' (n : ℕ) (q : DeckGroup ν × I) :
      LocalGaugeRowsOn (W' q) (U' n q) (P' n q)
        (fun k x => r q.2 • A n k (L' q x)) (a' n q) := by
    let old := fun k (x : E4) => r q.2 • A n k (L q.2 x)
    let rot := rotatedNativeForm 0 (O q.1).symm (τ q.1) old
    have hOld : LocalGaugeRowsOn (W q.2) (U n q.2) (P n q.2) old (a n q.2) :=
      (hRows n q.2).1
    have hRot : LocalGaugeRowsOn (W' q) (U' n q) (P' n q) rot (a' n q) := by
      rw [hWindow]
      exact the_actual_rotated_gauge_keeps_its_own_l2_gauge_read
        (O q.1).symm (τ q.1) (W q.2) (U n q.2) (P n q.2) old (a n q.2)
        (hW q.2).2.1 hOld
    have hNormalize : rot =
        fun k x => r q.2 • rotatedNativeForm 0 (O q.1).symm (τ q.1) (A n) k (L' q x) :=
      rotated_normalized_source (O q.1) (τ q.1) (c q.2) (r q.2) (A n)
    obtain ⟨hU, hP, hRead⟩ := hRot
    rw [hNormalize] at hRead
    refine ⟨hU, hP, ?_⟩
    filter_upwards [hRead, hEquiv n q] with x hRow hSame k
    simpa only [hSame k] using hRow k
  have hNative' (n : ℕ) (q : DeckGroup ν × I) :
      LocalNativeRowsOn (W' q) (a' n q) (J' n q) := by
    rw [hWindow]
    exact the_actual_rotated_gauge_keeps_its_own_native_l6_jet
      (O q.1).symm (τ q.1) (W q.2) (a n q.2) (J n q.2)
      (hW q.2).2.1 (hW q.2).2.2 (hRows n q.2).2
  have hDomains (i j : DeckGroup ν × I) :
      IsOpen (X i j) ∧ T i j '' X i j ⊆ W' j ∧
        L' i '' X i j = L' i '' W' i ∩ L' j '' W' j := by
    have h := the_actual_affine_overlap_domains_transport_their_same_open_sets
      (O i.1 (c i.2)) (O j.1 (c j.2)) (r i.2) (r j.2) (W' i) (W' j)
      (hW i.2).1 (hW j.2).1 (hOpen i) (hOpen j)
    exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  have hLocal (n : ℕ) (q : DeckGroup ν × I) (S : Set E4) (hS : S ⊆ W' q) :
      LocalGaugeRowsOn S (U' n q) (P' n q)
        (fun k x => r q.2 • A n k (L' q x)) (a' n q) ∧
      LocalNativeRowsOn S (a' n q) (J' n q) := by
    obtain ⟨hU, hP, hRead⟩ := hGauge' n q
    obtain ⟨ha, hJ⟩ := hNative' n q
    have hMeasure : (volume : Measure E4).restrict S ≤ volume.restrict (W' q) :=
      Measure.restrict_mono hS le_rfl
    exact ⟨⟨hU.mono_measure hMeasure,
      fun k => ⟨(hP k).1.mono_measure hMeasure, overlapWeakDerivative_restrict hS (hP k).2⟩,
      (ae_mono hMeasure) hRead⟩,
      fun k => (ha k).mono_measure hMeasure,
      fun l k => ⟨(hJ l k).1.mono_measure hMeasure, overlapWeakDerivative_restrict hS (hJ l k).2⟩⟩
  refine ⟨fun i j => ⟨(hDomains i j).1, (hDomains i j).2.2⟩, ?_⟩
  intro n i j
  have hLeft : X i j ⊆ W' i := inter_subset_left
  have hRight := (hDomains i j).2.1
  obtain ⟨⟨hUi, hPi, hReadI⟩, haI, hJI⟩ := hLocal n i (X i j) hLeft
  obtain ⟨⟨hUj, hPj, hReadJ⟩, haJ, hJJ⟩ := hLocal n j (T i j '' X i j) hRight
  exact the_same_actual_different_coulomb_charts_return_their_common_native_relative_w26
    (O i.1 (c i.2)) (O j.1 (c j.2)) (r i.2) (r j.2) (X i j) (U' n i) (U' n j)
    (A n) (a' n i) (a' n j) (P' n i) (P' n j) (J' n i) (J' n j)
    (hW i.2).1 (hW j.2).1 (hDomains i j).1 (hLeft.trans (hBall i)) (hRight.trans (hBall j))
    hUi hUj hPi hPj hReadI hReadJ (fun k => ⟨haI k, haJ k⟩)
    (fun l k => ⟨(hJI l k).1, (hJJ l k).1, (hJI l k).2, (hJJ l k).2⟩)

end KnotHolonomy.ProofExecution20261113.OriginalOrbitCoulombGaugesHaveTheirActualCrossOverlap
