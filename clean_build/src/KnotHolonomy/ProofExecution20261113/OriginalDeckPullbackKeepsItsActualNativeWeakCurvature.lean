import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

noncomputable section
open Set MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalDeckPullbackKeepsItsActualNativeWeakCurvature

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)

def ExpectedActualAffineOrthogonalPullbackKeepsTheSamePhysicalWeakRows : Prop :=
  ∀ (R : E4 ≃ₗᵢ[ℝ] E4) (C : V →L[ℝ] V) (x₀ : E4) (K O U : Set E4)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V),
    let D := fun x : E4 => x₀ + R (x - x₀)
    let W := U ∩ D ⁻¹' U
    let Oij := fun i j : Fin 4 =>
      inner ℝ (S4StereographicMetric.basis i) (R (S4StereographicMetric.basis j))
    let Ap := fun (i : Fin 4) (x : E4) =>
      ∑ q : Fin 4, Oij q i • C (A q (D x))
    let Jp := fun (j i : Fin 4) (x : E4) =>
      ∑ p : Fin 4, ∑ q : Fin 4, (Oij p j * Oij q i) • C (J p q (D x))
    IsCompact K → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K →
    OriginalNativeAffineWeakRows K O A J →
    OriginalNativeAffineWeakRows W W A J ∧ OriginalNativeAffineWeakRows W W Ap Jp

def ExpectedActualNativeZeroSlotDeckEquivarianceDeterminesItsActualCurvature : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (x₀ : E4) (K O U : Set E4)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V) (h : ℤ),
    let D := fun x : E4 => x₀ + integerDeck ν h (x - x₀)
    let W := U ∩ D ⁻¹' U
    let μW : Measure E4 := volume.restrict W
    let Oij : Matrix (Fin 4) (Fin 4) ℝ := integerRotationEntry ν h
    let F := fun x => curvatureRow (fun i => A i x) (fun i j => J i j x)
    IsCompact K → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K →
    OriginalNativeAffineWeakRows K O A J →
    (∀ i, A i =ᵐ[(volume : Measure E4).restrict U] fun x =>
      ∑ q : Fin 4, Oij q i • actualAd (integerLift ν ell h)⁻¹ (A q (D x))) →
    (∀ᵐ x ∂μW, ∀ j i, J j i x =
      ∑ p : Fin 4, ∑ q : Fin 4,
        (Oij p j * Oij q i) • actualAd (integerLift ν ell h)⁻¹ (J p q (D x))) ∧
    (∀ᵐ x ∂μW, ∀ i j, F x i j =
      ∑ p : Fin 4, ∑ q : Fin 4,
        (Oij p i * Oij q j) • actualAd (integerLift ν ell h)⁻¹ (F (D x) p q))

set_option Elab.async false
set_option maxRecDepth 8192

open Filter
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open private basis_rotation from
  KnotHolonomy.ProofExecution20261113.OriginalOrthogonalPullbackKeepsItsActualWeakJets
open private compact_test_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
open private matrix_inverse_left from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

private def centeredHomeomorph (R : E4 ≃ₗᵢ[ℝ] E4) (x₀ : E4) : E4 ≃ₜ E4 where
  toFun x := x₀ + R (x - x₀)
  invFun x := x₀ + R.symm (x - x₀)
  left_inv x := by
    simp only [add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply]
    abel
  right_inv x := by
    simp only [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
    abel
  continuous_toFun := continuous_const.add (R.continuous.comp (continuous_id.sub continuous_const))
  continuous_invFun := continuous_const.add
    (R.symm.continuous.comp (continuous_id.sub continuous_const))

private theorem centered_measurePreserving (R : E4 ≃ₗᵢ[ℝ] E4) (x₀ : E4) :
    MeasurePreserving (centeredHomeomorph R x₀) volume volume := by
  have hTranslateOut : MeasurePreserving (fun x : E4 => x₀ + x) volume volume :=
    MeasureTheory.measurePreserving_add_left volume x₀
  have hTranslateIn : MeasurePreserving (fun x : E4 => x - x₀) volume volume := by
    simpa only [sub_eq_add_neg] using
      (MeasureTheory.measurePreserving_add_right (volume : Measure E4) (-x₀))
  exact hTranslateOut.comp ((LinearIsometryEquiv.measurePreserving R).comp hTranslateIn)

private theorem centered_inverse_test_chain (R : E4 ≃ₗᵢ[ℝ] E4) (x₀ : E4)
    {φ : E4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin 4) (y : E4) :
    let E := centeredHomeomorph R x₀
    let θ := φ ∘ E.symm
    fderiv ℝ φ (E.symm y) (S4StereographicMetric.basis j) =
      ∑ p : Fin 4, rotationEntry R p j * fderiv ℝ θ y (S4StereographicMetric.basis p) := by
  intro E θ
  let T : E4 →L[ℝ] E4 := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hInv : HasFDerivAt (fun x : E4 => E.symm x) T y := by
    change HasFDerivAt (fun x : E4 => x₀ + T (x - x₀)) T y
    have hSub : HasFDerivAt (fun x : E4 => x - x₀) (ContinuousLinearMap.id ℝ E4) y :=
      (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀
    have hLin := T.hasFDerivAt.comp y hSub
    simpa only [ContinuousLinearMap.comp_id, Function.comp_apply] using hLin.const_add x₀
  have hDeriv := ((hφ.differentiable (by norm_num)).differentiableAt
    (x := E.symm y)).hasFDerivAt.comp y hInv
  calc
    _ = fderiv ℝ θ y (R (S4StereographicMetric.basis j)) := by
      rw [hDeriv.fderiv]
      change _ = fderiv ℝ φ (E.symm y) (R.symm (R (S4StereographicMetric.basis j)))
      rw [R.symm_apply_apply]
    _ = _ := by
      rw [← basis_rotation R j, map_sum]
      simp only [map_smul, smul_eq_mul]

private theorem restrict_native_rows {K O S : Set E4} {A : Fin 4 → E4 → V}
    {J : Fin 4 → Fin 4 → E4 → V} (hK : MeasurableSet K) (hSK : S ⊆ K)
    (hSO : S ⊆ O) (hRows : OriginalNativeAffineWeakRows K O A J) :
    OriginalNativeAffineWeakRows S S A J := by
  obtain ⟨hA, hJ, hWeak⟩ := hRows
  have hMeasure : (volume : Measure E4).restrict S ≤ volume.restrict K :=
    Measure.restrict_mono hSK le_rfl
  refine ⟨fun i => (hA i).mono_measure hMeasure, fun j i => (hJ j i).mono_measure hMeasure, ?_⟩
  intro φ hφ hCompact hSupport j i
  have hOutside (x : E4) (hx : x ∈ K \ S) : x ∉ tsupport φ := fun h => hx.2 (hSupport h)
  have hLeft := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := (volume : Measure E4))
    (f := fun x => φ x • J j i x) hK hSK fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (hOutside x hx), zero_smul]
  have hRight := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := (volume : Measure E4))
    (f := fun x => fderiv ℝ φ x (S4StereographicMetric.basis j) • A i x) hK hSK fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (hOutside x hx), _root_.zero_apply, zero_smul]
  exact hLeft.symm.trans ((hWeak φ hφ hCompact (hSupport.trans hSO) j i).trans (congrArg Neg.neg hRight))

private theorem integral_weighted_tests {S K : Set E4} (hK : IsCompact K)
    (hS : MeasurableSet S) (hSK : S ⊆ K) (c : Fin 4 → ℝ)
    (φ : Fin 4 → E4 → ℝ) (hφ : ∀ p, Continuous (φ p))
    (f : Fin 4 → E4 → V) (hf : ∀ p, MemLp (f p) 2 ((volume : Measure E4).restrict S)) :
    (∫ x in S, ∑ p : Fin 4, c p • (φ p x • f p x)) =
      ∑ p : Fin 4, c p • ∫ x in S, φ p x • f p x := by
  rw [integral_finsetSum]
  · simp only [integral_smul]
  · intro p _
    exact (compact_test_integrable hK hS hSK (hφ p) (hf p)).smul (c p)

private theorem integral_test_weighted_slots {S K : Set E4} (hK : IsCompact K)
    (hS : MeasurableSet S) (hSK : S ⊆ K) {φ : E4 → ℝ} (hφ : Continuous φ)
    (c : Fin 4 → ℝ) (f : Fin 4 → E4 → V)
    (hf : ∀ p, MemLp (f p) 2 ((volume : Measure E4).restrict S)) :
    (∫ x in S, φ x • ∑ p : Fin 4, c p • f p x) =
      ∑ p : Fin 4, c p • ∫ x in S, φ x • f p x := by
  have hPoint (x : E4) : φ x • ∑ p : Fin 4, c p • f p x =
      ∑ p : Fin 4, c p • (φ x • f p x) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => smul_comm (φ x) (c p) (f p x)
  simp_rw [hPoint]
  exact integral_weighted_tests hK hS hSK c (fun _ => φ) (fun _ => hφ) f hf

private theorem continuous_directional_test {φ : E4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (j : Fin 4) : Continuous (fun x => fderiv ℝ φ x (S4StereographicMetric.basis j)) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem the_actual_affine_orthogonal_pullback_keeps_the_same_physical_weak_rows :
    ExpectedActualAffineOrthogonalPullbackKeepsTheSamePhysicalWeakRows := by
  intro R C x₀ K O U A J D W Oij Ap Jp hK _hO hU hUO hOK hRows
  let E := centeredHomeomorph R x₀
  let S := D '' W
  have hWOpen : IsOpen W := hU.inter (hU.preimage E.continuous)
  have hWMeas := hWOpen.measurableSet
  have hSMeas : MeasurableSet S := E.measurableEmbedding.measurableSet_image.2 hWMeas
  have hWU : W ⊆ U := inter_subset_left
  have hSU : S ⊆ U := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hWK : W ⊆ K := hWU.trans (hUO.trans hOK)
  have hSK : S ⊆ K := hSU.trans (hUO.trans hOK)
  have hRestricted := restrict_native_rows hK.measurableSet hWK (hWU.trans hUO) hRows
  obtain ⟨hAS, hJS, hWeak⟩ := restrict_native_rows hK.measurableSet hSK (hSU.trans hUO) hRows
  have hPush : MeasurePreserving D ((volume : Measure E4).restrict W) (volume.restrict S) :=
    (centered_measurePreserving R x₀).restrict_image_emb E.measurableEmbedding W
  let Av (q : Fin 4) (x : E4) := C (A q (D x))
  let Jv (j q : Fin 4) (x : E4) :=
    ∑ p : Fin 4, Oij p j • C (J p q (D x))
  have hAv (q : Fin 4) : MemLp (Av q) 2 ((volume : Measure E4).restrict W) :=
    C.comp_memLp' ((hAS q).comp_measurePreserving hPush)
  have hJv (j q : Fin 4) : MemLp (Jv j q) 2 ((volume : Measure E4).restrict W) :=
    memLp_finsetSum Finset.univ (f := fun p x => Oij p j • C (J p q (D x))) fun p _ =>
      (C.comp_memLp' ((hJS p q).comp_measurePreserving hPush)).const_smul (Oij p j)
  have hReorder (j i : Fin 4) (x : E4) :
      Jp j i x = ∑ q : Fin 4, Oij q i • Jv j q x := by
    change (∑ p : Fin 4, ∑ q : Fin 4, (Oij p j * Oij q i) • C (J p q (D x))) = _
    rw [Finset.sum_comm]
    simp only [Jv, Finset.smul_sum, smul_smul, mul_comm]
  refine ⟨hRestricted, ?_⟩
  refine ⟨fun i => memLp_finsetSum Finset.univ (f := fun q x => Oij q i • Av q x)
      (fun q _ => (hAv q).const_smul (Oij q i)),
    fun j i => ?_, ?_⟩
  · rw [show Jp j i = (fun x => ∑ q : Fin 4, Oij q i • Jv j q x) from funext (hReorder j i)]
    exact memLp_finsetSum Finset.univ (f := fun q x => Oij q i • Jv j q x)
      (fun q _ => (hJv j q).const_smul (Oij q i))
  intro φ hφ hCompact hSupport j i
  let θ := φ ∘ E.symm
  have hInvSmooth : ContDiff ℝ ∞ (fun x : E4 => E.symm x) := by
    change ContDiff ℝ ∞ (fun x : E4 => x₀ + R.symm (x - x₀))
    exact contDiff_const.add (R.symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_id.sub contDiff_const))
  have hθ : ContDiff ℝ ∞ θ := hφ.comp hInvSmooth
  have hθCompact : HasCompactSupport θ := hCompact.comp_homeomorph E.symm
  have hθSupport : tsupport θ ⊆ S := by
    change tsupport (φ ∘ E.symm) ⊆ S
    rw [tsupport_comp_eq_preimage]
    intro y hy
    exact ⟨E.symm y, hSupport hy, E.apply_symm_apply y⟩
  have hTransport (ψ : E4 → ℝ) (f : E4 → V) :
      (∫ x in W, ψ x • f (D x)) = ∫ y in S, ψ (E.symm y) • f y := by
    let H : E4 → V := fun y => ψ (E.symm y) • f y
    calc
      _ = ∫ x in W, H (D x) := by
        congr 1
        funext x
        change ψ x • f (D x) = ψ (E.symm (E x)) • f (D x)
        rw [E.symm_apply_apply]
      _ = _ := hPush.integral_comp E.measurableEmbedding H
  let dθ := fun p y => fderiv ℝ θ y (S4StereographicMetric.basis p)
  let dφ := fun x => fderiv ℝ φ x (S4StereographicMetric.basis j)
  have hCS_A (q : Fin 4) : MemLp (fun y => C (A q y)) 2 ((volume : Measure E4).restrict S) :=
    C.comp_memLp' (hAS q)
  have hCS_J (p q : Fin 4) :
      MemLp (fun y => C (J p q y)) 2 ((volume : Measure E4).restrict S) :=
    C.comp_memLp' (hJS p q)
  have hCWeak (p q : Fin 4) :
      (∫ y in S, θ y • C (J p q y)) = -(∫ y in S, dθ p y • C (A q y)) := by
    have hLeft := compact_test_integrable hK hSMeas hSK hθ.continuous (hJS p q)
    have hRight := compact_test_integrable hK hSMeas hSK (continuous_directional_test hθ p) (hAS q)
    calc
      _ = C (∫ y in S, θ y • J p q y) := by
        simpa only [Function.comp_apply, map_smul] using C.integral_comp_comm hLeft
      _ = -C (∫ y in S, dθ p y • A q y) := by
        rw [hWeak θ hθ hθCompact hθSupport p q, map_neg]
      _ = _ := by
        congr 1
        simpa only [Function.comp_apply, map_smul] using (C.integral_comp_comm hRight).symm
  have hSlotWeak (q : Fin 4) :
      (∫ x in W, φ x • Jv j q x) = -(∫ x in W, dφ x • Av q x) := by
    calc
      _ = ∫ y in S, θ y • ∑ p : Fin 4, Oij p j • C (J p q y) :=
        hTransport φ (fun y => ∑ p : Fin 4, Oij p j • C (J p q y))
      _ = ∑ p : Fin 4, Oij p j • ∫ y in S, θ y • C (J p q y) :=
        integral_test_weighted_slots hK hSMeas hSK hθ.continuous (fun p => Oij p j)
          (fun p y => C (J p q y)) (fun p => hCS_J p q)
      _ = -(∑ p : Fin 4, Oij p j • ∫ y in S, dθ p y • C (A q y)) := by
        simp only [hCWeak, smul_neg, Finset.sum_neg_distrib]
      _ = -(∫ y in S, ∑ p : Fin 4, Oij p j • (dθ p y • C (A q y))) := by
        rw [integral_weighted_tests hK hSMeas hSK (fun p => Oij p j) dθ
          (continuous_directional_test hθ) (fun _ y => C (A q y)) (fun _ => hCS_A q)]
      _ = -(∫ y in S, dφ (E.symm y) • C (A q y)) := by
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          have hChain : dφ (E.symm y) = ∑ p : Fin 4, Oij p j * dθ p y :=
            centered_inverse_test_chain R x₀ hφ j y
          change (∑ p : Fin 4, Oij p j • (dθ p y • C (A q y))) = dφ (E.symm y) • C (A q y)
          rw [hChain, Finset.sum_smul]
          simp only [smul_smul]
      _ = _ := by rw [hTransport dφ (fun y => C (A q y))]
  change (∫ x in W, φ x • Jp j i x) = -(∫ x in W, dφ x • ∑ q : Fin 4, Oij q i • Av q x)
  simp_rw [hReorder j i]
  rw [integral_test_weighted_slots hK hWMeas hWK hφ.continuous (fun q => Oij q i)
      (Jv j) (hJv j),
    integral_test_weighted_slots hK hWMeas hWK (continuous_directional_test hφ j)
      (fun q => Oij q i) Av hAv]
  simp only [hSlotWeak, smul_neg, Finset.sum_neg_distrib, dφ]

private theorem native_rows_unique {K W : Set E4} {A B : Fin 4 → E4 → V}
    {J H : Fin 4 → Fin 4 → E4 → V} (hK : IsCompact K) (hW : IsOpen W) (hWK : W ⊆ K)
    (hRows : OriginalNativeAffineWeakRows W W A J) (hRows' : OriginalNativeAffineWeakRows W W B H)
    (hSame : ∀ i, A i =ᵐ[(volume : Measure E4).restrict W] B i) :
    ∀ j i, J j i =ᵐ[(volume : Measure E4).restrict W] H j i := by
  intro j i
  let ν : Measure E4 := volume.restrict W
  let _ : IsFiniteMeasure ν := ⟨by
    change (volume.restrict W : Measure E4) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hWK).trans_lt hK.measure_lt_top⟩
  let d := fun x => J j i x - H j i x
  have hd : Integrable d ν :=
    ((hRows.2.1 j i).integrable (by norm_num)).sub ((hRows'.2.1 j i).integrable (by norm_num))
  have hZero : ∀ᵐ x ∂ν, x ∈ W → d x = 0 := by
    apply hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hd.locallyIntegrable.locallyIntegrableOn W)
    intro φ hφ hφCompact hφW
    have hJ := compact_test_integrable hK hW.measurableSet hWK hφ.continuous (hRows.2.1 j i)
    have hH := compact_test_integrable hK hW.measurableSet hWK hφ.continuous (hRows'.2.1 j i)
    have hRight : (∫ x, fderiv ℝ φ x (S4StereographicMetric.basis j) • A i x ∂ν) =
        ∫ x, fderiv ℝ φ x (S4StereographicMetric.basis j) • B i x ∂ν :=
      integral_congr_ae ((hSame i).mono fun x hx =>
        congrArg (fderiv ℝ φ x (S4StereographicMetric.basis j) • ·) hx)
    change (∫ x, φ x • (J j i x - H j i x) ∂ν) = 0
    simp_rw [smul_sub]
    rw [integral_sub hJ hH, hRows.2.2 φ hφ hφCompact hφW j i,
      hRows'.2.2 φ hφ hφCompact hφW j i, hRight, sub_self]
  filter_upwards [hZero, ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet] with x hx hxW
  exact sub_eq_zero.mp (hx hxW)

private theorem actual_ad_bracket (T : SU2) (v w : V) :
    bracket (actualAd T v) (actualAd T w) = actualAd T (bracket v w) := by
  obtain ⟨hInj, _, _, hBracket, hAd⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  have hMul (M N : Matrix2) :
      ((T : Matrix2) * M * (↑(T⁻¹ : SU2) : Matrix2)) *
          ((T : Matrix2) * N * (↑(T⁻¹ : SU2) : Matrix2)) =
        (T : Matrix2) * (M * N) * (↑(T⁻¹ : SU2) : Matrix2) := by
    calc
      _ = (T : Matrix2) * M * ((↑(T⁻¹ : SU2) : Matrix2) * (T : Matrix2)) * N *
          (↑(T⁻¹ : SU2) : Matrix2) := by noncomm_ring
      _ = _ := by rw [matrix_inverse_left, mul_one, mul_assoc (T : Matrix2) M N]
  apply hInj
  simp only [hBracket, hAd, hMul, mul_sub, sub_mul]

private theorem curvature_of_rotated_rows (T : SU2) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (A : Fin 4 → V) (J : Fin 4 → Fin 4 → V) (i j : Fin 4) :
    let Ap := fun i => ∑ p : Fin 4, M p i • actualAd T (A p)
    let Jp := fun j i => ∑ p : Fin 4, ∑ q : Fin 4,
      (M p j * M q i) • actualAd T (J p q)
    curvatureRow Ap Jp i j =
      ∑ p : Fin 4, ∑ q : Fin 4, (M p i * M q j) • actualAd T (curvatureRow A J p q) := by
  intro Ap Jp
  have hBracket : bracket (Ap i) (Ap j) = ∑ p : Fin 4, ∑ q : Fin 4,
      (M p i * M q j) • actualAd T (bracket (A p) (A q)) := by
    calc
      _ = ∑ p : Fin 4, M p i • bracket (actualAd T (A p)) (Ap j) := by
        change bracket.flip (Ap j) (∑ p : Fin 4, M p i • actualAd T (A p)) = _
        simp only [map_sum, map_smul, ContinuousLinearMap.flip_apply]
      _ = _ := by
        simp only [Ap, map_sum, map_smul, Finset.smul_sum, smul_smul, actual_ad_bracket]
  have hReverse : Jp j i =
      ∑ p : Fin 4, ∑ q : Fin 4, (M p i * M q j) • actualAd T (J q p) := by
    change (∑ q : Fin 4, ∑ p : Fin 4, (M q j * M p i) • actualAd T (J q p)) = _
    rw [Finset.sum_comm]
    simp only [mul_comm]
  simp only [curvatureRow]
  rw [hBracket, hReverse]
  simp only [Jp, map_sub, map_add, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem the_same_actual_native_zero_slot_deck_equivariance_determines_its_curvature :
    ExpectedActualNativeZeroSlotDeckEquivarianceDeterminesItsActualCurvature := by
  intro ν ell hν x₀ K O U A J h D W μW Oij F hK hO hU hUO hOK hRows hA
  obtain ⟨rot, hRot, _⟩ := the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
  let R := rot (Multiplicative.ofAdd (h : ZMod ν))
  let T := (integerLift ν ell h)⁻¹
  let C : V →L[ℝ] V := (actualAd T).toContinuousLinearEquiv.toContinuousLinearMap
  let Ap (i : Fin 4) (x : E4) := ∑ q : Fin 4, Oij q i • actualAd T (A q (D x))
  let Jp (j i : Fin 4) (x : E4) := ∑ p : Fin 4, ∑ q : Fin 4,
    (Oij p j * Oij q i) • actualAd T (J p q (D x))
  have hDeck (x : E4) : R x = integerDeck ν h x := hRot h x
  have hD : (fun x : E4 => x₀ + R (x - x₀)) = D :=
    funext fun x => congrArg (x₀ + ·) (hDeck (x - x₀))
  have hEntry (i j : Fin 4) :
      inner ℝ (S4StereographicMetric.basis i) (R (S4StereographicMetric.basis j)) = Oij i j := by
    rw [hDeck]
    rfl
  have hW : IsOpen W := by
    change IsOpen (U ∩ D ⁻¹' U)
    rw [← hD]
    exact hU.inter (hU.preimage (centeredHomeomorph R x₀).continuous)
  have hWK : W ⊆ K := inter_subset_left.trans (hUO.trans hOK)
  have hBoth : OriginalNativeAffineWeakRows W W A J ∧ OriginalNativeAffineWeakRows W W Ap Jp := by
    have hp := the_actual_affine_orthogonal_pullback_keeps_the_same_physical_weak_rows
      R C x₀ K O U A J hK hO hU hUO hOK hRows
    dsimp only at hp
    rw [hD] at hp
    have hDAt (x : E4) : x₀ + R (x - x₀) = D x := congrFun hD x
    simpa only [W, Ap, Jp, hEntry, hDAt, C, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe] using hp
  have hSame (i : Fin 4) : A i =ᵐ[μW] Ap i :=
    (hA i).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
  have hJ : ∀ᵐ x ∂μW, ∀ j i, J j i x = Jp j i x :=
    eventually_all.2 fun j => eventually_all.2 fun i =>
      native_rows_unique hK hW hWK hBoth.1 hBoth.2 hSame j i
  refine ⟨hJ, ?_⟩
  have hAA : ∀ᵐ x ∂μW, ∀ i, A i x = Ap i x := eventually_all.2 hSame
  filter_upwards [hAA, hJ] with x hxA hxJ
  intro i j
  change curvatureRow (fun k => A k x) (fun k l => J k l x) i j = _
  rw [show (fun k => A k x) = (fun k => Ap k x) from funext hxA,
    show (fun k l => J k l x) = (fun k l => Jp k l x) from funext (fun k => funext (hxJ k))]
  exact curvature_of_rotated_rows T Oij (fun k => A k (D x)) (fun k l => J k l (D x)) i j


end KnotHolonomy.ProofExecution20261113.OriginalDeckPullbackKeepsItsActualNativeWeakCurvature
