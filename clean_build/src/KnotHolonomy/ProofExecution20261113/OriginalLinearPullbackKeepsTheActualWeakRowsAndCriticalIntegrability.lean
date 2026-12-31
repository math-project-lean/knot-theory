import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal NNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow bracket)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalLinearPullbackKeepsTheActualWeakRowsAndCriticalIntegrability

open private compact_test_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph

private theorem linear_push (L : E4 ≃L[ℝ] E4) (K : Set E4) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ MeasurePreserving L
      ((volume : Measure E4).restrict (L ⁻¹' K)) (c • (volume : Measure E4).restrict K) := by
  let c := ENNReal.ofReal |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹|
  have hmap : Measure.map L (volume : Measure E4) = c • (volume : Measure E4) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E4)
      (f := L.toLinearEquiv.toLinearMap) L.toLinearEquiv.isUnit_det'.ne_zero
  have he : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  refine ⟨c, ENNReal.ofReal_ne_top, he.measurable, ?_⟩
  rw [← he.restrict_map, hmap, Measure.restrict_smul]

private theorem linear_chain (L : E4 ≃L[ℝ] E4) {φ : E4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin 4) (x : E4) :
    fderiv ℝ φ (L.symm x) (S4StereographicMetric.basis i) =
      ∑ j : Fin 4, (L (S4StereographicMetric.basis i)).ofLp j *
        fderiv ℝ (φ ∘ L.symm) x (S4StereographicMetric.basis j) := by
  let T : E4 →L[ℝ] E4 := L.symm.toContinuousLinearMap
  have hD : DifferentiableAt ℝ φ (L.symm x) := (hφ.differentiable (by norm_num)).differentiableAt
  have h : HasFDerivAt (φ ∘ L.symm) ((fderiv ℝ φ (L.symm x)).comp T) x :=
    hD.hasFDerivAt.comp x T.hasFDerivAt
  have hb (v : E4) : (∑ j : Fin 4, v.ofLp j • S4StereographicMetric.basis j) = v := by
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    have he (j : Fin 4) : b j = S4StereographicMetric.basis j :=
      EuclideanSpace.basisFun_apply _ _ j
    have hr (j : Fin 4) : (b.repr v).ofLp j = v.ofLp j :=
      EuclideanSpace.basisFun_repr _ _ v j
    simpa only [he, hr] using b.sum_repr v
  calc
    _ = fderiv ℝ (φ ∘ L.symm) x (L (S4StereographicMetric.basis i)) := by
      rw [h.fderiv]
      change _ = fderiv ℝ φ (L.symm x) (L.symm (L (S4StereographicMetric.basis i)))
      rw [L.symm_apply_apply]
    _ = _ := by
      conv_lhs => rw [← hb (L (S4StereographicMetric.basis i)), map_sum]
      simp only [map_smul, smul_eq_mul]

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


theorem the_actual_linear_pullback_preserves_all_weak_rows_and_critical_integrability :
  ∀ (L : E4 ≃L[ℝ] E4) (K O : Set E4) (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let Ap := fun (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A a (L x)
    let Jp := fun (i j : Fin 4) (x : E4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • J a b (L x)
    IsCompact K → IsOpen O → O ⊆ K →
    OriginalNativeAffineWeakRows K O A J →
    (∀ i, MemLp (A i) 4 ((volume : Measure E4).restrict K)) →
    OriginalNativeAffineWeakRows (L ⁻¹' K) (L ⁻¹' O) Ap Jp ∧
    ∀ i, MemLp (Ap i) 4 ((volume : Measure E4).restrict (L ⁻¹' K)) := by
  intro L K O A J P Ap Jp hK _hO _hOK hRows hA4
  obtain ⟨hA, hJ, hWeak⟩ := hRows
  let W := L ⁻¹' K
  have hW : IsCompact W := L.toHomeomorph.isCompact_preimage.mpr hK
  obtain ⟨c, hc, hPush⟩ := linear_push L K
  have hPull {p : ℝ≥0∞} {f : E4 → V} (hf : MemLp f p ((volume : Measure E4).restrict K)) :
      MemLp (fun x => f (L x)) p ((volume : Measure E4).restrict W) :=
    (hf.smul_measure hc).comp_measurePreserving hPush
  let Av (q : Fin 4) (x : E4) := A q (L x)
  let Jv (j q : Fin 4) (x : E4) := ∑ p : Fin 4, P p j • J p q (L x)
  have hAv (q : Fin 4) : MemLp (Av q) 2 ((volume : Measure E4).restrict W) := hPull (hA q)
  have hJv (j q : Fin 4) : MemLp (Jv j q) 2 ((volume : Measure E4).restrict W) :=
    memLp_finsetSum Finset.univ (f := fun p x => P p j • J p q (L x)) fun p _ =>
      (hPull (hJ p q)).const_smul (P p j)
  have hReorder (j i : Fin 4) (x : E4) :
      Jp j i x = ∑ q : Fin 4, P q i • Jv j q x := by
    change (∑ p : Fin 4, ∑ q : Fin 4, (P p j * P q i) • J p q (L x)) = _
    rw [Finset.sum_comm]
    simp only [Jv, Finset.smul_sum, smul_smul, mul_comm]
  refine ⟨?_, fun i => memLp_finsetSum Finset.univ (f := fun q x => P q i • Av q x)
    (fun q _ => (hPull (hA4 q)).const_smul (P q i))⟩
  refine ⟨fun i => memLp_finsetSum Finset.univ (f := fun q x => P q i • Av q x)
      (fun q _ => (hAv q).const_smul (P q i)), fun j i => ?_, ?_⟩
  · rw [show Jp j i = (fun x => ∑ q : Fin 4, P q i • Jv j q x) from funext (hReorder j i)]
    exact memLp_finsetSum Finset.univ (f := fun q x => P q i • Jv j q x)
      (fun q _ => (hJv j q).const_smul (P q i))
  intro φ hφ hCompact hSupport j i
  let θ := φ ∘ L.symm
  have hθ : ContDiff ℝ ∞ θ := hφ.comp L.symm.contDiff
  have hθCompact : HasCompactSupport θ := hCompact.comp_homeomorph L.toHomeomorph.symm
  have hθSupport : tsupport θ ⊆ O := by
    change tsupport (φ ∘ L.toHomeomorph.symm) ⊆ O
    rw [tsupport_comp_eq_preimage]
    intro y hy
    have hy' : L (L.symm y) ∈ O := hSupport hy
    rwa [L.apply_symm_apply] at hy'
  have hTransport (ψ : E4 → ℝ) (f : E4 → V) :
      (∫ x in W, ψ x • f (L x)) = c.toReal • ∫ y in K, ψ (L.symm y) • f y := by
    let H : E4 → V := fun y => ψ (L.symm y) • f y
    calc
      _ = ∫ x in W, H (L x) := by simp only [H, L.symm_apply_apply]
      _ = ∫ y, H y ∂(c • (volume : Measure E4).restrict K) :=
        hPush.integral_comp L.toHomeomorph.measurableEmbedding H
      _ = _ := integral_smul_measure H c
  let dθ := fun p y => fderiv ℝ θ y (S4StereographicMetric.basis p)
  let dφ := fun x => fderiv ℝ φ x (S4StereographicMetric.basis j)
  have hSlotWeak (q : Fin 4) :
      (∫ x in W, φ x • Jv j q x) = -(∫ x in W, dφ x • Av q x) := by
    have hKWeak :
        (∫ y in K, θ y • ∑ p : Fin 4, P p j • J p q y) =
          -(∫ y in K, dφ (L.symm y) • A q y) := by
      calc
        _ = ∑ p : Fin 4, P p j • ∫ y in K, θ y • J p q y :=
          integral_test_weighted_slots hK hK.measurableSet Subset.rfl hθ.continuous
            (fun p => P p j) (fun p => J p q) (fun p => hJ p q)
        _ = -(∑ p : Fin 4, P p j • ∫ y in K, dθ p y • A q y) := by
          simp only [hWeak θ hθ hθCompact hθSupport, smul_neg, Finset.sum_neg_distrib, dθ]
        _ = -(∫ y in K, ∑ p : Fin 4, P p j • (dθ p y • A q y)) := by
          rw [integral_weighted_tests hK hK.measurableSet Subset.rfl (fun p => P p j) dθ
            (continuous_directional_test hθ) (fun _ => A q) (fun _ => hA q)]
        _ = _ := by
          congr 1
          apply integral_congr_ae
          exact Eventually.of_forall fun y => by
            have hChain : dφ (L.symm y) = ∑ p : Fin 4, P p j * dθ p y :=
              linear_chain L hφ j y
            change (∑ p : Fin 4, P p j • (dθ p y • A q y)) = dφ (L.symm y) • A q y
            rw [hChain, Finset.sum_smul]
            simp only [smul_smul]
    calc
      _ = c.toReal • ∫ y in K, θ y • ∑ p : Fin 4, P p j • J p q y :=
        hTransport φ (fun y => ∑ p : Fin 4, P p j • J p q y)
      _ = -(c.toReal • ∫ y in K, dφ (L.symm y) • A q y) := by rw [hKWeak, smul_neg]
      _ = _ := congrArg Neg.neg (hTransport dφ (A q)).symm
  change (∫ x in W, φ x • Jp j i x) = -(∫ x in W, dφ x • ∑ q : Fin 4, P q i • Av q x)
  simp_rw [hReorder j i]
  rw [integral_test_weighted_slots hW hW.measurableSet Subset.rfl hφ.continuous
      (fun q => P q i) (Jv j) (hJv j),
    integral_test_weighted_slots hW hW.measurableSet Subset.rfl (continuous_directional_test hφ j)
      (fun q => P q i) Av hAv]
  simp only [hSlotWeak, smul_neg, Finset.sum_neg_distrib, dφ]

end KnotHolonomy.ProofExecution20261113.OriginalLinearPullbackKeepsTheActualWeakRowsAndCriticalIntegrability
