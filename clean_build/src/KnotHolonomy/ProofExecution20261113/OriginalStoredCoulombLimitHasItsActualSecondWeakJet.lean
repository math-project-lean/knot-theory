import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalFlatCoulombSuppliesItsActualBufferedWeakFirstOrderEstimate
import KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactWeakEquation

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombLimitHasItsActualSecondWeakJet

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue nativeLimitOrderedJet)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)

def ExpectedActualStoredFlatCoulombLimitHasItsSameLocalSecondWeakJet : Prop :=
  ∀ {K U P Kc W : Set E4} {m : ℕ} (basis : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (stage : ℕ → NativeCoulombStage X)
    (L : NativeCoulombLimit K m) (x₀ : E4),
    let A := nativeLimitValue basis L
    let J := nativeLimitOrderedJet basis L
    IsCompact K → IsOpen U → U ⊆ K → U ⊆ Ball →
    IsCompact Kc → Kc ⊆ U → IsOpen W → W ⊆ Kc → x₀ ∈ W →
    NativeCoulombLimitOf U P basis stage L →
    ∃ (r R : ℝ) (H : Fin 4 → Fin 4 → Fin 4 → E4 → V),
      let O := Metric.ball x₀ r
      let μO := (volume : Measure E4).restrict O
      0 < r ∧ r < R ∧ Metric.closedBall x₀ R ⊆ W ∧
      OriginalNativeAffineWeakRows O O A J ∧
      (∀ j i, MemLp (J j i) 6 μO) ∧
      ∀ j, OriginalNativeAffineWeakRows O O (J j) (H j)


open scoped Pointwise
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
  (C4 actualFirstOrder weakFirstOrder firstWeakJet
    the_same_weak_row_has_its_actual_differentiated_commutator
    the_same_compact_weak_field_has_its_actual_first_jet)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window)
open OriginalStrongColorLimitRecoversItsActualNativeConnection
  (recoverNativeColorValue the_actual_orthonormal_color_reconstruction_keeps_its_same_values
    the_actual_native_limit_connection_keeps_its_original_weak_rows)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (Gram flatPrincipal quadraticRead nativePairRead sameSDRead)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet coordinateDerivative)
open private component_lebesgue_weak componentRe from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

set_option maxHeartbeats 20000000


open OriginalFlatCoulombSuppliesItsActualBufferedWeakFirstOrderEstimate
  (ExpectedActualFlatCoulombSuppliesItsSameBufferedWeakFirstOrderEstimate
    the_actual_flat_coulomb_supplies_its_same_buffered_weak_first_order_estimate)
open OriginalStoredFlatCoulombHasItsActualCompactWeakEquation
  (ExpectedActualInteriorCoulombPointHasItsTwoClosedBuffers
    ExpectedActualStoredFlatCoulombHasItsSameCutoffWeakRows
    the_actual_interior_coulomb_point_has_its_two_closed_buffers
    the_actual_stored_flat_coulomb_has_its_same_cutoff_weak_rows)

private theorem derivatives_zero_on_buffer (S : Set E4) (η : E4 → ℝ)
    (hη : ∀ x ∈ S + Metric.closedBall (0 : E4) 1, η x = 1)
    (M : C4 →L[ℂ] C4) {x : E4} (hx : x ∈ S) :
    fderiv ℝ (fun y => (η y : ℂ) • M) x = 0 := by
  have hNear : (fun y => (η y : ℂ) • M) =ᶠ[𝓝 x] fun _ => M := by
    filter_upwards [Metric.ball_mem_nhds x (zero_lt_one : (0 : ℝ) < 1)] with y hy
    have hDiff : y - x ∈ Metric.closedBall (0 : E4) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hy).le
    have hyS : y ∈ S + Metric.closedBall (0 : E4) 1 :=
      ⟨x, hx, y - x, hDiff, by abel_nf⟩
    simp [hη y hyS]
  rw [hNear.fderiv_eq, fderiv_const_apply]

private theorem derivative_zero_in_flat_ball (χ : E4 → ℝ) (x₀ : E4) (r : ℝ)
    (hOne : EqOn χ (fun _ => 1) (Metric.closedBall x₀ r))
    {x : E4} (hx : x ∈ Metric.ball x₀ r) (j : Fin 4) : D χ j x = 0 := by
  have hNear : χ =ᶠ[𝓝 x] (fun _ => 1) :=
    (Metric.isOpen_ball.eventually_mem hx).mono fun y hy => hOne (Metric.ball_subset_closedBall hy)
  change fderiv ℝ χ x (S4StereographicMetric.basis j) = 0
  rw [hNear.fderiv_eq, fderiv_const_apply]
  rfl

private theorem lebesgue_weak_restrict_value {O : Set E4} {u v w : E4 → ℝ} {i : Fin 4}
    (hO : MeasurableSet O) (h : lebesgueWeakJet O u w i) (hEq : EqOn u v O) :
    lebesgueWeakJet O v w i := by
  intro φ hφ hφC hφO
  obtain ⟨hL, hR, hW⟩ := h φ hφ hφC hφO
  have hEqAE : (fun x => u x * coordinateDerivative φ i x) =ᵐ[volume.restrict O]
      fun x => v x * coordinateDerivative φ i x :=
    (ae_restrict_mem hO).mono fun x hx => congrArg (· * coordinateDerivative φ i x) (hEq hx)
  exact ⟨hL, hR.congr hEqAE, hW.trans (congrArg Neg.neg (integral_congr_ae hEqAE))⟩

private theorem stored_second_weak_jet
    (select : ExpectedActualInteriorCoulombPointHasItsTwoClosedBuffers)
    (buffer : ExpectedActualFlatCoulombSuppliesItsSameBufferedWeakFirstOrderEstimate)
    (cutoffRows : ExpectedActualStoredFlatCoulombHasItsSameCutoffWeakRows) :
    ExpectedActualStoredFlatCoulombLimitHasItsSameLocalSecondWeakJet := by
  intro K U P Kc W m basis X stage L x₀ A J hK hU hUK hUB hKc hKcU hW hWKc hx₀ hL
  obtain ⟨r, R, χ, hr, hrR, hRW, hχ, hχc, _, hSupp, hOne⟩ := select W x₀ hW hx₀
  let O := Metric.ball x₀ r
  let μO : Measure E4 := volume.restrict O
  let Kχ := tsupport χ
  let coord : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  have hχW : Kχ ⊆ W := hSupp.trans hRW
  have hOU : O ⊆ U := (Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall hrR.le).trans hRW)).trans (hWKc.trans hKcU)
  have hOK : O ⊆ K := hOU.trans hUK
  have hO : IsOpen O := Metric.isOpen_ball
  obtain ⟨hFirst, hSix, _⟩ := the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window
    K U P O m basis X stage L hK hO hOU hUK hL
  obtain ⟨η, M, hη, hηc, hBuffer, hMatrix, hSmoothCoeff, hLift, hEstimate⟩ :=
    buffer Kχ 1 coord hχc zero_lt_one
  let aCoef := fun i x => (η x : ℂ) • M i
  let bCoef : E4 → C4 →L[ℂ] C4 := fun _ => 0
  have hAConst (i : Fin 4) {x : E4} (hx : x ∈ Kχ) : fderiv ℝ (aCoef i) x = 0 :=
    derivatives_zero_on_buffer Kχ η hBuffer (M i) hx
  have hBSmooth : ContDiff ℝ ∞ bCoef := contDiff_const
  have hBCompact : HasCompactSupport bCoef := HasCompactSupport.zero
  have hColor (c : Fin m) :
      ∃ S : Fin 4 → Fin 4 → Lp C4 2 volume, ∀ j k i,
        MemLp (fun x => (S j k x (coord.symm i)).re) 2 μO ∧
        lebesgueWeakJet O (fun x => L.jet c j i x) (fun x => (S j k x (coord.symm i)).re) k := by
    let Q := fun (r : Fin 4) x => -quadraticRead (1 : Gram) (fun i => A i x) r
    let DQ : Fin 4 → Fin 4 → E4 → V := fun r k x =>
      -Fin.cases 0 (sameSDRead (1 : Gram) (nativePairRead (fun i j =>
        bracket (J k i x) (A j x) + bracket (A i x) (J k j x)))) r
    let row := fun (a : Fin 4 → E4 → V) x =>
      (WithLp.toLp 2 (fun s : Fin 2 × Fin 2 => (colorRead basis c (a (coord s) x) : ℂ)) : C4)
    let a := row A
    let ja := fun j => row (J j)
    let q := row Q
    let jq := fun j => row (fun r => DQ r j)
    let dχ : Fin 4 → E4 → ℝ := fun j => D χ j
    let ddχ : Fin 4 → Fin 4 → E4 → ℝ := fun i j => D (dχ i) j
    let v := fun x => (χ x : ℂ) • a x
    let v₁ := fun j x => (Complex.ofReal (dχ j x)) • a x + (χ x : ℂ) • ja j x
    let g := fun x => (χ x : ℂ) • q x + ∑ i : Fin 4, M i ((Complex.ofReal (dχ i x)) • a x)
    let g₁ := fun j x =>
      (Complex.ofReal (dχ j x)) • q x + (χ x : ℂ) • jq j x +
        ∑ i : Fin 4, M i ((Complex.ofReal (ddχ i j x)) • a x + (Complex.ofReal (dχ i x)) • ja j x)
    have hCut :
        IsCompact Kχ ∧
        (Function.support v ⊆ Kχ ∧ MemLp v 2 volume) ∧
        (Function.support g ⊆ Kχ ∧ MemLp g 2 volume) ∧
        (∀ j, Function.support (v₁ j) ⊆ Kχ ∧ MemLp (v₁ j) 2 volume ∧ firstWeakJet v (v₁ j) j) ∧
        (∀ j, Function.support (g₁ j) ⊆ Kχ ∧ MemLp (g₁ j) 2 volume ∧ firstWeakJet g (g₁ j) j) ∧
        weakFirstOrder (fun j _ => M j) bCoef v g :=
      cutoffRows basis stage L χ c coord M hK hU hUK hUB hKc hKcU hW hWKc hL hχ hχc hχW hMatrix
    obtain ⟨hKχ, ⟨hvS, hv⟩, ⟨_, hg⟩, hVJ, hGJ, hWeak⟩ := hCut
    have hBuffered : weakFirstOrder aCoef bCoef v g := hLift v g hvS hWeak
    have hSecond (j : Fin 4) :
        ∃ J₂ : Fin 4 → Lp C4 2 volume, ∀ k, firstWeakJet (v₁ j) (J₂ k) k := by
      let rj := fun x => g₁ j x -
        (∑ i : Fin 4, (fderiv ℝ (aCoef i) x (S4StereographicMetric.basis j)) (v₁ i x)) -
        (fderiv ℝ bCoef x (S4StereographicMetric.basis j)) (v x)
      have hComm : MemLp rj 2 volume ∧ weakFirstOrder aCoef bCoef (v₁ j) rj :=
        the_same_weak_row_has_its_actual_differentiated_commutator aCoef bCoef v g v₁ j (g₁ j)
          hSmoothCoeff hBSmooth hBCompact hv hg (hGJ j).2.1
          (fun i => (hVJ i).2) (hGJ j).2.2 hBuffered
      have hrj : rj = g₁ j := by
        funext x
        have hDB : fderiv ℝ bCoef x = 0 := fderiv_const_apply (0 : C4 →L[ℂ] C4)
        have hZero (i : Fin 4) :
            (fderiv ℝ (aCoef i) x (S4StereographicMetric.basis j)) (v₁ i x) = 0 := by
          by_cases hx : x ∈ Kχ
          · rw [hAConst i hx]
            rfl
          · have hx0 : v₁ i x = 0 := Function.notMem_support.mp
              (fun hx' => hx ((hVJ i).1 hx'))
            rw [hx0, map_zero]
        simp only [rj, hZero, Finset.sum_const_zero, hDB, _root_.zero_apply, sub_zero]
      rw [hrj] at hComm
      obtain ⟨J₂, hJ₂, _, _⟩ := the_same_compact_weak_field_has_its_actual_first_jet
        aCoef bCoef Kχ (v₁ j) (g₁ j) 1 1 hSmoothCoeff hBSmooth hBCompact
        hKχ (hVJ j).1 (hGJ j).1 (hVJ j).2.1 hComm.1 hComm.2 zero_le_one zero_lt_one hEstimate
      exact ⟨J₂, hJ₂⟩
    choose S hS using hSecond
    refine ⟨S, fun j k i => ?_⟩
    let c₂ := coord.symm i
    have hSComp : MemLp (fun x => (S j k x c₂).re) 2 μO :=
      ((Lp.memLp (S j k)).continuousLinearMap_comp (componentRe c₂)).mono_measure Measure.restrict_le_self
    refine ⟨hSComp, ?_⟩
    have hComponent := component_lebesgue_weak (O := O) (hVJ j).2.1
      (Lp.memLp (S j k)) (hS j k) c₂
    refine lebesgue_weak_restrict_value hO.measurableSet hComponent ?_
    intro x hx
    have hd : dχ j x = 0 := derivative_zero_in_flat_ball χ x₀ r hOne hx j
    have hone : χ x = 1 := hOne (Metric.ball_subset_closedBall hx)
    have hRead : colorRead basis c (J j i x) = L.jet c j i x :=
      the_actual_orthonormal_color_reconstruction_keeps_its_same_values
        m basis (fun d y => L.jet d j i y) x c
    change (v₁ j x c₂).re = _
    simpa [v₁, hd, hone, ja, row, c₂] using hRead
  choose S hS using hColor
  let h := fun (c : Fin m) (j k i : Fin 4) (x : E4) => (S c j k x (coord.symm i)).re
  let H := fun j k i x => recoverNativeColorValue basis (fun c => h c j k i) x
  refine ⟨r, R, H, hr, hrR, hRW, hFirst, hSix, fun j => ?_⟩
  have hOldColor (c : Fin m) (i : Fin 4) : MemLp (fun x => L.jet c j i x) 2 μO :=
    (Lp.memLp (L.jet c j i)).mono_measure (Measure.restrict_mono hOK le_rfl)
  exact the_actual_native_limit_connection_keeps_its_original_weak_rows
    O O m basis (fun c i x => L.jet c j i x) (fun c k i => h c j k i)
    hOldColor (fun c k i => (hS c j k i).1) (fun φ hφ hφc hφO c k i => by
      have hScalar := ((hS c j k i).2 φ hφ hφc hφO).2.2
      simpa only [coordinateDerivative, mul_comm] using hScalar)


theorem the_actual_stored_flat_coulomb_limit_has_its_same_local_second_weak_jet :
    ExpectedActualStoredFlatCoulombLimitHasItsSameLocalSecondWeakJet :=
  stored_second_weak_jet the_actual_interior_coulomb_point_has_its_two_closed_buffers
    the_actual_flat_coulomb_supplies_its_same_buffered_weak_first_order_estimate
    the_actual_stored_flat_coulomb_has_its_same_cutoff_weak_rows

end KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombLimitHasItsActualSecondWeakJet
