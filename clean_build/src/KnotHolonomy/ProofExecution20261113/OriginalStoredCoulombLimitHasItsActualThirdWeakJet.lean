import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalFlatCoulombSuppliesItsActualBufferedWeakFirstOrderEstimate
import KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactWeakEquation
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombLimitHasItsActualSecondWeakJet
import KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactSecondForcingJet
import KnotHolonomy.ProofExecution20261113.OriginalHolonomyCoulombFieldsHaveTheirActualStrongThirdJets

noncomputable section
open Set MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombLimitHasItsActualThirdWeakJet

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue nativeLimitOrderedJet)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)

def ExpectedActualStoredFlatCoulombLimitHasItsSameLocalThirdWeakJet : Prop :=
  ∀ {K U P Kc W : Set E4} {m : ℕ} (basis : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (stage : ℕ → NativeCoulombStage X)
    (L : NativeCoulombLimit K m) (x₀ : E4),
    let A := nativeLimitValue basis L
    let J := nativeLimitOrderedJet basis L
    IsCompact K → IsOpen U → U ⊆ K → U ⊆ Ball →
    IsCompact Kc → Kc ⊆ U → IsOpen W → W ⊆ Kc → x₀ ∈ W →
    NativeCoulombLimitOf U P basis stage L →
    ∃ (r : ℝ) (H : Fin 4 → Fin 4 → Fin 4 → E4 → V)
      (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → V),
      let O := Metric.ball x₀ r
      let μO := (volume : Measure E4).restrict O
      0 < r ∧ Metric.closedBall x₀ r ⊆ W ∧
      OriginalNativeAffineWeakRows O O A J ∧
      (∀ j i, MemLp (J j i) 6 μO) ∧
      (∀ j, OriginalNativeAffineWeakRows O O (J j) (H j)) ∧
      ∀ j k, OriginalNativeAffineWeakRows O O (H j k) (T j k)

open Filter Matrix
open scoped InnerProductSpace Pointwise
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (Gram flatPrincipal quadraticRead nativePairRead sameSDRead)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
  (C4 firstWeakJet weakFirstOrder
    the_same_original_compact_coulomb_field_has_its_actual_h2_h3_jets)
open OriginalStrongColorLimitRecoversItsActualNativeConnection
  (recoverNativeColorValue the_actual_native_limit_connection_keeps_its_original_weak_rows)
open OriginalPhysicalCoulombHasItsSameLocalW16 (coordinateDerivative lebesgueWeakJet)
open OriginalFlatCoulombSuppliesItsActualBufferedWeakFirstOrderEstimate
  (the_actual_flat_coulomb_supplies_its_same_buffered_weak_first_order_estimate)
open OriginalStoredFlatCoulombHasItsActualCompactWeakEquation
  (ExpectedActualInteriorCoulombPointHasItsTwoClosedBuffers
    ExpectedActualStoredFlatCoulombHasItsSameCutoffWeakRows)
open OriginalStoredCoulombLimitHasItsActualSecondWeakJet
  (ExpectedActualStoredFlatCoulombLimitHasItsSameLocalSecondWeakJet)
open OriginalStoredFlatCoulombHasItsActualCompactSecondForcingJet
  (ExpectedActualStoredFlatCoulombHasItsSameCompactSecondForcingJet)

open private firstWeakJet_congr component_lebesgue_weak componentRe from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
open private firstWeakJet_unique from
  KnotHolonomy.ProofExecution20261113.OriginalHolonomyCoulombFieldsHaveTheirActualStrongThirdJets
open private pack smooth_D compact_D support_D add_first_weak from
  KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactWeakEquation
open private restrict_native_rows cutoff_native_colors from
  KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactSecondForcingJet

set_option maxHeartbeats 20000000

private theorem sameLpJet {f u : E4 → C4} {j : Lp C4 2 volume} {i : Fin 4}
    (hf : MemLp f 2 volume) (hu : MemLp u 2 volume)
    (hj : firstWeakJet f j i) (h : firstWeakJet f u i) :
    (j : E4 → C4) =ᵐ[volume] u := by
  have h₁ : firstWeakJet (hf.toLp f) j i :=
    firstWeakJet_congr hj hf.coeFn_toLp.symm EventuallyEq.rfl
  have h₂ : firstWeakJet (hf.toLp f) (hu.toLp u) i :=
    firstWeakJet_congr h hf.coeFn_toLp.symm hu.coeFn_toLp.symm
  rw [firstWeakJet_unique h₁ h₂]
  exact hu.coeFn_toLp

private theorem plateau_rows (χ : E4 → ℝ) (x₀ : E4) (r : ℝ)
    (hOne : EqOn χ (fun _ => 1) (Metric.closedBall x₀ r)) :
    ∀ x ∈ Metric.ball x₀ r, χ x = 1 ∧ (∀ j, D χ j x = 0) ∧
      ∀ j k, D (D χ j) k x = 0 := by
  let O := Metric.ball x₀ r
  have hconst {x : E4} (hx : x ∈ O) :
      χ =ᶠ[𝓝 x] (fun _ => 1) :=
    (Metric.isOpen_ball.eventually_mem hx).mono fun y hy => hOne (Metric.ball_subset_closedBall hy)
  have hfirst {x : E4} (hx : x ∈ O) (j : Fin 4) : D χ j x = 0 := by
    change fderiv ℝ χ x (S4StereographicMetric.basis j) = 0
    rw [(hconst hx).fderiv_eq, fderiv_const_apply, _root_.zero_apply]
  intro x hx
  refine ⟨hOne (Metric.ball_subset_closedBall hx), hfirst hx, fun j k => ?_⟩
  have hlocal : D χ j =ᶠ[𝓝 x] fun _ => 0 :=
    (Metric.isOpen_ball.eventually_mem hx).mono fun y hy => hfirst hy j
  change fderiv ℝ (D χ j) x (S4StereographicMetric.basis k) = 0
  rw [hlocal.fderiv_eq, fderiv_const_apply, _root_.zero_apply]

private theorem stored_third_weak_jet
    (second : ExpectedActualStoredFlatCoulombLimitHasItsSameLocalSecondWeakJet)
    (select : ExpectedActualInteriorCoulombPointHasItsTwoClosedBuffers)
    (cutoffRows : ExpectedActualStoredFlatCoulombHasItsSameCutoffWeakRows)
    (cutoffForcing : ExpectedActualStoredFlatCoulombHasItsSameCompactSecondForcingJet) :
    ExpectedActualStoredFlatCoulombLimitHasItsSameLocalThirdWeakJet := by
  classical
  intro K U P Kc W m basis X stage L x₀ A J hK hU hUK hUB hKc hKcU hW hWKc hx₀ hL
  obtain ⟨R, R₀, H, hR, hRR₀, hR₀W, hAJ, hSix, hJH⟩ :=
    second basis stage L x₀ hK hU hUK hUB hKc hKcU hW hWKc hx₀ hL
  let Ω := Metric.ball x₀ R
  let W₁ := Metric.ball x₀ (R / 2)
  let K₁ := Metric.closedBall x₀ (R / 2)
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hW₁ : IsOpen W₁ := Metric.isOpen_ball
  have hK₁ : IsCompact K₁ := isCompact_closedBall _ _
  have hWK₁ : W₁ ⊆ K₁ := Metric.ball_subset_closedBall
  have hK₁Ω : K₁ ⊆ Ω := Metric.closedBall_subset_ball (by linarith)
  have hΩW : Ω ⊆ W := Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall hRR₀.le).trans hR₀W)
  have hΩU : Ω ⊆ U := hΩW.trans (hWKc.trans hKcU)
  have hx₁ : x₀ ∈ W₁ := Metric.mem_ball_self (by linarith)
  obtain ⟨r, ρ, χ, hr, hrρ, hρW, hχ, hχc, _, hχρ, hOne⟩ := select W₁ x₀ hW₁ hx₁
  let O := Metric.ball x₀ r
  let μO : Measure E4 := volume.restrict O
  let S := tsupport χ
  let coord : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  have hχW : S ⊆ W₁ := hχρ.trans hρW
  have hrW : Metric.closedBall x₀ r ⊆ W₁ :=
    (Metric.closedBall_subset_closedBall hrρ.le).trans hρW
  have hrΩ : Metric.closedBall x₀ r ⊆ Ω := hrW.trans (hWK₁.trans hK₁Ω)
  have hOΩ : O ⊆ Ω := Metric.ball_subset_closedBall.trans hrΩ
  have hWΩ : W₁ ⊆ Ω := hWK₁.trans hK₁Ω
  have hAJ₁ := restrict_native_rows hΩ.measurableSet hWΩ hAJ
  have hJH₁ (j : Fin 4) := restrict_native_rows hΩ.measurableSet hWΩ (hJH j)
  have hflat := plateau_rows χ x₀ r hOne
  obtain ⟨η, M, _, _, _, hMatrix, hSmoothCoeff, hLift, hEstimate⟩ :=
    the_actual_flat_coulomb_supplies_its_same_buffered_weak_first_order_estimate S 1 coord hχc zero_lt_one
  let aCoef : Fin 4 → E4 → C4 →L[ℂ] C4 := fun i x => (η x : ℂ) • M i
  let bCoef : E4 → C4 →L[ℂ] C4 := fun _ => 0
  have hColor (c : Fin m) :
      ∃ Q₃ : Fin 4 → Fin 4 → Fin 4 → Lp C4 2 volume, ∀ j k l i,
        MemLp (fun x => (Q₃ j k l x (coord.symm i)).re) 2 μO ∧
        lebesgueWeakJet O (fun x => colorRead basis c (H j k i x))
          (fun x => (Q₃ j k l x (coord.symm i)).re) l := by
    let Q := fun (i : Fin 4) x => -quadraticRead (1 : Gram) (fun k => A k x) i
    let DQ : Fin 4 → Fin 4 → E4 → V := fun i j x =>
      -Fin.cases 0 (sameSDRead (1 : Gram) (nativePairRead (fun k l =>
        bracket (J j k x) (A l x) + bracket (A k x) (J j l x)))) i
    let D₂Q : Fin 4 → Fin 4 → Fin 4 → E4 → V := fun i j k x =>
      -Fin.cases 0 (sameSDRead (1 : Gram) (nativePairRead (fun a b =>
        bracket (H j k a x) (A b x) + bracket (J j a x) (J k b x) +
        bracket (J k a x) (J j b x) + bracket (A a x) (H j k b x)))) i
    let row := fun (f : Fin 4 → E4 → V) => pack (fun s x => colorRead basis c (f (coord s) x))
    let a := row A
    let ja := fun j => row (J j)
    let ha := fun j k => row (H j k)
    let q := row Q
    let jq := fun j => row (fun i => DQ i j)
    let hq := fun j k => row (fun i => D₂Q i j k)
    let dχ : Fin 4 → E4 → ℝ := fun j => D χ j
    let ddχ : Fin 4 → Fin 4 → E4 → ℝ := fun j k => D (dχ j) k
    let dddχ : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ := fun i j k => D (ddχ i j) k
    let v := fun x => (χ x : ℂ) • a x
    let v₁ := fun j x => (dχ j x : ℂ) • a x + (χ x : ℂ) • ja j x
    let v₂ := fun j k x =>
      ((ddχ j k x : ℂ) • a x + (dχ j x : ℂ) • ja k x) +
        ((dχ k x : ℂ) • ja j x + (χ x : ℂ) • ha j k x)
    let g := fun x => (χ x : ℂ) • q x + ∑ i : Fin 4, M i ((dχ i x : ℂ) • a x)
    let g₁ := fun j x =>
      (dχ j x : ℂ) • q x + (χ x : ℂ) • jq j x +
        ∑ i : Fin 4, M i ((ddχ i j x : ℂ) • a x + (dχ i x : ℂ) • ja j x)
    let g₂ := fun j k x =>
      (ddχ j k x : ℂ) • q x + (dχ j x : ℂ) • jq k x +
        (dχ k x : ℂ) • jq j x + (χ x : ℂ) • hq j k x +
        ∑ i : Fin 4, M i ((dddχ i j k x : ℂ) • a x +
          (ddχ i j x : ℂ) • ja k x + (ddχ i k x : ℂ) • ja j x +
          (dχ i x : ℂ) • ha j k x)
    have hCut :
        IsCompact S ∧ (Function.support v ⊆ S ∧ MemLp v 2 volume) ∧
        (Function.support g ⊆ S ∧ MemLp g 2 volume) ∧
        (∀ j, Function.support (v₁ j) ⊆ S ∧ MemLp (v₁ j) 2 volume ∧ firstWeakJet v (v₁ j) j) ∧
        (∀ j, Function.support (g₁ j) ⊆ S ∧ MemLp (g₁ j) 2 volume ∧ firstWeakJet g (g₁ j) j) ∧
        weakFirstOrder (fun j _ => M j) bCoef v g :=
      cutoffRows basis stage L χ c coord M hK hU hUK hUB hK₁ (hK₁Ω.trans hΩU)
        hW₁ hWK₁ hL hχ hχc hχW hMatrix
    obtain ⟨hS, ⟨hvS, hv⟩, ⟨hgS, hg⟩, hV₁, hG₁, hWeak⟩ := hCut
    have hG₂ (j k : Fin 4) :
        Function.support (g₂ j k) ⊆ S ∧ MemLp (g₂ j k) 2 volume ∧
          firstWeakJet (g₁ j) (g₂ j k) k :=
      cutoffForcing basis stage L H χ c coord M hK hU hUK hUB hΩ hΩU hK₁ hK₁Ω
        hW₁ hWK₁ hL hAJ hJH hχ hχc hχW j k
    have hχd (j : Fin 4) : tsupport (dχ j) ⊆ S := support_D j
    have hχdd (j k : Fin 4) : tsupport (ddχ j k) ⊆ S := (support_D k).trans (hχd j)
    have hV₂ (j k : Fin 4) :
        Function.support (v₂ j k) ⊆ S ∧ MemLp (v₂ j k) 2 volume ∧
          firstWeakJet (v₁ j) (v₂ j k) k := by
      have hLeft := cutoff_native_colors (colorRead basis c) coord hW₁.measurableSet
        hAJ₁ (smooth_D hχ j) (compact_D hχc j) ((hχd j).trans hχW)
      have hRight := cutoff_native_colors (colorRead basis c) coord hW₁.measurableSet
        (hJH₁ j) hχ hχc hχW
      refine ⟨?_, ((hLeft.2 k).1).add ((hRight.2 k).1),
        add_first_weak hLeft.1 hRight.1 (hLeft.2 k).1 (hRight.2 k).1
          (hLeft.2 k).2 (hRight.2 k).2⟩
      intro x hx
      by_contra hxS
      have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hxS
      have hd (l : Fin 4) : dχ l x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hxS (hχd l h))
      have hdd : ddχ j k x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hxS (hχdd j k h))
      exact hx (by simp [v₂, h0, hd, hdd])
    obtain ⟨L₁, L₂, L₃, hL₁, hL₂, hL₃, _, _, _⟩ :=
      the_same_original_compact_coulomb_field_has_its_actual_h2_h3_jets
        aCoef bCoef S v g g₁ g₂ 1 1 hSmoothCoeff contDiff_const HasCompactSupport.zero
        hS hvS hgS hv hg (hLift v g hvS hWeak) hG₁ hG₂ zero_le_one zero_lt_one hEstimate
    have hEq₁ (j : Fin 4) : (L₁ j : E4 → C4) =ᵐ[volume] v₁ j :=
      sameLpJet hv (hV₁ j).2.1 (hL₁ j) (hV₁ j).2.2
    have hEq₂ (j k : Fin 4) : (L₂ j k : E4 → C4) =ᵐ[volume] v₂ j k :=
      sameLpJet (hV₁ j).2.1 (hV₂ j k).2.1
        (firstWeakJet_congr (hL₂ j k) (hEq₁ j) EventuallyEq.rfl) (hV₂ j k).2.2
    have hMatchedThird (j k l : Fin 4) : firstWeakJet (v₂ j k) (L₃ j k l) l :=
      firstWeakJet_congr (hL₃ j k l) (hEq₂ j k) EventuallyEq.rfl
    refine ⟨L₃, fun j k l i => ?_⟩
    let s := coord.symm i
    have hCompLp : MemLp (fun x => (L₃ j k l x s).re) 2 μO :=
      ((Lp.memLp (L₃ j k l)).continuousLinearMap_comp (componentRe s)).mono_measure
        Measure.restrict_le_self
    refine ⟨hCompLp, ?_⟩
    have hComponent := component_lebesgue_weak (O := O) (hV₂ j k).2.1
      (Lp.memLp (L₃ j k l)) (hMatchedThird j k l) s
    intro φ hφ hφc hφO
    obtain ⟨hLeft, hRight, hIdentity⟩ := hComponent φ hφ hφc hφO
    have hEqOn {x : E4} (hx : x ∈ O) : (v₂ j k x s).re = colorRead basis c (H j k i x) := by
      obtain ⟨h1, hd, hdd⟩ := hflat x hx
      have h1' : χ x = 1 := h1
      have hd' (l : Fin 4) : dχ l x = 0 := hd l
      have hdd' : ddχ j k x = 0 := hdd j k
      simp [v₂, h1', hd', hdd', ha, row, pack, s]
    have hAe : (fun x => (v₂ j k x s).re * coordinateDerivative φ l x) =ᵐ[μO]
        (fun x => colorRead basis c (H j k i x) * coordinateDerivative φ l x) :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
        (fun x hx => congrArg (· * coordinateDerivative φ l x) (hEqOn hx))
    exact ⟨hLeft, hRight.congr hAe, hIdentity.trans (congrArg Neg.neg (integral_congr_ae hAe))⟩
  choose Q₃ hQ₃ using hColor
  let t := fun (c : Fin m) (j k l i : Fin 4) (x : E4) => (Q₃ c j k l x (coord.symm i)).re
  let T := fun j k l i x => recoverNativeColorValue basis (fun c => t c j k l i) x
  refine ⟨r, H, T, hr, hrΩ.trans hΩW, restrict_native_rows hΩ.measurableSet hOΩ hAJ,
    fun j i => (hSix j i).mono_measure (Measure.restrict_mono hOΩ le_rfl),
    fun j => restrict_native_rows hΩ.measurableSet hOΩ (hJH j), fun j k => ?_⟩
  have hReconstruct : (fun i x => recoverNativeColorValue basis
      (fun c y => colorRead basis c (H j k i y)) x) = H j k := by
    funext i x
    change (∑ c, basis.repr (H j k i x) c • basis c) = H j k i x
    exact basis.sum_repr _
  rw [← hReconstruct]
  exact the_actual_native_limit_connection_keeps_its_original_weak_rows
    O O m basis (fun c i x => colorRead basis c (H j k i x)) (fun c l i => t c j k l i)
    (fun c i => (colorRead basis c).comp_memLp'
      (((hJH j).2.1 k i).mono_measure (Measure.restrict_mono hOΩ le_rfl)))
    (fun c l i => (hQ₃ c j k l i).1)
    (fun φ hφ hφc hφO c l i => by
      have hScalar := ((hQ₃ c j k l i).2 φ hφ hφc hφO).2.2
      simpa only [coordinateDerivative, mul_comm] using hScalar)
theorem the_actual_stored_flat_coulomb_limit_has_its_same_local_third_weak_jet :
    ExpectedActualStoredFlatCoulombLimitHasItsSameLocalThirdWeakJet :=
  stored_third_weak_jet
    OriginalStoredCoulombLimitHasItsActualSecondWeakJet.the_actual_stored_flat_coulomb_limit_has_its_same_local_second_weak_jet
    OriginalStoredFlatCoulombHasItsActualCompactWeakEquation.the_actual_interior_coulomb_point_has_its_two_closed_buffers
    OriginalStoredFlatCoulombHasItsActualCompactWeakEquation.the_actual_stored_flat_coulomb_has_its_same_cutoff_weak_rows
    OriginalStoredFlatCoulombHasItsActualCompactSecondForcingJet.the_actual_stored_flat_coulomb_has_its_same_compact_second_forcing_jet

end KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombLimitHasItsActualThirdWeakJet
