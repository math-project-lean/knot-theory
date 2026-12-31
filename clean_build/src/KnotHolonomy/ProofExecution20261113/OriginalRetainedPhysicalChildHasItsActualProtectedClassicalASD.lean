import KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalThresholdAtomHasItsActualShrinkingGoodChildPlateau
import KnotHolonomy.ProofExecution20261113.OriginalGoodCoulombWindowsAdvanceOnTheirActualTail
import KnotHolonomy.ProofExecution20261113.OriginalMovingConcentrationUsesItsActualDeckOrbit
import KnotHolonomy.ProofExecution20261113.B2888NativeFixedProtectedCoulombRecord
import KnotHolonomy.ProofExecution20261113.B2888NativeSameProtectedBallClassicalASD

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall μ σ MetricField)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd curvatureRow)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalMovingConcentrationUsesItsActualDeckOrbit (the_actual_order_one_deck_and_lift_are_trivial)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity the_actual_native_curvature_cutoff_keeps_its_own_energy)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

private theorem nativeOrderOneAdjointIsIdentity (v : V) :
    actualAd (1 : SU2) v = v := by
  have h := OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  apply h.1
  simpa using h.2.2.2.2 (1 : SU2) v

private theorem nativeOrderOneCenteredIsId (x₀ x : E4) (k : ℤ) :
    x₀ + integerDeck 1 k (x - x₀) = x := by
  rw [(the_actual_order_one_deck_and_lift_are_trivial 0 k).1]
  abel

set_option maxHeartbeats 350000 in
theorem actualOriginalOneSheetChildSuppliesItsNativeDeckRows
    (x₀ : E4) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (y : ℕ → E4) :
    let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck 1 k (x - x₀)
    (∀ (k : ℤ) x, x ∈ U → centered k x ∈ U → ∀ i j : Fin 4,
      g (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
        integerRotationEntry 1 k i p * g x p q * integerRotationEntry 1 k j q) ∧
    (∀ n (k : ℤ) i,
      A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry 1 k j i •
          actualAd (integerLift 1 0 k)⁻¹ (A n j (centered k x))) ∧
    ∀ n (k : ℤ), integerDeck 1 k (y n - x₀) = y n - x₀ := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro k x _ _ i j
    have hEntry := (the_actual_order_one_deck_and_lift_are_trivial 0 k).2.2
    rw [nativeOrderOneCenteredIsId x₀ x k]
    simp [hEntry,Matrix.one_apply]
  · intro n k i
    obtain ⟨_,hLift,hEntry⟩ := the_actual_order_one_deck_and_lift_are_trivial 0 k
    exact Filter.Eventually.of_forall fun x => by
      simp [nativeOrderOneCenteredIsId x₀ x k,hLift,hEntry,Matrix.one_apply,nativeOrderOneAdjointIsIdentity]
  · intro n k
    exact (the_actual_order_one_deck_and_lift_are_trivial 0 k).1 (y n - x₀)

set_option maxHeartbeats 350000 in
theorem actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature
    (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (row : ℕ → ℕ)
    (hK₀ : IsCompact K₀) (hU : IsOpen U) (hUK₀ : U ⊆ K₀)
    (hθ : Continuous θ) (hθBound : ∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1)
    (hθOne : ∀ x ∈ U, θ x = 1)
    (hg : ∀ i j, ContinuousOn (fun x => g x i j) K₀)
    (hgPos : ∀ x ∈ K₀, (g x).PosDef)
    (hWeak : ∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n))
    (hA : ∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) :
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A (row n)) (J (row n))
    let raw := fun n => nativeObservedEnergyDensity g (A (row n)) (J (row n))
    (∀ n, Integrable (e n) (volume : Measure E4) ∧
      e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        protectedCurvatureDensity (Real.sqrt ((g x).det)) g x
          (curvatureRow (fun i => A (row n) i x) (fun i j => J (row n) i j x))) ∧
    (∀ n, EqOn (e n) (raw n) U) ∧
    (∀ n x, 0 ≤ e n x) ∧
    ∀ n, (∫ x, e n x) ≤ ∫ x in K₀, raw n x := by
  have hCut (n : ℕ) :=
    the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g
      (A (row n)) (J (row n)) hK₀ hUK₀ hθ hθBound hθOne hg hgPos
      (hA (row n)) (hWeak (row n)).2.1
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    obtain ⟨_,hI,_,_,hEq,_⟩ := hCut n
    refine ⟨hI,?_⟩
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hU.measurableSet] with x hx
    exact hEq hx
  · intro n
    obtain ⟨_,_,_,_,hEq,_⟩ := hCut n
    exact hEq
  · intro n
    obtain ⟨_,_,hN,_,_,_⟩ := hCut n
    exact hN
  · intro n
    obtain ⟨_,_,_,_,_,hCap⟩ := hCut n
    exact hCap

set_option maxHeartbeats 250000 in
theorem actualOriginalChildNestedMassReadMatchesItsSameCoulombWindow
    (U : Set E4) (e raw : ℕ → E4 → ℝ) (y : ℕ → E4) (r : ℕ → ℝ)
    (hOn : ∀ n, EqOn (e n) (raw n) U)
    (hImage : ∀ n, (fun x : E4 => y n + r n • x) ''
      Metric.closedBall (0 : E4) 1 ⊆ U)
    (ε α : ℝ) (hε : 0 < ε)
    (rawSmall : ∀ n, (∫ x in Metric.ball (0 : E4) 1,
      (r n)^4 * raw n (y n + r n • x)) < ε^2 / 2)
    (rawInner : ∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
      (r n)^4 * raw n (y n + r n • x)) = α) :
    (∀ n, (∫ x in Metric.ball (0 : E4) 1,
      (r n)^4 * e n (y n + r n • x)) < ε^2) ∧
    ∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
      (r n)^4 * e n (y n + r n • x)) = α := by
  have hRead (n : ℕ) : EqOn (fun x : E4 => (r n)^4 * e n (y n + r n • x))
      (fun x : E4 => (r n)^4 * raw n (y n + r n • x))
      (Metric.closedBall (0 : E4) 1) := by
    intro x hx
    exact congrArg (fun c : ℝ => (r n)^4 * c) (hOn n (hImage n ⟨x,hx,rfl⟩))
  constructor
  · intro n
    have hEq := setIntegral_congr_fun (μ := (volume : Measure E4)) Metric.isOpen_ball.measurableSet
      ((hRead n).mono Metric.ball_subset_closedBall)
    rw [hEq]
    exact (rawSmall n).trans (half_lt_self_iff.mpr (pow_pos hε 2))
  · intro n
    have hEq := setIntegral_congr_fun (μ := (volume : Measure E4)) Metric.isClosed_closedBall.measurableSet
      ((hRead n).mono (Metric.closedBall_subset_closedBall (by norm_num : (1/8:ℝ) ≤ 1)))
    exact hEq.trans (rawInner n)

#print axioms actualOriginalOneSheetChildSuppliesItsNativeDeckRows
#print axioms actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature
#print axioms actualOriginalChildNestedMassReadMatchesItsSameCoulombWindow

example : ∀ (x₀ : E4) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (y : ℕ → E4),
    let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck 1 k (x - x₀)
    (∀ (k : ℤ) x, x ∈ U → centered k x ∈ U → ∀ i j : Fin 4,
      g (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
        integerRotationEntry 1 k i p * g x p q * integerRotationEntry 1 k j q) ∧
    (∀ n (k : ℤ) i,
      A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry 1 k j i •
          actualAd (integerLift 1 0 k)⁻¹ (A n j (centered k x))) ∧
    ∀ n (k : ℤ), integerDeck 1 k (y n - x₀) = y n - x₀ := @actualOriginalOneSheetChildSuppliesItsNativeDeckRows

example : ∀ (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (row : ℕ → ℕ),
    IsCompact K₀ → IsOpen U → U ⊆ K₀ → Continuous θ →
    (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A (row n)) (J (row n))
    let raw := fun n => nativeObservedEnergyDensity g (A (row n)) (J (row n))
    (∀ n, Integrable (e n) (volume : Measure E4) ∧
      e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        protectedCurvatureDensity (Real.sqrt ((g x).det)) g x
          (curvatureRow (fun i => A (row n) i x) (fun i j => J (row n) i j x))) ∧
    (∀ n, EqOn (e n) (raw n) U) ∧ (∀ n x, 0 ≤ e n x) ∧
    ∀ n, (∫ x, e n x) ≤ ∫ x in K₀, raw n x := @actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature

example : ∀ (U : Set E4) (e raw : ℕ → E4 → ℝ) (y : ℕ → E4) (r : ℕ → ℝ),
    (∀ n, EqOn (e n) (raw n) U) →
    (∀ n, (fun x : E4 => y n + r n • x) '' Metric.closedBall (0 : E4) 1 ⊆ U) →
    ∀ (ε α : ℝ), 0 < ε →
    (∀ n, (∫ x in Metric.ball (0 : E4) 1,
      (r n)^4 * raw n (y n + r n • x)) < ε^2 / 2) →
    (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
      (r n)^4 * raw n (y n + r n • x)) = α) →
    (∀ n, (∫ x in Metric.ball (0 : E4) 1,
      (r n)^4 * e n (y n + r n • x)) < ε^2) ∧
    ∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
      (r n)^4 * e n (y n + r n • x)) = α := @actualOriginalChildNestedMassReadMatchesItsSameCoulombWindow

end KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)

open OriginalRetainedPhysicalThresholdAtomHasItsActualShrinkingGoodChildPlateau
  (the_given_retained_native_atom_has_its_actual_shrinking_physical_child)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
  (actualLargeWeakLogInverseDilation)

structure B2895NativeRetainedChildParameters where
  observed : ℕ → ℕ
  observedRadius : ℕ → ℝ
  childSubsequence : ℕ → ℕ
  inheritedCenters : ℕ → E4
  inheritedScales : ℕ → ℝ
  retainedMass : ℝ

namespace B2895NativeRetainedChildParameters

def parentAt (w : B2895NativeRetainedChildParameters) : ℕ → ℕ :=
  w.observed ∘ w.childSubsequence

def physicalRow (w : B2895NativeRetainedChildParameters) (j : ℕ → ℕ) : ℕ → ℕ :=
  j ∘ w.parentAt

def parentChart (w : B2895NativeRetainedChildParameters) (n : ℕ) (x : E4) : E4 :=
  w.inheritedCenters n + (8 * w.inheritedScales n) • x

def center (w : B2895NativeRetainedChildParameters)
    (Y : ℕ → E4) (s : ℕ → ℝ) (n : ℕ) : E4 :=
  Y (w.parentAt n) + s (w.parentAt n) • w.inheritedCenters n

def scale (w : B2895NativeRetainedChildParameters)
    (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  s (w.parentAt n) * (8 * w.inheritedScales n)

def chart (w : B2895NativeRetainedChildParameters) (Y : ℕ → E4)
    (s : ℕ → ℝ) (n : ℕ) (x : E4) : E4 :=
  w.center Y s n + w.scale s n • x

def density (w : B2895NativeRetainedChildParameters)
    (Y : ℕ → E4) (s : ℕ → ℝ) (j : ℕ → ℕ) (raw : ℕ → E4 → ℝ)
    (n : ℕ) (x : E4) : ℝ :=
  (w.scale s n)^4 * raw (w.physicalRow j n) (w.chart Y s n x)

end B2895NativeRetainedChildParameters

structure B2895NativeRetainedChildRead
    (x₀ p : E4) (Kwin U : Set E4) (δ : ℝ)
    (j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ) (raw : ℕ → E4 → ℝ)
    (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4) where
  parameter : B2895NativeRetainedChildParameters
  observed_strict : StrictMono parameter.observed
  child_strict : StrictMono parameter.childSubsequence
  physical_strict : StrictMono (parameter.physicalRow j)
  observed_vanishes : Tendsto parameter.observedRadius atTop (𝓝 0)
  observed_ball : ∀ n,
    let B := Metric.closedBall p (parameter.observedRadius n)
    let φ := fun x : E4 => Y (parameter.observed n) + s (parameter.observed n) • x
    0 < parameter.observedRadius n ∧ B ⊆ interior Kwin ∧ φ '' B ⊆ U ∧
    (pad (parameter.observed n) : Measure E4) B =
      ENNReal.ofReal (∫ x in φ '' B, raw (j (parameter.observed n)) x) ∧
    ENNReal.ofReal (δ/2) ≤ (pad (parameter.observed n) : Measure E4) B
  positive_mass : 0 < parameter.retainedMass
  parent_center_limit : Tendsto parameter.inheritedCenters atTop (𝓝 p)
  parent_scale_limit : Tendsto parameter.inheritedScales atTop (𝓝 0)
  center_limit : Tendsto (parameter.center Y s) atTop (𝓝 x₀)
  scale_limit : Tendsto (parameter.scale s) atTop (𝓝 0)
  exact_scale_chart : ∀ n,
    0 < parameter.inheritedScales n ∧ 0 < parameter.scale s n ∧
    parameter.scale s n / s (parameter.parentAt n) = 8 * parameter.inheritedScales n ∧
    parameter.chart Y s n =
      (fun x : E4 => Y (parameter.parentAt n) + s (parameter.parentAt n) • x) ∘ parameter.parentChart n
  exact_same_pad_limit : Tendsto (pad ∘ parameter.parentAt) atTop (𝓝 Lpad)
  original_protected_read : ∀ n,
    let Pinner := Metric.closedBall (0 : E4) (1/8)
    parameter.parentChart n '' Metric.closedBall (0 : E4) 1 ⊆ interior Kwin ∧
    parameter.chart Y s n '' Metric.closedBall (0 : E4) 1 ⊆ U ∧
    parameter.chart Y s n '' Pinner =
      Metric.closedBall (parameter.center Y s n)
        (s (parameter.parentAt n) * parameter.inheritedScales n) ∧
    IntegrableOn (parameter.density Y s j raw n) (Metric.closedBall (0 : E4) 1) (volume : Measure E4) ∧
    (∫ x in Pinner, parameter.density Y s j raw n x) = parameter.retainedMass ∧
    (∫ x in parameter.chart Y s n '' Pinner, raw (parameter.physicalRow j n) x) =
      parameter.retainedMass ∧
    (∫ x in Metric.ball (0 : E4) 1, parameter.density Y s j raw n x) < δ
  exact_compact_ball_energy : ∀ (Cpt : Set E4), IsCompact Cpt →
    ∀ᶠ n in atTop, ∀ z ∈ Cpt, ∀ t : ℝ, 0 ≤ t → t ≤ 1/8 →
      let B := Metric.closedBall z t
      parameter.parentChart n '' B ⊆ interior Kwin ∧
      parameter.chart Y s n '' B ⊆ U ∧
      (∫ x in B, parameter.density Y s j raw n x) =
        (∫ x in parameter.chart Y s n '' B, raw (parameter.physicalRow j n) x) ∧
      (∫ x in parameter.chart Y s n '' B, raw (parameter.physicalRow j n) x) ≤ parameter.retainedMass

set_option maxHeartbeats 1800000 in
theorem the_given_original_retained_atom_selects_its_same_coulomb_child_record
    (x₀ p : E4) (Kwin U : Set E4) (δ d E : ℝ)
    (j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ) (raw cutoff : ℕ → E4 → ℝ)
    (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4)
    (hK : IsCompact Kwin) (hδ : 0 < δ) (hd : 0 < d)
    (hDisk : Metric.closedBall p d ⊆ interior Kwin)
    (hE : 0 ≤ E) (hj : StrictMono j) (hY : Tendsto Y atTop (𝓝 x₀))
    (hs : Tendsto s atTop (𝓝 0)) (hsPos : ∀ n, 0 < s n)
    (hAtom : ENNReal.ofReal δ ≤ (Lpad : Measure E4) {p})
    (hPadWeak : Tendsto pad atTop (𝓝 Lpad))
    (hCutI : ∀ n, Integrable (cutoff n) (volume : Measure E4))
    (hCutNN : ∀ n x, 0 ≤ cutoff n x) (hCap : ∀ n, (∫ x, cutoff n x) ≤ E)
    (hRaw : ∀ n, EqOn (cutoff n) (raw n) U)
    (hMeasure : ∀ n, physical n = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (cutoff (j n) x)))
    (hPad : ∀ n, (pad n : Measure E4) =
      (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin)
    (hRead : ∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
      ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
        (pad n : Measure E4) B =
          ENNReal.ofReal (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)) :
    Nonempty (B2895NativeRetainedChildRead x₀ p Kwin U δ j Y s raw pad Lpad) := by
  obtain ⟨κ,tObs,ι,y,ρ,α,hκ,hι,hPhys,htObs,hEvery,hα,hy,hρ,hC,hR,hScale,hPadLim,hProtected,hCompact⟩ :=
    the_given_retained_native_atom_has_its_actual_shrinking_physical_child
      x₀ p Kwin U δ d E j Y s raw cutoff physical pad Lpad
      hK hδ hd hDisk hE hj hY hs hsPos hAtom hPadWeak hCutI hCutNN hCap hRaw hMeasure hPad hRead
  refine ⟨?_⟩
  exact ⟨⟨κ,tObs,ι,y,ρ,α⟩, hκ, hι, hPhys, htObs, hEvery, hα, hy, hρ, hC, hR,
    hScale, hPadLim, hProtected, hCompact⟩

example : ∀ (x₀ p : E4) (Kwin U : Set E4) (δ d E : ℝ)
    (j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ) (raw cutoff : ℕ → E4 → ℝ)
    (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4)
    (hK : IsCompact Kwin) (hδ : 0 < δ) (hd : 0 < d)
    (hDisk : Metric.closedBall p d ⊆ interior Kwin)
    (hE : 0 ≤ E) (hj : StrictMono j) (hY : Tendsto Y atTop (𝓝 x₀))
    (hs : Tendsto s atTop (𝓝 0)) (hsPos : ∀ n, 0 < s n)
    (hAtom : ENNReal.ofReal δ ≤ (Lpad : Measure E4) {p})
    (hPadWeak : Tendsto pad atTop (𝓝 Lpad))
    (hCutI : ∀ n, Integrable (cutoff n) (volume : Measure E4))
    (hCutNN : ∀ n x, 0 ≤ cutoff n x) (hCap : ∀ n, (∫ x, cutoff n x) ≤ E)
    (hRaw : ∀ n, EqOn (cutoff n) (raw n) U)
    (hMeasure : ∀ n, physical n = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (cutoff (j n) x)))
    (hPad : ∀ n, (pad n : Measure E4) =
      (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin)
    (hRead : ∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
      ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
        (pad n : Measure E4) B =
          ENNReal.ofReal (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)),
    Nonempty (B2895NativeRetainedChildRead x₀ p Kwin U δ j Y s raw pad Lpad) :=
  the_given_original_retained_atom_selects_its_same_coulomb_child_record

#print axioms the_given_original_retained_atom_selects_its_same_coulomb_child_record

end KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd curvatureRow)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)

open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead positiveProjectedPair)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)
open OriginalGoodCoulombWindowsAdvanceOnTheirActualTail
  (the_same_actual_good_physical_deck_windows_use_their_true_shift)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf stageCurvature stageEnergy)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

def B2895NativeSameChildProtectedClassicalOutput
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (K₀ : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (M : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (w : B2895NativeRetainedChildParameters) : Prop :=
  let K := Metric.closedBall (0 : E4) (1/6)
  let O := Metric.ball (0 : E4) (1/6)
  let Pstar := Metric.closedBall (0 : E4) (1/8)
  let W := Metric.ball (0 : E4) (1/8)
  let μP : Measure E4 := volume.restrict Pstar
  ∃ (N : ℕ) (u : ℕ → ℕ) (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (δGauge E Q C₃ C₆ Csec : ℝ)
    (aInput : ℕ → Fin 4 → X) (v : ℕ → GaugeSecondJet)
    (stages : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit K m),
    let sourceRow := fun n => source (w.physicalRow j (n + N))
    let chart := fun n => w.chart Y s (n + N)
    let scale := fun n => w.scale s (n + N)
    let Ulim := nativeLimitValue b L
    let Jcl := fun j i => derivativeRow (Ulim i) j
    let Fcl := fun x => curvatureRow (fun i => Ulim i x) (fun j i => Jcl j i x)
    let B := fun i x => matrixRead (Ulim i x)
    let Fmat := nativeMatrixCurvature B (fun j i => derivativeRow (B i) j)
    0 < w.retainedMass ∧ StrictMono u ∧ actualTraceGraph X tr ∧
    0 < δGauge ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
    (∀ n, weakMatrixSecond (v n) ∧ Measurable (stages n).aGauge ∧
      ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => ((stages n).aGauge x : Matrix2))) ∧
    (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
      ((stages n).aGauge x : Matrix2) * matrixRead ((aInput n i).val.1 x) -
        matrixRead (((stages n).a i).val.1 x) * ((stages n).aGauge x : Matrix2)) ∧
    (∀ n, ‖(stages n).a₄‖ ≤ δGauge ∧
      traceNormal tr (stages n).normal (stages n).a =ᵐ[σ] (0 : Sphere → V) ∧
      metricDelta (stages n).d (stages n).G (fun i => ((stages n).a i).val) =ᵐ[μ] (0 : E4 → V) ∧
      SamePhysicalLocalW16 b (stages n).a (stages n).a₄ (stages n).d E 8 Q C₃ C₆ Csec M) ∧
    (∀ n, (stages n).scale = scale n ∧
      (stages n).e = fun x => (scale n)^4 *
        nativeCutoffEnergyDensity K₀ θ g (A (sourceRow n)) (J (sourceRow n)) (chart n x)) ∧
    (∀ n x, x ∈ ClosedBall → (stages n).q x = g (chart n x)) ∧
    (∀ n i, (fun x => (aInput n i).val.1 x) =ᵐ[μ] fun x =>
      scale n • A (sourceRow n) i (chart n x)) ∧
    (∀ n j i, (fun x => (aInput n i).val.2 j x) =ᵐ[μ] fun x =>
      (scale n)^2 • J (sourceRow n) j i (chart n x)) ∧
    (∀ n i j, (fun x => (stages n).rawCurvature i j x) =ᵐ[μ] fun x =>
      (scale n)^2 • curvatureRow (fun k => A (sourceRow n) k (chart n x))
        (fun k l => J (sourceRow n) k l (chart n x)) i j) ∧
    (∀ n, (∫ x in Pstar, stageEnergy (stages n) x) = w.retainedMass) ∧
    NativeCoulombLimitOf O Pstar b (stages ∘ u) L ∧
    (∀ i, ContDiffOn ℝ ∞ (Ulim i) O) ∧
    (∀ i j, ContDiffOn ℝ ∞ (Fmat i j) O) ∧
    (∀ x ∈ W, ∀ p,
      Fmat (pairFirst p) (pairSecond p) x +
        Fmat (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0) ∧
    (∀ i j, Tendsto (fun n =>
      eLpNorm (fun x => stageCurvature (stages (u n)) x i j - Fcl x i j) 2 μP)
      atTop (𝓝 0)) ∧
    w.retainedMass ≤ (∫ x in W, coordinateTwoSquare (Fcl x)) ∧
    ∃ x ∈ W, ∃ i j, Fmat i j x ≠ 0

set_option maxHeartbeats 6500000 in
theorem the_same_actual_retained_child_has_a_same_protected_classical_limit
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V) :
    ∃ εg : ℝ, 0 < εg ∧
    ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (M : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
      (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      ∀ w : B2895NativeRetainedChildRead x₀ p Kwin U (εg^2/2) j Y s raw pad Lpad,
        B2895NativeSameChildProtectedClassicalOutput basisColor K₀ θ g A J M source j Y s w.parameter := by
  obtain ⟨X,tr,εg,δGauge,E,Q,C₃,C₆,C_sec,hGraph,hXClosed,hComplete,hε,hδG,hE,hQ,hC₃,hC₆,hCsec,hMove⟩ :=
    the_same_actual_good_physical_deck_windows_use_their_true_shift m basisColor
  refine ⟨εg,hε,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M source j Y s pad Lpad raw
    hK₀ hO hU hUO hOK₀ hx₀ hθ hθBound hθOne hGBase hgMeas hgCont hgSmooth hgPos hWeak hLp hM hForce w
  let c := w.parameter
  let row := source ∘ c.physicalRow j
  let Ac := A ∘ row
  let Jc := J ∘ row
  let e := fun n => nativeCutoffEnergyDensity K₀ θ g (Ac n) (Jc n)
  let rc := c.scale s
  let yc := c.center Y s
  let χ := c.chart Y s
  let F₀ := fun n x => curvatureRow (fun i => Ac n i x) (fun i j => Jc n i j x)
  let ξ₀ := fun n x => positiveProjectedPair (g x) (nativePairRead (F₀ n x))
  obtain ⟨hERead,hEqCut,_,_⟩ :=
    actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature K₀ O U θ g A J row
      hK₀ hU (hUO.trans hOK₀) hθ hθBound hθOne hgCont hgPos hWeak hLp
  have hImg (n : ℕ) : χ n '' Metric.closedBall (0 : E4) 1 ⊆ U :=
    (w.original_protected_read n).2.1
  have hUnit (n : ℕ) : (∫ x in Metric.ball (0 : E4) 1,
      (rc n)^4 * raw (c.physicalRow j n) (χ n x)) < εg^2/2 :=
    (w.original_protected_read n).2.2.2.2.2.2
  have hInner (n : ℕ) : (∫ x in Metric.closedBall (0 : E4) (1/8),
      (rc n)^4 * raw (c.physicalRow j n) (χ n x)) = c.retainedMass :=
    (w.original_protected_read n).2.2.2.2.1
  obtain ⟨hSmall,hSameInner⟩ :=
    actualOriginalChildNestedMassReadMatchesItsSameCoulombWindow U e
      (fun n => raw (c.physicalRow j n)) yc rc hEqCut hImg εg c.retainedMass hε hUnit hInner
  obtain ⟨hMetricDeck,hADeck,hCenterDeck⟩ :=
    actualOriginalOneSheetChildSuppliesItsNativeDeckRows x₀ U g Ac yc
  letI : NeZero (1 : ℕ) := ⟨by decide⟩
  obtain ⟨N,q,G,gm,d,normal,Γ,F,aGauge,v,Ain,a,a₄,hs,hMargin,hDeck,hQSm,hQPos,hCoeffs,
      hgm,hgmInv,hΓMeas,hΓAgree,hgm0,hInv0,hΓ0,
      hAin0,hAin1,hF,hGaugeRead,hGaugeDeck,hGaugeEq,hW16,hA₄,hCurvAd,hForceLp,hForcePos,
      hMassSmall,hGaugeDensity,hEqualProtected⟩ :=
    hMove 1 0 K₀ O U x₀ g Ac Jc e M
      hK₀ hO hU hUO hOK₀ hx₀ hGBase hgMeas hgSmooth
      (fun x hx => hgPos x (hOK₀ (hUO hx))) hMetricDeck
      (fun n => hWeak (row n)) hADeck hERead hM (fun n j => hForce (row n) j)
      yc rc w.center_limit w.scale_limit (fun n => (w.exact_scale_chart n).2.1)
      hCenterDeck (Filter.Eventually.of_forall hSmall)
  let tail := fun n : ℕ => n+N
  let rStage := rc ∘ tail
  let ξ := fun n x p => (rStage n)^2 • ξ₀ (tail n) (χ (tail n) x) p
  let eStage := fun n x => (rStage n)^4 * e (tail n) (χ (tail n) x)
  let Ksmall := Metric.closedBall (0 : E4) (1/6)
  let Pstar := Metric.closedBall (0 : E4) (1/8)
  let Klarge := Metric.closedBall (0 : E4) (3/16)
  have hKL : Ksmall ⊆ Klarge :=
    Metric.closedBall_subset_closedBall (by norm_num : (1/6:ℝ) ≤ 3/16)
  have hKU : Ksmall ⊆ ClosedBall :=
    Metric.closedBall_subset_closedBall (by norm_num : (1/6:ℝ) ≤ 1)
  let st : ℕ → NativeCoulombStage X := fun n =>
    { a := a n, a₄ := a₄ n, aGauge := aGauge n, rawCurvature := (fun i j x => F n i j x), ξ := ξ n,
      q := q n, G := G n, gm := gm n, d := d n, normal := normal n,
      scale := rStage n, Γ := Γ n, e := eStage n }
  have hGsmall (n : ℕ) (x : E4) (hx : x ∈ Ksmall) :
      gm n x = q n x ∧ 0 ≤ d n x ∧ d n x ≤ 2 := by
    obtain ⟨_,_,heq,hlo,hhi⟩ := hQPos n x (hKU hx)
    exact ⟨heq.symm,(by norm_num : (0:ℝ) ≤ 1/2).trans hlo,hhi⟩
  have hStageEnergy (n : ℕ) : (∫ x in Pstar, eStage n x) = c.retainedMass :=
    hSameInner (tail n)
  obtain ⟨u,L,hu,hLim,hPositive,hNonzero⟩ :=
    B2888NativeFixedProtectedCoulombRecord.the_same_actual_B2888_protected_sample_has_its_full_native_coulomb_record
      c.retainedMass w.positive_mass m basisColor X tr a a₄ aGauge (fun n i j x => F n i j x) ξ
      q G gm d normal rStage Γ eStage E 8 Q C₃ C₆ C_sec δGauge M
      hGraph hA₄ hE.le (by norm_num) hQ hC₃.le hC₆.le hCsec.le hδG.le hM
      (fun n => (hW16 n).1) (fun n => (hW16 n).2.2.2)
      hgm hgmInv hΓMeas hGsmall
      (fun n x j i k hx => hΓAgree n x j i k (hKL hx))
      (fun z hz => (hgm0 z hz).mono (fun _ h x hx => h x (hKL hx)))
      (fun z hz => (hInv0 z hz).mono (fun _ h x hx j i => h x (hKL hx) j i))
      (fun z hz => (hΓ0 z hz).mono (fun _ h x hx j i k => h x (hKL hx) j i k))
      (w.scale_limit.comp hs.tendsto_atTop) hQSm (fun n x hx => (hQPos n x hx).1)
      hCoeffs (fun n => (hGaugeRead n).2.1) (fun n => (hW16 n).2.2.1)
      (fun n p => (hForceLp n p).1) hForcePos hCurvAd hGaugeDensity
      (fun n => (hStageEnergy n).ge)
  obtain ⟨hSmooth,_,_,_,_,hFSm,hASD,hStrong,hClassEnergy,hClassNonflat⟩ :=
    B2888NativeSameProtectedBallClassicalASD.the_actual_b2888_fixed_native_limit_is_smooth_and_classical_on_its_same_protected_window
      m basisColor X (st ∘ u) L hLim
  refine ⟨N,u,X,tr,δGauge,E,Q,C₃,C₆,C_sec,Ain,v,st,L,w.positive_mass,hu,hGraph,
    hδG,hE,hQ,hC₃,hC₆,hCsec,hGaugeRead,hGaugeEq,hW16,?_,?_,hAin0,hAin1,hF,?_,hLim,
    hSmooth,(fun i j => (hFSm i j).1),hASD,hStrong,?_,hClassNonflat hNonzero⟩
  · intro n
    exact ⟨rfl,rfl⟩
  · intro n x hx
    exact (hQPos n x hx).2.1
  · intro n
    exact (hEqualProtected n).trans (hStageEnergy n)
  · exact hPositive.trans_eq hClassEnergy.symm

example : ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ εg : ℝ, 0 < εg ∧
    ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (M : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
      (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      ∀ w : B2895NativeRetainedChildRead x₀ p Kwin U (εg^2/2) j Y s raw pad Lpad,
        B2895NativeSameChildProtectedClassicalOutput basisColor K₀ θ g A J M source j Y s w.parameter :=
  the_same_actual_retained_child_has_a_same_protected_classical_limit

#print axioms the_same_actual_retained_child_has_a_same_protected_classical_limit

end KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall μ σ MetricField)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd curvatureRow)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)

open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
  (actualLargeWeakLogInverseDilation)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)

set_option maxHeartbeats 6500000 in
theorem the_given_original_retained_threshold_atom_has_its_same_nonflat_classical_ASD_child
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V) :
    ∃ εg : ℝ, 0 < εg ∧
    ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (M d E : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
      (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let δ := εg^2/2
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let cutoff := fun n => nativeCutoffEnergyDensity K₀ θ g (A (source n)) (J (source n))
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      IsCompact Kwin → 0 < d → Metric.closedBall p d ⊆ interior Kwin →
      0 ≤ E → StrictMono j → Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) → (∀ n, 0 < s n) →
      ENNReal.ofReal δ ≤ (Lpad : Measure E4) {p} → Tendsto pad atTop (𝓝 Lpad) →
      (∀ n, (∫ x, cutoff n x) ≤ E) →
      (∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (cutoff (j n) x))) →
      (∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin) →
      (∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad n : Measure E4) B =
            ENNReal.ofReal (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)) →
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U δ j Y s raw pad Lpad,
        B2895NativeSameChildProtectedClassicalOutput basisColor K₀ θ g A J M source j Y s w.parameter := by
  obtain ⟨εg,hε,hPhysical⟩ :=
    the_same_actual_retained_child_has_a_same_protected_classical_limit m basisColor
  refine ⟨εg,hε,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M d E source j Y s physical pad Lpad δ raw cutoff
    hK₀ hO hU hUO hOK₀ hx₀ hθ hθBound hθOne hGBase hgMeas hgCont hgSmooth hgPos
    hWeak hLp hM hForce hKwin hd hDisk hE hj hY hs hsPos hAtom hPadWeak hCap hMeasure hPad hRead
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hCut := actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature K₀ O U θ g A J source
    hK₀ hU (hUO.trans hOK₀) hθ hθBound hθOne hgCont hgPos hWeak hLp
  obtain ⟨w⟩ : Nonempty (B2895NativeRetainedChildRead x₀ p Kwin U δ j Y s raw pad Lpad) :=
    the_given_original_retained_atom_selects_its_same_coulomb_child_record
      x₀ p Kwin U δ d E j Y s raw cutoff physical pad Lpad
      hKwin hδ hd hDisk hE hj hY hs hsPos hAtom hPadWeak (fun n => (hCut.1 n).1)
      hCut.2.2.1 hCap hCut.2.1 hMeasure hPad hRead
  exact ⟨w,hPhysical x₀ p K₀ O U Kwin θ g A J M source j Y s pad Lpad hK₀ hO hU hUO hOK₀
    hx₀ hθ hθBound hθOne hGBase hgMeas hgCont hgSmooth hgPos hWeak hLp hM hForce w⟩

example : ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ εg : ℝ, 0 < εg ∧
    ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (M d E : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
      (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let δ := εg^2/2
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let cutoff := fun n => nativeCutoffEnergyDensity K₀ θ g (A (source n)) (J (source n))
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      IsCompact Kwin → 0 < d → Metric.closedBall p d ⊆ interior Kwin →
      0 ≤ E → StrictMono j → Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) → (∀ n, 0 < s n) →
      ENNReal.ofReal δ ≤ (Lpad : Measure E4) {p} → Tendsto pad atTop (𝓝 Lpad) →
      (∀ n, (∫ x, cutoff n x) ≤ E) →
      (∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (cutoff (j n) x))) →
      (∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin) →
      (∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad n : Measure E4) B =
            ENNReal.ofReal (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)) →
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U δ j Y s raw pad Lpad,
        B2895NativeSameChildProtectedClassicalOutput basisColor K₀ θ g A J M source j Y s w.parameter :=
  the_given_original_retained_threshold_atom_has_its_same_nonflat_classical_ASD_child

#print axioms the_given_original_retained_threshold_atom_has_its_same_nonflat_classical_ASD_child

end KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
