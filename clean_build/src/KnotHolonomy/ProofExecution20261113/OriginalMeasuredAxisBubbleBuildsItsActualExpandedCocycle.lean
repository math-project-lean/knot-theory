import KnotHolonomy.ProofExecution20261113.OriginalAxisRescaleCarriesItsActualMeasuredDeckRows
import KnotHolonomy.ProofExecution20261113.OriginalOrbitCoulombGaugesHaveTheirActualCrossOverlap
import KnotHolonomy.ProofExecution20261113.OriginalOrbitOverlapJetsHaveTheirActualUniformBounds
import KnotHolonomy.ProofExecution20261113.OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalMeasuredAxisBubbleBuildsItsActualExpandedCocycle

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge
  (integerDeck integerLift integerRotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck (orbitCoverOpen orbitCoverPerm)
open OriginalAxisRescaleCarriesItsActualMeasuredDeckRows (axisNativeStage)
open OriginalOrbitCoulombGaugesHaveTheirActualCrossOverlap (LocalGaugeRowsOn LocalNativeRowsOn)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets (rotatedNativeForm rotatedNativeOrderedJet)
open OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
  (OrbitIndex orbitStageChart orbitStageBack orbitStageOverlap orbitStageRelativeValue)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapRelativeRow overlapRelativeSecondRow overlapRelativeW26)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (ActualCocycle deckBlocks)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison (NativeDeckLaw)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf)

def ExpectedActualMeasuredOrbitChartsStayInsideTheirSamePhysicalWindows : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (I : Type u) (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (x₀ : E4) (z : ℕ → E4) (ρ : ℕ → ℝ) (M : ℕ → Set E4) (c : I → E4) (r : I → ℝ),
    let Uc := Metric.ball (0 : E4) (1 / 8)
    let ψ := fun n (x : E4) => z n + ρ n • x
    let L := fun i (x : E4) => c i + r i • x
    let L' := orbitStageChart O c r
    (∀ (k : ℤ) x, O (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) →
    (∀ n g x, ψ n (O g x) = x₀ + O g (ψ n x - x₀)) →
    (∀ n (k : ℤ), MapsTo (fun x => x₀ + integerDeck ν k (x - x₀)) (M n) (M n)) →
    (∀ n i, ψ n '' (L i '' Uc) ⊆ M n) →
    (∀ n q, ψ n '' (L' q '' Uc) ⊆ M n) ∧
    ∀ n (k : ℤ) (q : OrbitIndex ν I), MapsTo (fun x => x₀ + integerDeck ν k (x - x₀))
      (ψ n '' (L' q '' Uc)) (M n)

def ExpectedActualMeasuredAxisBubbleGivesItsSameExpandedCocycleAndPositiveLimit : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) [Fintype I] [DecidableEq I]
    (x₀ : E4) (z : ℕ → E4) (ρ : ℕ → ℝ) (M : ℕ → Set E4)
    (A : ℕ → Fin 4 → E4 → V) (c : I → E4) (r : I → ℝ)
    (U : ℕ → I → E4 → SU2) (P : ℕ → I → Fin 4 → E4 → Matrix2)
    (a : ℕ → I → Fin 4 → E4 → V) (J : ℕ → I → Fin 4 → Fin 4 → E4 → V)
    (A₀ J₀ β : ℝ) (energy : ℕ → ℝ) (t : ℕ → ℕ),
    let Uc := Metric.ball (0 : E4) (1 / 8)
    let ψ := fun n (x : E4) => z n + ρ n • x
    let L := fun i (x : E4) => c i + r i • x
    let νc : Measure E4 := volume.restrict Uc
    (∀ n, 0 < ρ n ∧ ASDGeometry.normalProjection (z n - x₀) = 0 ∧ IsOpen (M n)) →
    (∀ i, 0 < r i) →
    (∀ n (k : ℤ), MapsTo (fun x => x₀ + integerDeck ν k (x - x₀)) (M n) (M n)) →
    (∀ n i, ψ n '' (L i '' Uc) ⊆ M n) →
    (∀ n (k : ℤ) (i : Fin 4), A n i =ᵐ[(volume : Measure E4).restrict (M n)] fun x =>
      ∑ j : Fin 4, integerRotationEntry ν k j i •
        actualAd (integerLift ν ell k)⁻¹ (A n j (x₀ + integerDeck ν k (x - x₀)))) →
    (∀ n i, LocalGaugeRowsOn Uc (U n i) (P n i)
       (fun k x => r i • axisNativeStage z ρ A n k (L i x)) (a n i) ∧
       LocalNativeRowsOn Uc (a n i) (J n i)) →
    0 ≤ A₀ → 0 ≤ J₀ →
    (∀ n i k, ∀ᵐ x ∂νc, ‖a n i k x‖ ≤ A₀) →
    (∀ n i j k, MemLp (J n i j k) 6 νc ∧ lpNorm (J n i j k) 6 νc ≤ J₀) →
    0 < β → StrictMono t → Tendsto (energy ∘ t) atTop (𝓝 β) →
    ∃ O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4,
      let τ := actualFiniteDeckLift ν ell
      let p := fun g : DeckGroup ν => orbitCoverPerm (I := I) g
      let chart := orbitStageChart O c r
      let back := orbitStageBack O c r
      let T := fun i j => back j ∘ chart i
      let W := orbitStageOverlap O c r
      let V := fun i => chart i '' Uc
      let B := fun g : DeckGroup ν => deckBlocks (p g) (fun _ (_ : E4) => τ g) (0 : E4)
      let a' := fun n (i : OrbitIndex ν I) => rotatedNativeForm 0 (O i.1).symm (τ i.1) (a n i.2)
      let J' := fun n (i : OrbitIndex ν I) => rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (J n i.2)
      let h := fun n => orbitStageRelativeValue O τ c r (U n)
      let b' := fun n (i j : OrbitIndex ν I) k x => (r i.2 / r j.2) • a' n j k (T i j x)
      let K' := fun n (i j : OrbitIndex ν I) k l x => (r i.2 / r j.2) ^ 2 • J' n j k l (T i j x)
      let D := fun n i j => overlapRelativeRow (h n i j) (a' n i) (b' n i j)
      let Q := fun n i j => overlapRelativeSecondRow (h n i j) (a' n i) (b' n i j) (J' n i) (K' n i j)
      (∀ (k : ℤ) x, O (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) ∧
      (∀ k : ℤ, τ (Multiplicative.ofAdd (k : ZMod ν)) = integerLift ν ell k) ∧
      (∀ n i, ψ n '' (V i) ⊆ M n) ∧
      (∀ i, V (1,i) = L i '' Uc) ∧
      (∀ x, O 1 x = x) ∧ (∀ g d x, O (g * d) x = O g (O d x)) ∧
      (∀ i, V i = orbitCoverOpen O (fun j => Metric.ball (c j) (r j / 8)) i) ∧
      (∀ n i j, overlapRelativeW26 (W i j) (h n i j) (a' n i) (b' n i j) (J' n i) (K' n i j)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n i j, let μ := (volume : Measure E4).restrict (W i j)
        (eLpNorm (h n i j) 6 μ).toReal ≤ C ∧
        (∀ k, (eLpNorm (D n i j k) 6 μ).toReal ≤ C) ∧
        ∀ k l, (eLpNorm (Q n i j k l) 6 μ).toReal ≤ C) ∧
      ∃ (s : ℕ → ℕ) (Kex : OrbitIndex ν I × OrbitIndex ν I → ℕ → Set E4)
        (G : (i : OrbitIndex ν I × OrbitIndex ν I) → (n : ℕ) → OverlapWindowLimit (Kex i n))
        (H : OrbitIndex ν I × OrbitIndex ν I → E4 → Matrix2)
        (DL : OrbitIndex ν I × OrbitIndex ν I → Fin 4 → E4 → Matrix2)
        (hbase : OrbitIndex ν I → OrbitIndex ν I → E4 → SU2),
        StrictMono s ∧ StrictMono (t ∘ s) ∧ Tendsto (energy ∘ t ∘ s) atTop (𝓝 β) ∧
        (∀ i j, IsActualOverlapCompactExhaustion (W i j) (Kex (i,j))) ∧
        ExhaustedOverlapRowsOf (fun ij => W ij.1 ij.2) Kex
          (fun ij n => h (t (s n)) ij.1 ij.2) (fun ij n => D (t (s n)) ij.1 ij.2) G H DL ∧
        ActualCocycle V hbase ∧ NativeDeckLaw (fun g x => O g x) B ∧
        (∀ g i, MapsTo (O g) (V i) (V (p g i))) ∧
        (∀ i j, ContinuousOn (fun x => (hbase i j x : Matrix2)) (V i ∩ V j)) ∧
        (∀ i j x, x ∈ V i → x ∈ V j → (hbase i j x : Matrix2) = H (i,j) (back i x)) ∧
        ∀ g i j x, x ∈ V i → x ∈ V j →
          hbase (p g i) (p g j) (O g x) = τ g * hbase i j x * (τ g)⁻¹


open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck
  (the_actual_axis_recentering_keeps_its_literal_fundamental_deck)
open OriginalAxisRescaleCarriesItsActualMeasuredDeckRows
  (the_actual_integer_deck_rows_give_the_same_finite_inverse_action
    the_actual_axis_rescale_uses_the_identical_deck_source_at_every_actual_orbit_chart)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets (actualOrthogonalAffine)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball)
open OriginalOrbitCoulombGaugesHaveTheirActualCrossOverlap
  (the_same_actual_deck_orbit_has_its_common_native_relative_jet_on_cross_overlaps)
open OriginalOrbitOverlapJetsHaveTheirActualUniformBounds
  (the_actual_orbit_cross_overlaps_have_one_uniform_ordered_bound)
open OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
  (the_actual_expanded_orbit_overlaps_keep_one_whole_native_deck_cocycle)

set_option Elab.async false
set_option maxRecDepth 4096

private theorem image_zero_ball (R : E4 ≃ₗᵢ[ℝ] E4) (d : ℝ) :
    R '' Metric.ball (0 : E4) d = Metric.ball (0 : E4) d := by
  simpa only [LinearIsometryEquiv.coe_toIsometryEquiv, map_zero] using
    R.toIsometryEquiv.image_ball (0 : E4) d

private theorem orbit_chart_image_zero_ball {ν : ℕ} {I : Type u}
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ)
    (q : OrbitIndex ν I) (d : ℝ) :
    orbitStageChart O c r q '' Metric.ball (0 : E4) d =
      O q.1 '' ((fun x : E4 => c q.2 + r q.2 • x) '' Metric.ball (0 : E4) d) := by
  rw [Set.image_image]
  calc
    _ = orbitStageChart O c r q '' (O q.1 '' Metric.ball (0 : E4) d) := by
      rw [image_zero_ball]
    _ = _ := by
      rw [Set.image_image]
      simp only [orbitStageChart, map_add, map_smul]

private theorem affine_unit_window_image (c : E4) {r : ℝ} (hr : 0 < r) :
    (fun x : E4 => c + r • x) '' Metric.ball (0 : E4) (1 / 8) =
      Metric.ball c (r / 8) := by
  calc
    _ = (IsometryEquiv.addLeft c) '' ((fun x : E4 => r • x) '' Metric.ball 0 (1 / 8)) := by
      rw [Set.image_image]
      rfl
    _ = _ := by
      rw [Metric.smul_image_ball hr.ne', IsometryEquiv.image_ball]
      simp [Real.norm_of_nonneg hr.le, div_eq_mul_inv]

theorem the_actual_measured_orbit_charts_stay_inside_their_same_physical_windows :
    ExpectedActualMeasuredOrbitChartsStayInsideTheirSamePhysicalWindows := by
  intro ν hν I O x₀ z ρ M c r Uc ψ L L' hDeck hAxis hInvariant hOriginal
  have hExpanded (n : ℕ) (q : OrbitIndex ν I) : ψ n '' (L' q '' Uc) ⊆ M n := by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd q.1)
    have hRep : Multiplicative.ofAdd (k : ZMod ν) = q.1 := congrArg Multiplicative.ofAdd hk
    change ψ n '' (orbitStageChart O c r q '' Uc) ⊆ M n
    rw [orbit_chart_image_zero_ball]
    rintro y ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [hAxis n q.1 v, ← hRep, hDeck k]
    exact hInvariant n k (hOriginal n q.2 ⟨v, hv, rfl⟩)
  exact ⟨hExpanded, fun n k q _ hx => hInvariant n k (hExpanded n q hx)⟩

theorem the_actual_measured_axis_bubble_gives_its_same_expanded_cocycle_and_positive_limit :
    ExpectedActualMeasuredAxisBubbleGivesItsSameExpandedCocycleAndPositiveLimit := by
  intro ν ell hν I hI hEq x₀ z ρ M A c r U P a J A₀ J₀ β energy t Uc ψ L νc
    hPhysical hr hInvariant hOriginal hRows hNative hA₀ hJ₀ hValues hJets hβ ht hEnergy
  obtain ⟨O, hDeck, hLift, hOne, hMul, hLiftOne, hLiftMul, hAxis, _, _⟩ :=
    the_actual_axis_recentering_keeps_its_literal_fundamental_deck ν ell x₀ z ρ
      (fun n => ⟨(hPhysical n).1, (hPhysical n).2.1⟩)
  obtain ⟨hExpanded, _⟩ :=
    the_actual_measured_orbit_charts_stay_inside_their_same_physical_windows
      ν I O x₀ z ρ M c r hDeck hAxis hInvariant hOriginal
  have hAxisInverse (n : ℕ) (g : DeckGroup ν) (x : E4) :
      ψ n ((O g).symm x) = x₀ + (O g).symm (ψ n x - x₀) := by
    have hInverse (y : E4) : O g⁻¹ y = (O g).symm y := by
      apply (O g).injective
      rw [LinearIsometryEquiv.apply_symm_apply, ← hMul, mul_inv_cancel, hOne]
    simpa only [hInverse] using hAxis n g⁻¹ x
  let W₀ : I → Set E4 := fun _ => Uc
  have hRotBall (q : OrbitIndex ν I) : orbitCoverOpen O W₀ q = Uc :=
    image_zero_ball (O q.1) (1 / 8)
  have hOpen (i : I) : 0 < r i ∧ IsOpen (W₀ i) ∧ W₀ i ⊆ Ball :=
    ⟨hr i, Metric.isOpen_ball, Metric.ball_subset_ball (by norm_num)⟩
  have hFiniteRows (n : ℕ) :=
    the_actual_integer_deck_rows_give_the_same_finite_inverse_action
      ν ell O hDeck hLift hOne hMul hLiftOne hLiftMul x₀ (M n) (A n) (hRows n)
  have hStageRows :=
    the_actual_axis_rescale_uses_the_identical_deck_source_at_every_actual_orbit_chart
      ν ell I O x₀ z ρ M A c r W₀
      (fun n => ⟨(hPhysical n).1, (hPhysical n).2.2⟩) hAxisInverse hFiniteRows
      (fun i => ⟨(hOpen i).1, (hOpen i).2.1⟩)
      (fun n q => by
        rw [hRotBall q]
        exact hExpanded n q)
  have hSource (n : ℕ) (q : OrbitIndex ν I) :
      ∀ᵐ x ∂((volume : Measure E4).restrict (orbitCoverOpen O W₀ q)), ∀ k,
        rotatedNativeForm 0 (O q.1).symm (actualFiniteDeckLift ν ell q.1)
            (axisNativeStage z ρ A n) k (orbitStageChart O c r q x) =
          axisNativeStage z ρ A n k (orbitStageChart O c r q x) := by
    simpa only [rotatedNativeForm, actualOrthogonalAffine, sub_zero, zero_add, orbitStageChart] using
      hStageRows n q
  have hCross₀ :=
    (the_same_actual_deck_orbit_has_its_common_native_relative_jet_on_cross_overlaps
      ν ell I O c r W₀ U P (axisNativeStage z ρ A) a J hOpen hNative hSource).2
  let τ := actualFiniteDeckLift ν ell
  let T := fun i j => orbitStageBack O c r j ∘ orbitStageChart O c r i
  let W := orbitStageOverlap O c r
  let a' := fun n (i : OrbitIndex ν I) => rotatedNativeForm 0 (O i.1).symm (τ i.1) (a n i.2)
  let J' := fun n (i : OrbitIndex ν I) => rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (J n i.2)
  let h := fun n => orbitStageRelativeValue O τ c r (U n)
  let b' := fun n (i j : OrbitIndex ν I) k x => (r i.2 / r j.2) • a' n j k (T i j x)
  let K' := fun n (i j : OrbitIndex ν I) k l x => (r i.2 / r j.2)^2 • J' n j k l (T i j x)
  have hCross (n : ℕ) (i j : OrbitIndex ν I) :
      overlapRelativeW26 (W i j) (h n i j) (a' n i) (b' n i j) (J' n i) (K' n i j) := by
    have hRow := hCross₀ n i j
    simp only [hRotBall] at hRow
    exact hRow
  obtain ⟨C, hC, hBounds₀⟩ :=
    the_actual_orbit_cross_overlaps_have_one_uniform_ordered_bound
      ν ell I O c r W₀ U a J A₀ J₀ hA₀ hJ₀ hOpen
      (fun n i j => by
        simp only [hRotBall]
        exact hCross n i j) hValues hJets
  let D := fun n i j => overlapRelativeRow (h n i j) (a' n i) (b' n i j)
  let Q := fun n i j => overlapRelativeSecondRow (h n i j) (a' n i) (b' n i j) (J' n i) (K' n i j)
  have hBounds (n : ℕ) (i j : OrbitIndex ν I) :
      let μ := (volume : Measure E4).restrict (W i j)
      (eLpNorm (h n i j) 6 μ).toReal ≤ C ∧
      (∀ k, (eLpNorm (D n i j k) 6 μ).toReal ≤ C) ∧
      ∀ k l, (eLpNorm (Q n i j k l) 6 μ).toReal ≤ C := by
    have hBound := hBounds₀ n i j
    simp only [hRotBall] at hBound
    exact hBound
  obtain ⟨s, Kex, G, H, DL, hbase, hs, hts, hLimit, hEx, hGlobal,
      hCocycle, hDeckLaw, hMaps, hCont, hRead, hCov⟩ :=
    the_actual_expanded_orbit_overlaps_keep_one_whole_native_deck_cocycle
      ν ell I O c r U a J C t hr hOne hMul hLiftOne hLiftMul ht hC hCross hBounds
  have hIdentityChart (i : I) : orbitStageChart O c r (1,i) '' Uc = L i '' Uc := by
    change (fun x : E4 => O 1 (c i) + r i • x) '' Uc = (fun x : E4 => c i + r i • x) '' Uc
    rw [hOne]
  have hCover (i : OrbitIndex ν I) :
      orbitStageChart O c r i '' Uc =
        orbitCoverOpen O (fun j => Metric.ball (c j) (r j / 8)) i := by
    change orbitStageChart O c r i '' Metric.ball (0 : E4) (1 / 8) = _
    rw [orbit_chart_image_zero_ball, affine_unit_window_image (c i.2) (hr i.2)]
    rfl
  exact ⟨O, hDeck, hLift, hExpanded, hIdentityChart, hOne, hMul, hCover, hCross,
    ⟨C, hC, hBounds⟩, s, Kex, G, H, DL, hbase, hs, hts, hLimit energy β hEnergy,
    hEx, hGlobal, hCocycle, hDeckLaw, hMaps, hCont, hRead, hCov⟩

end KnotHolonomy.ProofExecution20261113.OriginalMeasuredAxisBubbleBuildsItsActualExpandedCocycle
