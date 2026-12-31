import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import KnotHolonomy.ProofExecution20261113.OriginalSmallCenteredChartsKeepTheirActualDeckDomains

noncomputable section
open Set Filter KnotHolonomy.FullContracts20261013
open scoped _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedSmallAxisChartKeepsItsAmbientDeckAction

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)

def ExpectedActualSmallCenteredCoordinatesConjugateTheSameFiniteDeck : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (c : E4) (a : ℝ),
    0 < a →
    let chart := fun x : E4 => c + a • x
    let deck := fun (h : ℤ) (x : E4) => a⁻¹ • (integerDeck ν h (chart x) - c)
    (∀ h, Isometry (deck h) ∧ Function.Bijective (deck h)) ∧
    (∀ x, deck 0 x = x) ∧
    (∀ h k x, deck (h + k) x = deck h (deck k x)) ∧
    (∀ h x, deck (h + (ν : ℤ)) x = deck h x) ∧
    (∀ h x, chart (deck h x) = integerDeck ν h (chart x)) ∧
    (∀ h x w, deck h (x + w) - deck h x = integerDeck ν h w) ∧
    (∀ h x R, deck h '' Metric.closedBall x R = Metric.closedBall (deck h x) R) ∧
    (∀ h (U : Set E4), MeasurableSet U → MeasurableSet (deck h '' U))

def ExpectedActualSelectedAxisChartsKeepTheirAmbientDeckAndPhysicalAxis : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (x₀ c : E4) (z : ℕ → E4) (scale : ℕ → ℝ) (a : ℝ),
    0 < a → (∀ n, 0 < scale n ∧ ASDGeometry.normalProjection (z n - x₀) = 0) →
    let chart := fun x : E4 => c + a • x
    let deck := fun (h : ℤ) (x : E4) => a⁻¹ • (integerDeck ν h (chart x) - c)
    let ambient := fun (h : ℤ) (x : E4) => x₀ + integerDeck ν h (x - x₀)
    let axisMap := fun n (x : E4) => z n + scale n • x
    let localMap := fun n (x : E4) => (z n + scale n • c) + (scale n * a) • x
    (∀ n x, localMap n x = axisMap n (chart x)) ∧
    (∀ n h x, localMap n (deck h x) = ambient h (localMap n x)) ∧
    (∀ n h (S : Set E4), localMap n '' (deck h '' S) = ambient h '' (localMap n '' S)) ∧
    (∀ n x, ASDGeometry.normalProjection (localMap n x - x₀) =
      scale n • ASDGeometry.normalProjection (chart x)) ∧
    (∀ n, {x : E4 | ASDGeometry.normalProjection (localMap n x - x₀) = 0} =
      {x : E4 | ASDGeometry.normalProjection (chart x) = 0}) ∧
    (ASDGeometry.normalProjection c = 0 → ∀ h x, deck h x = integerDeck ν h x)


set_option Elab.async false
set_option maxRecDepth 4096

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (DeckGroup the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open OriginalSmallCenteredChartsKeepTheirActualDeckDomains
  (the_actual_small_axis_local_rescale_intertwines_the_same_integer_deck)
open private affine_normal_projection from
  KnotHolonomy.ProofExecution20261113.OriginalSmallCenteredChartsKeepTheirActualDeckDomains

private theorem affine_chart_injective (c : E4) (a : ℝ) (ha : 0 < a) :
    Function.Injective (fun x : E4 => c + a • x) := by
  intro x y hxy
  have hScale : a • x = a • y := add_left_cancel hxy
  have hUnscale := congrArg (fun v : E4 => a⁻¹ • v) hScale
  simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using hUnscale

theorem the_same_actual_small_centered_coordinates_conjugate_the_finite_deck :
    ExpectedActualSmallCenteredCoordinatesConjugateTheSameFiniteDeck := by
  intro ν hν c a ha chart deck
  obtain ⟨O, hSpatial, _, _, hOne, hMul, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν 0
  let index (h : ℤ) : DeckGroup ν := Multiplicative.ofAdd (h : ZMod ν)
  have hRead (h : ℤ) (x : E4) : O (index h) x = integerDeck ν h x := hSpatial h x
  have hIndexZero : index 0 = 1 := by simp [index]
  have hIndexAdd (h k : ℤ) : index (h + k) = index h * index k := by
    change ((h + k : ℤ) : ZMod ν) = (h : ZMod ν) + (k : ZMod ν)
    exact Int.cast_add h k
  have hIndexPeriod (h : ℤ) : index (h + (ν : ℤ)) = index h := by
    simp only [index, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  have hChart (h : ℤ) (x : E4) : chart (deck h x) = integerDeck ν h (chart x) := by
    change c + a • (a⁻¹ • (integerDeck ν h (chart x) - c)) = _
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    abel
  let shift (h : ℤ) : E4 := a⁻¹ • (O (index h) c - c)
  have hAffine (h : ℤ) (x : E4) : deck h x = shift h + O (index h) x := by
    change a⁻¹ • (integerDeck ν h (c + a • x) - c) = _
    rw [← hRead, map_add, map_smul]
    have hReorder : O (index h) c + a • O (index h) x - c =
        (O (index h) c - c) + a • O (index h) x := by abel
    simp only [shift, hReorder, smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  let iso (h : ℤ) : E4 ≃ᵢ E4 :=
    (O (index h)).toIsometryEquiv.trans (IsometryEquiv.addLeft (shift h))
  have hIso (h : ℤ) : ⇑(iso h) = deck h := by
    funext x
    change shift h + O (index h) x = deck h x
    exact (hAffine h x).symm
  have hInj : Function.Injective chart := affine_chart_injective c a ha
  refine ⟨?_, ?_, ?_, ?_, hChart, ?_, ?_, ?_⟩
  · intro h
    rw [← hIso h]
    exact ⟨(iso h).isometry, (iso h).bijective⟩
  · intro x
    apply hInj
    rw [hChart, ← hRead, hIndexZero, hOne]
  · intro h k x
    apply hInj
    simp only [hChart, ← hRead, hIndexAdd, hMul]
  · intro h x
    apply hInj
    simp only [hChart, ← hRead, hIndexPeriod]
  · intro h x w
    rw [hAffine, hAffine, map_add, ← hRead]
    abel
  · intro h x R
    rw [← hIso h]
    exact (iso h).image_closedBall x R
  · intro h U hU
    rw [← hIso h]
    exact (iso h).toHomeomorph.measurableEmbedding.measurableSet_image' hU

theorem the_same_actual_selected_axis_charts_keep_their_ambient_deck_and_physical_axis :
    ExpectedActualSelectedAxisChartsKeepTheirAmbientDeckAndPhysicalAxis := by
  intro ν hν x₀ c z scale a ha hAxis chart deck ambient axisMap localMap
  obtain ⟨_, _, _, _, hChart, _⟩ :=
    the_same_actual_small_centered_coordinates_conjugate_the_finite_deck ν c a ha
  have hLocal (n : ℕ) (x : E4) : localMap n x = axisMap n (chart x) := by
    simp only [localMap, axisMap, chart, smul_add, smul_smul, add_assoc]
  have hAxisDeck (n : ℕ) (h : ℤ) (x : E4) :
      axisMap n (integerDeck ν h x) = ambient h (axisMap n x) := by
    simpa only [axisMap, ambient, smul_zero, add_zero, mul_one] using
      (the_actual_small_axis_local_rescale_intertwines_the_same_integer_deck
        ν x₀ (z n) 0 (scale n) 1 (hAxis n).2 (map_zero _)).2.2 h x
  have hAmbient (n : ℕ) (h : ℤ) (x : E4) :
      localMap n (deck h x) = ambient h (localMap n x) := by
    calc
      localMap n (deck h x) = axisMap n (chart (deck h x)) := hLocal n (deck h x)
      _ = axisMap n (integerDeck ν h (chart x)) := congrArg (axisMap n) (hChart h x)
      _ = ambient h (axisMap n (chart x)) := hAxisDeck n h (chart x)
      _ = ambient h (localMap n x) := congrArg (ambient h) (hLocal n x).symm
  have hNormal (n : ℕ) (x : E4) :
      ASDGeometry.normalProjection (localMap n x - x₀) =
        scale n • ASDGeometry.normalProjection (chart x) := by
    rw [hLocal]
    exact affine_normal_projection x₀ (z n) (chart x) (scale n) (hAxis n).2
  refine ⟨hLocal, hAmbient, ?_, hNormal, ?_, ?_⟩
  · intro n h S
    simp only [Set.image_image]
    exact congrArg (fun f : E4 → E4 => f '' S) (funext (hAmbient n h))
  · intro n
    ext x
    change ASDGeometry.normalProjection (localMap n x - x₀) = 0 ↔
      ASDGeometry.normalProjection (chart x) = 0
    simp only [hNormal, smul_eq_zero, (hAxis n).1.ne', false_or]
  · intro hc h x
    have hLinearChart : chart (integerDeck ν h x) = integerDeck ν h (chart x) := by
      simpa only [chart, one_smul, zero_add, one_mul, sub_zero] using
        (the_actual_small_axis_local_rescale_intertwines_the_same_integer_deck
          ν 0 0 c 1 a (by simp) hc).2.2 h x
    exact affine_chart_injective c a ha ((hChart h x).trans hLinearChart.symm)

end KnotHolonomy.ProofExecution20261113.OriginalSelectedSmallAxisChartKeepsItsAmbientDeckAction
