import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasItsActualPolarOverlapData

noncomputable section
open Set MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombStagesKeepTheirActualPhysicalCocycles

universe u
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck (orbitCoverPerm orbitCoverGauge)
open OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
  (OrbitIndex orbitStageChart orbitStageBack orbitStageOverlap orbitStageRelativeValue)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (ActualCocycle)

def ExpectedActualStoredOrbitChartsGiveTheirSameMeasuredHomeomorphisms : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (I : Type u)
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ),
    (∀ i, 0 < r i) →
    let U := Metric.ball (0 : E4) (1 / 8)
    let V := fun i => orbitStageChart O c r i '' U
    ∃ φ : OrbitIndex ν I → E4 ≃ₜ E4,
      (∀ i, (φ i : E4 → E4) = orbitStageChart O c r i ∧
        ((φ i).symm : E4 → E4) = orbitStageBack O c r i) ∧
      (∀ i, IsOpen (V i) ∧ Measure.QuasiMeasurePreserving (φ i).symm volume volume) ∧
      ∀ ij : OrbitIndex ν I × OrbitIndex ν I,
        (φ ij.1) ⁻¹' (V ij.1 ∩ V ij.2) = orbitStageOverlap O c r ij.1 ij.2

def ExpectedActualStoredPhysicalStageCocyclesKeepTheirOriginalDeckAndRelativeValues : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u)
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ) (u : ℕ → I → E4 → SU2),
    (∀ i, 0 < r i) → (∀ g d x, O (g * d) x = O g (O d x)) →
    let τ := actualFiniteDeckLift ν ell
    let p := fun g : DeckGroup ν => orbitCoverPerm (I := I) g
    let U := Metric.ball (0 : E4) (1 / 8)
    let V := fun i => orbitStageChart O c r i '' U
    let back := orbitStageBack O c r
    let s := fun n i x => orbitCoverGauge O τ (u n) i (back i x)
    let g := fun n i j x => s n i x * (s n j x)⁻¹
    (∀ n, ActualCocycle V (g n)) ∧
    (∀ a, Continuous (O a) ∧ Measure.QuasiMeasurePreserving (O a) volume volume) ∧
    (∀ a i, MapsTo (O a) (V i) (V (p a i))) ∧
    (∀ a n i j x, g n (p a i) (p a j) (O a x) = τ a * g n i j x * (τ a)⁻¹) ∧
    ∀ n i j x, (g n i j (orbitStageChart O c r i x) : Matrix2) =
      orbitStageRelativeValue O τ c r (u n) i j x


open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_measure_has_its_fourth_power_factor)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets
  (actualOrthogonalAffine the_actual_orthogonal_affine_keeps_its_own_restricted_volume)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open private affine_inverse_read from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
open private affineHomeomorph from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass
open private orbit_inverse_after_action from
  KnotHolonomy.ProofExecution20261113.OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck
open private orbitBack_chart orbitRotation_mem_ball from
  KnotHolonomy.ProofExecution20261113.OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle

set_option Elab.async false
set_option maxRecDepth 4096

private theorem positive_affine_quasiMeasurePreserving (z : E4) (a : ℝ) (ha : 0 < a) :
    Measure.QuasiMeasurePreserving (fun x : E4 => z + a • x) volume volume := by
  let e := affineHomeomorph z a ha.ne'
  have hImage : (fun x : E4 => z + a • x) '' (Set.univ : Set E4) = Set.univ := by
    change e '' Set.univ = Set.univ
    rw [Set.image_univ, Set.range_eq_univ.mpr e.surjective]
  obtain ⟨hMeas, _, hMap, _⟩ := the_actual_affine_overlap_measure_has_its_fourth_power_factor
    z a Set.univ ha MeasurableSet.univ
  refine ⟨hMeas.measurable, ?_⟩
  rw [Measure.restrict_univ, hImage, Measure.restrict_univ] at hMap
  rw [hMap]
  exact Measure.absolutelyContinuous_of_le_smul le_rfl

theorem the_actual_stored_orbit_charts_give_their_same_measured_homeomorphisms :
    ExpectedActualStoredOrbitChartsGiveTheirSameMeasuredHomeomorphisms.{u} := by
  intro ν _hν I O c r hr U V
  let φ (i : OrbitIndex ν I) := affineHomeomorph (O i.1 (c i.2)) (r i.2) (hr i.2).ne'
  have hChartRead (i : OrbitIndex ν I) : (φ i : E4 → E4) = orbitStageChart O c r i := rfl
  have hBackRead (i : OrbitIndex ν I) : ((φ i).symm : E4 → E4) = orbitStageBack O c r i :=
    affine_inverse_read (O i.1 (c i.2)) (r i.2) (hr i.2)
  have hDomain (i : OrbitIndex ν I) : V i = (φ i).symm ⁻¹' U := by
    change (φ i) '' U = (φ i).symm ⁻¹' U
    exact (φ i).image_eq_preimage_symm U
  refine ⟨φ, fun i => ⟨hChartRead i, hBackRead i⟩, ?_, ?_⟩
  · intro i
    refine ⟨hDomain i ▸ Metric.isOpen_ball.preimage (φ i).symm.continuous, ?_⟩
    have hBack : ((φ i).symm : E4 → E4) =
        fun x => -(r i.2)⁻¹ • O i.1 (c i.2) + (r i.2)⁻¹ • x := by
      rw [hBackRead i]
      funext x
      unfold orbitStageBack
      rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
    rw [hBack]
    exact positive_affine_quasiMeasurePreserving _ _ (inv_pos.mpr (hr i.2))
  · intro ij
    rw [hDomain ij.1, hDomain ij.2]
    ext x
    unfold orbitStageOverlap
    rw [← hBackRead ij.2, ← hChartRead ij.1]
    simp only [U, Set.mem_preimage, Set.mem_inter_iff, Function.comp_apply, Homeomorph.symm_apply_apply]

theorem the_actual_stored_physical_stage_cocycles_keep_their_original_deck_and_relative_values :
    ExpectedActualStoredPhysicalStageCocyclesKeepTheirOriginalDeckAndRelativeValues.{u} := by
  intro ν ell _hν I O c r u hr hMul τ p U V back s g
  obtain ⟨_, _, _, _, _, _, _, _, hLiftMul, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
  have hChart (a : DeckGroup ν) (i : OrbitIndex ν I) (x : E4) :
      orbitStageChart O c r (p a i) (O a x) = O a (orbitStageChart O c r i x) := by
    change O (a * i.1) (c i.2) + r i.2 • O a x =
      O a (O i.1 (c i.2) + r i.2 • x)
    rw [hMul, map_add, map_smul]
  have hBack (a : DeckGroup ν) (i : OrbitIndex ν I) (x : E4) :
      back (p a i) (O a x) = O a (back i x) := by
    change (r i.2)⁻¹ • (O a x - O (a * i.1) (c i.2)) =
      O a ((r i.2)⁻¹ • (x - O i.1 (c i.2)))
    rw [hMul, map_smul, map_sub]
  have hGauge (a : DeckGroup ν) (n : ℕ) (i : OrbitIndex ν I) (x : E4) :
      s n (p a i) (O a x) = τ a * s n i x * (τ a)⁻¹ := by
    change orbitCoverGauge O τ (u n) (p a i) (back (p a i) (O a x)) =
      τ a * orbitCoverGauge O τ (u n) i (back i x) * (τ a)⁻¹
    rw [hBack]
    change τ (a * i.1) * u n i.2 ((O (a * i.1)).symm (O a (back i x))) * (τ (a * i.1))⁻¹ =
      τ a * (τ i.1 * u n i.2 ((O i.1).symm (back i x)) * (τ i.1)⁻¹) * (τ a)⁻¹
    rw [orbit_inverse_after_action O hMul, show τ (a * i.1) = τ a * τ i.1 from hLiftMul a i.1]
    group
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    constructor
    · intro i x _
      exact mul_inv_cancel (s n i x)
    · intro i j k x _ _ _
      change (s n i x * (s n j x)⁻¹) * (s n j x * (s n k x)⁻¹) = s n i x * (s n k x)⁻¹
      group
  · intro a
    refine ⟨(O a).continuous, ?_⟩
    have hMeasure := (the_actual_orthogonal_affine_keeps_its_own_restricted_volume
      0 (O a) Set.univ MeasurableSet.univ).2.1.quasiMeasurePreserving
    have hRotation : actualOrthogonalAffine 0 (O a) = (O a : E4 → E4) := by
      funext x
      exact zero_add (O a x)
    rwa [hRotation] at hMeasure
  · intro a i x hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨O a y, orbitRotation_mem_ball O a hy, hChart a i y⟩
  · intro a n i j x
    simp only [g, hGauge]
    group
  · intro n i j x
    change ((orbitCoverGauge O τ (u n) i (back i (orbitStageChart O c r i x)) *
      (orbitCoverGauge O τ (u n) j (back j (orbitStageChart O c r i x)))⁻¹ : SU2) : Matrix2) =
      orbitStageRelativeValue O τ c r (u n) i j x
    rw [show back i (orbitStageChart O c r i x) = x from orbitBack_chart O c r hr i x]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombStagesKeepTheirActualPhysicalCocycles
