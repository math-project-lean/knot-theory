import KnotHolonomy.ProofExecution20261113.OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck
import KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsActualOpenCocycle
import KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeKeepsItsActualOrthogonalJets

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck (orbitCoverPerm orbitCoverGauge)
open OriginalCoulombAtlasHasItsActualAffineOverlapJets (actualAtlasCoordinateTransition)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow overlapRelativeW26)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (ActualCocycle deckBlocks)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison (NativeDeckLaw)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets (rotatedNativeForm rotatedNativeOrderedJet)

abbrev OrbitIndex (ν : ℕ) (I : Type u) := DeckGroup ν × I

def orbitStageChart {ν : ℕ} {I : Type u} (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (c : I → E4) (r : I → ℝ) (q : OrbitIndex ν I) (x : E4) : E4 :=
  O q.1 (c q.2) + r q.2 • x

def orbitStageBack {ν : ℕ} {I : Type u} (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (c : I → E4) (r : I → ℝ) (q : OrbitIndex ν I) (x : E4) : E4 :=
  (r q.2)⁻¹ • (x - O q.1 (c q.2))

def orbitStageOverlap {ν : ℕ} {I : Type u} (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (c : I → E4) (r : I → ℝ) (i j : OrbitIndex ν I) : Set E4 :=
  let U := Metric.ball (0 : E4) (1 / 8)
  U ∩ (orbitStageBack O c r j ∘ orbitStageChart O c r i) ⁻¹' U

def orbitStageRelativeValue {ν : ℕ} {I : Type u} (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (τ : DeckGroup ν → SU2) (c : I → E4) (r : I → ℝ)
    (U : I → E4 → SU2) (i j : OrbitIndex ν I) : E4 → Matrix2 :=
  overlapGaugeValue (orbitCoverGauge O τ U i)
    (orbitCoverGauge O τ U j ∘ orbitStageBack O c r j ∘ orbitStageChart O c r i)

def ExpectedActualOrbitStageChartKeepsItsLiteralRelativeDeckAction : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (c : I → E4) (r : I → ℝ) (U : I → E4 → SU2),
    let τ := actualFiniteDeckLift ν ell
    let p := fun g : DeckGroup ν => orbitCoverPerm (I := I) g
    let chart := orbitStageChart O c r
    let back := orbitStageBack O c r
    let W := orbitStageOverlap O c r
    let h := orbitStageRelativeValue O τ c r U
    (∀ i, 0 < r i) → (∀ x, O 1 x = x) → (∀ g d x, O (g * d) x = O g (O d x)) →
    τ 1 = 1 → (∀ g d, τ (g * d) = τ g * τ d) →
    (∀ g i x, chart (p g i) (O g x) = O g (chart i x) ∧
      back (p g i) (O g x) = O g (back i x)) ∧
    (∀ i j, IsOpen (W i j)) ∧ (∀ g i j, MapsTo (O g) (W i j) (W (p g i) (p g j))) ∧
    (∀ i x, h i i x = 1) ∧
    (∀ i j k x, h i j x * h j k (back j (chart i x)) = h i k x) ∧
    ∀ g i j x, h (p g i) (p g j) (O g x) =
      (τ g : Matrix2) * h i j x * (↑((τ g)⁻¹ : SU2) : Matrix2)

def ExpectedActualExhaustedOrbitLimitsRetainTheirPointwiseDeckAction : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (W : OrbitIndex ν I × OrbitIndex ν I → Set E4)
    (K : OrbitIndex ν I × OrbitIndex ν I → ℕ → Set E4),
    let τ := actualFiniteDeckLift ν ell
    let p := fun g : DeckGroup ν => orbitCoverPerm (I := I) g
    (∀ i, IsOpen (W i) ∧ IsActualOverlapCompactExhaustion (W i) (K i)) →
    (∀ g i j, MapsTo (O g) (W (i,j)) (W (p g i,p g j))) →
    ∀ (h : (OrbitIndex ν I × OrbitIndex ν I) → ℕ → E4 → Matrix2)
      (D : (OrbitIndex ν I × OrbitIndex ν I) → ℕ → Fin 4 → E4 → Matrix2)
      (L : (i : OrbitIndex ν I × OrbitIndex ν I) → (n : ℕ) → OverlapWindowLimit (K i n))
      (hLim : (OrbitIndex ν I × OrbitIndex ν I) → E4 → Matrix2)
      (DLim : (OrbitIndex ν I × OrbitIndex ν I) → Fin 4 → E4 → Matrix2),
      ExhaustedOverlapRowsOf W K h D L hLim DLim →
      (∀ n g i j x, x ∈ W (i,j) → h (p g i,p g j) n (O g x) =
        (τ g : Matrix2) * h (i,j) n x * (↑((τ g)⁻¹ : SU2) : Matrix2)) →
      ∀ g i j x, x ∈ W (i,j) → hLim (p g i,p g j) (O g x) =
        (τ g : Matrix2) * hLim (i,j) x * (↑((τ g)⁻¹ : SU2) : Matrix2)

def ExpectedActualOrbitCocycleUsesItsIdenticalOpenBaseAndDeckLift : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (c : I → E4) (r : I → ℝ) (H : OrbitIndex ν I × OrbitIndex ν I → E4 → Matrix2),
    let τ := actualFiniteDeckLift ν ell
    let p := fun g : DeckGroup ν => orbitCoverPerm (I := I) g
    let chart := orbitStageChart O c r
    let back := orbitStageBack O c r
    let W := orbitStageOverlap O c r
    let V := fun i => chart i '' Metric.ball (0 : E4) (1 / 8)
    (∀ i, 0 < r i) → (∀ g i x, back (p g i) (O g x) = O g (back i x)) →
    (∀ g i, MapsTo (O g) (V i) (V (p g i))) →
    (∀ i j, ContinuousOn (H (i,j)) (W i j)) →
    (∀ i j x, x ∈ W i j → H (i,j) x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ i x, x ∈ W i i → H (i,i) x = 1) →
    (∀ i j k x, x ∈ W i j → back j (chart i x) ∈ W j k → x ∈ W i k →
      H (i,j) x * H (j,k) (back j (chart i x)) = H (i,k) x) →
    (∀ g i j x, x ∈ W i j → H (p g i,p g j) (O g x) =
      (τ g : Matrix2) * H (i,j) x * (↑((τ g)⁻¹ : SU2) : Matrix2)) →
    (∀ i, V i = Metric.ball (O i.1 (c i.2)) (r i.2 / 8)) ∧
    (∀ i j, chart i '' W i j = V i ∩ V j) ∧
    ∃ hbase : OrbitIndex ν I → OrbitIndex ν I → E4 → SU2,
      ActualCocycle V hbase ∧
      (∀ i j, ContinuousOn (fun x => (hbase i j x : Matrix2)) (V i ∩ V j)) ∧
      (∀ i j x, x ∈ V i → x ∈ V j → (hbase i j x : Matrix2) = H (i,j) (back i x)) ∧
      ∀ g i j x, x ∈ V i → x ∈ V j →
        hbase (p g i) (p g j) (O g x) = τ g * hbase i j x * (τ g)⁻¹

def ExpectedActualExpandedOrbitOverlapsKeepOneWholeNativeDeckCocycle : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) [Fintype I] [DecidableEq I]
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ)
    (U : ℕ → I → E4 → SU2) (a : ℕ → I → Fin 4 → E4 → V)
    (J : ℕ → I → Fin 4 → Fin 4 → E4 → V) (M : ℝ) (t : ℕ → ℕ),
    let τ := actualFiniteDeckLift ν ell
    let p := fun g : DeckGroup ν => orbitCoverPerm (I := I) g
    let chart := orbitStageChart O c r
    let back := orbitStageBack O c r
    let T := fun i j => back j ∘ chart i
    let W := orbitStageOverlap O c r
    let V := fun i => chart i '' Metric.ball (0 : E4) (1 / 8)
    let B := fun g : DeckGroup ν => deckBlocks (p g) (fun _ (_ : E4) => τ g) (0 : E4)
    let a' := fun n (i : OrbitIndex ν I) => rotatedNativeForm 0 (O i.1).symm (τ i.1) (a n i.2)
    let J' := fun n (i : OrbitIndex ν I) => rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (J n i.2)
    let h := fun n => orbitStageRelativeValue O τ c r (U n)
    let b' := fun n (i j : OrbitIndex ν I) k x => (r i.2 / r j.2) • a' n j k (T i j x)
    let K' := fun n (i j : OrbitIndex ν I) k l x => (r i.2 / r j.2) ^ 2 • J' n j k l (T i j x)
    let D := fun n i j => overlapRelativeRow (h n i j) (a' n i) (b' n i j)
    let Q := fun n i j => overlapRelativeSecondRow (h n i j) (a' n i) (b' n i j) (J' n i) (K' n i j)
    (∀ i, 0 < r i) → (∀ x, O 1 x = x) → (∀ g d x, O (g * d) x = O g (O d x)) →
    τ 1 = 1 → (∀ g d, τ (g * d) = τ g * τ d) → StrictMono t → 0 ≤ M →
    (∀ n i j, overlapRelativeW26 (W i j) (h n i j) (a' n i) (b' n i j) (J' n i) (K' n i j)) →
    (∀ n i j, let μ := (volume : Measure E4).restrict (W i j)
      (eLpNorm (h n i j) 6 μ).toReal ≤ M ∧
      (∀ k, (eLpNorm (D n i j k) 6 μ).toReal ≤ M) ∧
      ∀ k l, (eLpNorm (Q n i j k l) 6 μ).toReal ≤ M) →
    ∃ (s : ℕ → ℕ) (Kex : OrbitIndex ν I × OrbitIndex ν I → ℕ → Set E4)
      (L : (i : OrbitIndex ν I × OrbitIndex ν I) → (n : ℕ) → OverlapWindowLimit (Kex i n))
      (H : OrbitIndex ν I × OrbitIndex ν I → E4 → Matrix2)
      (Dlim : OrbitIndex ν I × OrbitIndex ν I → Fin 4 → E4 → Matrix2)
      (hbase : OrbitIndex ν I → OrbitIndex ν I → E4 → SU2),
      StrictMono s ∧ StrictMono (t ∘ s) ∧
      (∀ (f : ℕ → ℝ) (β : ℝ), Tendsto (f ∘ t) atTop (𝓝 β) → Tendsto (f ∘ t ∘ s) atTop (𝓝 β)) ∧
      (∀ i j, IsActualOverlapCompactExhaustion (W i j) (Kex (i,j))) ∧
      ExhaustedOverlapRowsOf (fun i => W i.1 i.2) Kex
        (fun i n => h (t (s n)) i.1 i.2) (fun i n => D (t (s n)) i.1 i.2) L H Dlim ∧
      ActualCocycle V hbase ∧ NativeDeckLaw (fun g x => O g x) B ∧
      (∀ g i, MapsTo (O g) (V i) (V (p g i))) ∧
      (∀ i j, ContinuousOn (fun x => (hbase i j x : Matrix2)) (V i ∩ V j)) ∧
      (∀ i j x, x ∈ V i → x ∈ V j → (hbase i j x : Matrix2) = H (i,j) (back i x)) ∧
      ∀ g i j x, x ∈ V i → x ∈ V j →
        hbase (p g i) (p g j) (O g x) = τ g * hbase i j x * (τ g)⁻¹



open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck
  (the_actual_deck_orbit_transitions_keep_their_literal_lifts_and_blocks)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (the_actual_open_overlap_has_its_own_compact_exhaustion
    the_actual_overlap_jets_have_one_subsequence_on_their_whole_exhaustions
    the_actual_exhausted_overlap_limits_keep_the_whole_literal_affine_cocycle)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (onAmbient the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet
    the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets
  (actualOrthogonalAffine the_actual_orthogonal_affine_keeps_its_own_restricted_volume)
open private orbit_inverse_after_action from
  KnotHolonomy.ProofExecution20261113.OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck
open private window_rep_restrict window_ambient_tendsto from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open private actual_base_cocycle from
  KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsActualOpenCocycle

set_option Elab.async false
set_option maxRecDepth 4096

private theorem orbitBack_chart {ν : ℕ} {I : Type u}
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (i : OrbitIndex ν I) (x : E4) :
    orbitStageBack O c r i (orbitStageChart O c r i x) = x := by
  unfold orbitStageBack orbitStageChart
  rw [show O i.1 (c i.2) + r i.2 • x - O i.1 (c i.2) = r i.2 • x by abel,
    smul_smul, inv_mul_cancel₀ (hr i.2).ne', one_smul]

private theorem orbitRotation_mem_ball {ν : ℕ}
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (g : DeckGroup ν) {x : E4}
    (hx : x ∈ Metric.ball (0 : E4) (1 / 8)) :
    O g x ∈ Metric.ball (0 : E4) (1 / 8) := by
  simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hx

theorem the_actual_orbit_stage_chart_keeps_its_literal_relative_deck_action :
    ExpectedActualOrbitStageChartKeepsItsLiteralRelativeDeckAction.{u} := by
  intro ν ell hν I O c r U τ p chart back W h hr _hOne hMul _hLiftOne hLiftMul
  have hChart (g : DeckGroup ν) (i : OrbitIndex ν I) (x : E4) :
      chart (p g i) (O g x) = O g (chart i x) := by
    change O (g * i.1) (c i.2) + r i.2 • O g x = O g (O i.1 (c i.2) + r i.2 • x)
    rw [hMul, map_add, map_smul]
  have hBack (g : DeckGroup ν) (i : OrbitIndex ν I) (x : E4) :
      back (p g i) (O g x) = O g (back i x) := by
    change (r i.2)⁻¹ • (O g x - O (g * i.1) (c i.2)) = O g ((r i.2)⁻¹ • (x - O i.1 (c i.2)))
    rw [hMul, map_smul, map_sub]
  have hGauge (g : DeckGroup ν) (i : OrbitIndex ν I) (x : E4) :
      orbitCoverGauge O τ U (p g i) (O g x) =
        τ g * orbitCoverGauge O τ U i x * (τ g)⁻¹ := by
    change τ (g * i.1) * U i.2 ((O (g * i.1)).symm (O g x)) * (τ (g * i.1))⁻¹ =
      τ g * (τ i.1 * U i.2 ((O i.1).symm x) * (τ i.1)⁻¹) * (τ g)⁻¹
    rw [orbit_inverse_after_action O hMul, hLiftMul]
    group
  refine ⟨fun g i x => ⟨hChart g i x, hBack g i x⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hCont : Continuous (back j ∘ chart i) := by
      dsimp [back, chart, orbitStageBack, orbitStageChart, Function.comp_def]
      fun_prop
    exact Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hCont)
  · intro g i j x hx
    change x ∈ Metric.ball (0 : E4) (1 / 8) ∧ back j (chart i x) ∈ Metric.ball (0 : E4) (1 / 8) at hx
    change O g x ∈ Metric.ball (0 : E4) (1 / 8) ∧
      back (p g j) (chart (p g i) (O g x)) ∈ Metric.ball (0 : E4) (1 / 8)
    rw [hChart, hBack]
    exact ⟨orbitRotation_mem_ball O g hx.1, orbitRotation_mem_ball O g hx.2⟩
  · intro i x
    change ((orbitCoverGauge O τ U i x * (orbitCoverGauge O τ U i (back i (chart i x)))⁻¹ : SU2) :
      Matrix2) = 1
    have hInv : back i (chart i x) = x := orbitBack_chart O c r hr i x
    rw [hInv, mul_inv_cancel]
    rfl
  · intro i j k x
    let G := orbitCoverGauge O τ U
    have he : (G i x * (G j (back j (chart i x)))⁻¹) *
        (G j (back j (chart i x)) * (G k (back k (chart j (back j (chart i x)))))⁻¹) =
        G i x * (G k (back k (chart i x)))⁻¹ := by
      have hInv (y : E4) : chart j (back j y) = y := by
        change O j.1 (c j.2) + r j.2 • ((r j.2)⁻¹ • (y - O j.1 (c j.2))) = y
        rw [smul_smul, mul_inv_cancel₀ (hr j.2).ne', one_smul]
        abel
      rw [hInv]
      group
    exact congrArg (fun z : SU2 => (z : Matrix2)) he
  · intro g i j x
    let G := orbitCoverGauge O τ U
    have he : G (p g i) (O g x) *
        (G (p g j) (back (p g j) (chart (p g i) (O g x))))⁻¹ =
        τ g * (G i x * (G j (back j (chart i x)))⁻¹) * (τ g)⁻¹ := by
      rw [hChart, hBack]
      change orbitCoverGauge O τ U (p g i) (O g x) *
        (orbitCoverGauge O τ U (p g j) (O g (back j (chart i x))))⁻¹ =
        τ g * (G i x * (G j (back j (chart i x)))⁻¹) * (τ g)⁻¹
      rw [hGauge, hGauge]
      change (τ g * G i x * (τ g)⁻¹) * (τ g * G j (back j (chart i x)) * (τ g)⁻¹)⁻¹ =
        τ g * (G i x * (G j (back j (chart i x)))⁻¹) * (τ g)⁻¹
      group
    exact congrArg (fun z : SU2 => (z : Matrix2)) he

theorem the_actual_exhausted_orbit_limits_retain_their_pointwise_deck_action :
    ExpectedActualExhaustedOrbitLimitsRetainTheirPointwiseDeckAction.{u} := by
  intro ν ell hν I O W K τ p hW hMap h D L H DL hRows hDeck g i j x hx
  let ij := (i, j)
  let ij' := (p g i, p g j)
  let R : E4 → E4 := O g
  let C (A : Matrix2) : Matrix2 := (τ g : Matrix2) * A * (↑((τ g)⁻¹ : SU2) : Matrix2)
  have hR : Continuous R := (O g).continuous
  have hC : Continuous C := (continuous_const.mul continuous_id).mul continuous_const
  obtain ⟨n, hn⟩ := (hW ij).2.2 x hx
  obtain ⟨n', hn'⟩ := (hW ij').2.2 (R x) (hMap g i j hx)
  let U := interior (K ij n) ∩ R ⁻¹' interior (K ij' n')
  have hOpenU : IsOpen U := isOpen_interior.inter (isOpen_interior.preimage hR)
  have hU : U ⊆ K ij n := fun _ hy => interior_subset hy.1
  have hRO : MapsTo R U (interior (K ij' n')) := fun _ hy => hy.2
  have hUx : x ∈ U := ⟨hn, hn'⟩
  have hUW : U ⊆ W ij := hU.trans ((hW ij).2.1 n).2.1
  have hLinear : actualOrthogonalAffine 0 (O g) = R := by
    funext y
    exact zero_add (O g y)
  have hRotation := the_actual_orthogonal_affine_keeps_its_own_restricted_volume
    0 (O g) (interior (K ij' n')) isOpen_interior.measurableSet
  have hEmb : MeasurableEmbedding R := hLinear ▸ hRotation.1
  have hPres : MeasurePreserving R (volume.restrict (R ⁻¹' interior (K ij' n')))
      (volume.restrict (interior (K ij' n'))) := by
    simpa only [hLinear] using hRotation.2.2.1
  obtain ⟨hLocal, _, _, hEq, _⟩ := hRows
  have hStage (m : ℕ) :
      onAmbient ((L ij' n').rep m) (R x) = C (onAmbient ((L ij n).rep m) x) := by
    obtain ⟨hAE, hCont⟩ := window_rep_restrict ((hW ij).2.1 n).1 hU ((hLocal ij n).1 m)
    obtain ⟨hAE', hCont'⟩ := window_rep_restrict ((hW ij').2.1 n').1
      (U := interior (K ij' n')) interior_subset ((hLocal ij' n').1 m)
    have hPull : ∀ᵐ y ∂(volume : Measure E4).restrict U,
        onAmbient ((L ij' n').rep m) (R y) = h ij' m (R y) := by
      apply ae_mono (Measure.restrict_mono hRO le_rfl)
      have hAEMap : ∀ᵐ y ∂Measure.map R ((volume : Measure E4).restrict (R ⁻¹' interior (K ij' n'))),
          onAmbient ((L ij' n').rep m) y = h ij' m y := hPres.map_eq.symm ▸ hAE'
      exact (hEmb.ae_map_iff (p := fun y => onAmbient ((L ij' n').rep m) y = h ij' m y)).mp hAEMap
    apply the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values
      U _ _ hOpenU (hCont'.comp hR.continuousOn hRO) (hC.comp_continuousOn hCont) _ hUx
    filter_upwards [hPull, hAE, ae_restrict_mem hOpenU.measurableSet] with y hy' hy hyU
    change onAmbient ((L ij' n').rep m) (R y) = C (onAmbient ((L ij n).rep m) y)
    rw [hy', hy]
    exact hDeck m g i j y (hUW hyU)
  have hLim := window_ambient_tendsto (hLocal ij n).2.2.1 (hU hUx)
  have hLim' := window_ambient_tendsto (hLocal ij' n').2.2.1 (interior_subset hn')
  have hLimitValue := tendsto_nhds_unique_of_forall hLim'
    (hC.continuousAt.tendsto.comp hLim) hStage
  change H ij' (R x) = C (H ij x)
  rw [← hEq ij' n' hn', ← hEq ij n hn]
  exact hLimitValue

theorem the_actual_orbit_cocycle_uses_its_identical_open_base_and_deck_lift :
    ExpectedActualOrbitCocycleUsesItsIdenticalOpenBaseAndDeckLift.{u} := by
  intro ν ell hν I O c r H τ p chart back W V hr hBack hImageDeck hCont hSpecial hUnit hTriple hDeck
  obtain ⟨hBall, hImage, hbase, hActual, hContinuous, hBaseRead, _⟩ :=
    actual_base_cocycle (fun i : OrbitIndex ν I => O i.1 (c i.2)) (fun i => r i.2)
      (fun i => hr i.2) H hCont hSpecial hUnit hTriple
  refine ⟨hBall, fun i j => (hImage i j).2, hbase, hActual, hContinuous, hBaseRead, ?_⟩
  intro g i j x hi hj
  have hW : back i x ∈ W i j := by
    have hx : x ∈ V i ∩ V j := ⟨hi, hj⟩
    have hImage' : chart i '' W i j = V i ∩ V j := (hImage i j).2
    rw [← hImage'] at hx
    rcases hx with ⟨y, hy, rfl⟩
    change orbitStageBack O c r i (orbitStageChart O c r i y) ∈ W i j
    rwa [orbitBack_chart O c r hr]
  apply Subtype.ext
  change (hbase (p g i) (p g j) (O g x) : Matrix2) =
    (τ g : Matrix2) * (hbase i j x : Matrix2) * (↑((τ g)⁻¹ : SU2) : Matrix2)
  rw [hBaseRead _ _ _ (hImageDeck g i hi) (hImageDeck g j hj), hBaseRead _ _ _ hi hj]
  change H (p g i, p g j) (back (p g i) (O g x)) =
    (τ g : Matrix2) * H (i, j) (back i x) * (↑((τ g)⁻¹ : SU2) : Matrix2)
  rw [hBack]
  exact hDeck g i j _ hW

theorem the_actual_expanded_orbit_overlaps_keep_one_whole_native_deck_cocycle :
    ExpectedActualExpandedOrbitOverlapsKeepOneWholeNativeDeckCocycle.{u} := by
  classical
  intro ν ell hν I hI hDec O c r U a J M t τ p chart back T W V B a' J' h b' K' D Q
    hr hOne hMul hLiftOne hLiftMul ht hM hW26 hNorm
  have hStage (n : ℕ) := the_actual_orbit_stage_chart_keeps_its_literal_relative_deck_action
    ν ell I O c r (U n) hr hOne hMul hLiftOne hLiftMul
  have hWindows (ij : OrbitIndex ν I × OrbitIndex ν I) : IsOpen (W ij.1 ij.2) :=
    (hStage 0).2.1 ij.1 ij.2
  have hMaps : ∀ g i j, MapsTo (O g) (W i j) (W (p g i) (p g j)) := (hStage 0).2.2.1
  have hExists (ij : OrbitIndex ν I × OrbitIndex ν I) :
      ∃ K : ℕ → Set E4, IsActualOverlapCompactExhaustion (W ij.1 ij.2) K :=
    the_actual_open_overlap_has_its_own_compact_exhaustion (W ij.1 ij.2) (hWindows ij)
  let Kex (ij : OrbitIndex ν I × OrbitIndex ν I) : ℕ → Set E4 := Classical.choose (hExists ij)
  have hKex (ij : OrbitIndex ν I × OrbitIndex ν I) :
      IsActualOverlapCompactExhaustion (W ij.1 ij.2) (Kex ij) := Classical.choose_spec (hExists ij)
  obtain ⟨s, L, H, Dlim, hs, hRows⟩ :=
    the_actual_overlap_jets_have_one_subsequence_on_their_whole_exhaustions
      (OrbitIndex ν I × OrbitIndex ν I) (fun ij => W ij.1 ij.2) Kex
      (fun ij => ⟨hWindows ij, hKex ij⟩)
      (fun ij n => h n ij.1 ij.2) (fun ij n => D n ij.1 ij.2) (fun ij n => Q n ij.1 ij.2)
      M hM
      (fun ij n => the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet
        (W ij.1 ij.2) (h n ij.1 ij.2) (a' n ij.1) (b' n ij.1 ij.2)
        (J' n ij.1) (K' n ij.1 ij.2) (hW26 n ij.1 ij.2))
      (fun ij n => (hNorm n ij.1 ij.2).1)
      (fun ij n => (hNorm n ij.1 ij.2).2.1)
      (fun ij n => (hNorm n ij.1 ij.2).2.2) t ht
  let z (i j : OrbitIndex ν I) := (r j.2)⁻¹ • (O i.1 (c i.2) - O j.1 (c j.2))
  let scale (i j : OrbitIndex ν I) := r i.2 / r j.2
  have hAffine (i j : OrbitIndex ν I) (x : E4) : T i j x = z i j + scale i j • x := by
    change (r j.2)⁻¹ • (O i.1 (c i.2) + r i.2 • x - O j.1 (c j.2)) =
      (r j.2)⁻¹ • (O i.1 (c i.2) - O j.1 (c j.2)) + (r i.2 / r j.2) • x
    rw [show O i.1 (c i.2) + r i.2 • x - O j.1 (c j.2) =
      (O i.1 (c i.2) - O j.1 (c j.2)) + r i.2 • x by abel,
      smul_add, smul_smul, div_eq_mul_inv, mul_comm (r j.2)⁻¹]
  obtain ⟨hSpecial, hUnit, hTriple⟩ :=
    the_actual_exhausted_overlap_limits_keep_the_whole_literal_affine_cocycle
      (OrbitIndex ν I) (fun ij => W ij.1 ij.2) Kex z scale
      (fun i j => ⟨hWindows (i,j), hKex (i,j)⟩) (fun i j => div_pos (hr i.2) (hr j.2))
      (fun ij n => h (t (s n)) ij.1 ij.2) (fun ij n => D (t (s n)) ij.1 ij.2)
      L H Dlim hRows
      (fun n i j x _ => (orbitCoverGauge O τ (U (t (s n))) i x *
        (orbitCoverGauge O τ (U (t (s n))) j (T i j x))⁻¹ : SU2).property)
      (fun n i x _ => (hStage (t (s n))).2.2.2.1 i x)
      (fun n i j k x _ _ _ => by
        change h (t (s n)) i j x * h (t (s n)) j k (z i j + scale i j • x) = h (t (s n)) i k x
        rw [← hAffine]
        exact (hStage (t (s n))).2.2.2.2.1 i j k x)
  have hLimitTriple (i j k : OrbitIndex ν I) (x : E4) (hx : x ∈ W i j)
      (hTx : T i j x ∈ W j k) (hx' : x ∈ W i k) :
      H (i,j) x * H (j,k) (T i j x) = H (i,k) x := by
    rw [hAffine i j x] at hTx ⊢
    exact hTriple i j k x hx hTx hx'
  have hLimitDeck := the_actual_exhausted_orbit_limits_retain_their_pointwise_deck_action
    ν ell I O (fun ij => W ij.1 ij.2) Kex
    (fun ij => ⟨hWindows ij, hKex ij⟩) hMaps
    (fun ij n => h (t (s n)) ij.1 ij.2) (fun ij n => D (t (s n)) ij.1 ij.2) L H Dlim hRows
    (fun n g i j x _ => (hStage (t (s n))).2.2.2.2.2 g i j x)
  have hBaseDeck (g : DeckGroup ν) (i : OrbitIndex ν I) : MapsTo (O g) (V i) (V (p g i)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨O g x, orbitRotation_mem_ball O g hx, ((hStage 0).1 g i x).1⟩
  obtain ⟨_, _, hbase, hCocycle, hContinuous, hRead, hCocycleDeck⟩ :=
    the_actual_orbit_cocycle_uses_its_identical_open_base_and_deck_lift
      ν ell I O c r H hr (fun g i x => ((hStage 0).1 g i x).2) hBaseDeck
      (fun i j => hRows.2.1 (i,j)) hSpecial hUnit hLimitTriple hLimitDeck
  have hNative : NativeDeckLaw (fun g x => O g x) B :=
    (the_actual_deck_orbit_transitions_keep_their_literal_lifts_and_blocks
      ν ell I O (fun i => Metric.ball (c i) (r i / 8)) U hOne hMul hLiftOne hLiftMul).2.2.2.2
  exact ⟨s, Kex, L, H, Dlim, hbase, hs, ht.comp hs,
    fun f β hf => hf.comp hs.tendsto_atTop, fun i j => hKex (i,j),
    hRows, hCocycle, hNative, hBaseDeck, hContinuous, hRead, hCocycleDeck⟩

end KnotHolonomy.ProofExecution20261113.OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
