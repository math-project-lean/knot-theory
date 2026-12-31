import KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
import KnotHolonomy.ProofExecution20261113.OriginalThePuncturedCutCostsOnlyOneSmallError
import KnotHolonomy.Dots.Development.SphereIntegration.ArclengthSpatialCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
import KnotHolonomy.ProofExecution20261113.OriginalWeakAxisValuesKeepTheirActualDeckCovariance
import KnotHolonomy.ProofExecution20261113.OriginalAxisBallDeckInvariantValuesDescendToTheirActualTube
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverFiniteDeck

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Filter Function Topology Manifold Bundle MeasureTheory Metric
open scoped Manifold ContDiff ENNReal BigOperators InnerProductSpace NNReal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open KnotHolonomy.ProofExecution20261113
open OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
open OriginalAxisBallDeckInvariantValuesDescendToTheirActualTube
open private axisDeck axis_deck_apply deck_source_coordinates axisCover from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAxisValuesKeepTheirActualDeckCovariance
open private spatialCover spatialCover_factors spatialCover_fiber spatial_region_target spatial_region_source from
  KnotHolonomy.ProofExecution20261113.OriginalAxisBallDeckInvariantValuesDescendToTheirActualTube
open private punctured from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private normal Radius from
  KnotHolonomy.ProofExecution20261113.OriginalThePuncturedCutCostsOnlyOneSmallError

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAxisUsesOneDeckOrbitAndOneFilledMap

section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 350000

private abbrev Sp := EuclideanSpace ℝ (Fin 3)

private abbrev N : Sp →L[ℝ] KnotHolonomy.Family.KnotNormalTwoFrame.E2 := (ContinuousLinearMap.snd ℝ ℝ KnotHolonomy.Family.KnotNormalTwoFrame.E2).comp
  arclengthSpatialCoordinates.symm.toContinuousLinearMap

private abbrev W₀ (r : ℝ) : Set Sp := ball (0:Sp) r ∩ {x | N x ≠ 0}
private abbrev Ω (K : Representative) (c : Circle) (R : ℝ) :=
  tubeArclengthSpatialRegion K c R
private abbrev D₀ (K : Representative) (c : Circle) (R : ℝ) :=
  Ω K c R ∩ {x : Sp | N x ≠ 0}
private abbrev ψ₀ (K : Representative) (c : Circle) (z : Sp) : UnitS3 :=
  tubeMap K ((tubeArclengthSpatialChart K c).symm z)

/-- The same map for every chosen longitude, both ordinary and singular patches. -/
private def axisBaseMap (K : Representative) (n : ℕ) (p : UnitS3) : UnitS3 :=
  tubeMap K (tubeSourceCover n ((tubularHomeomorph K).symm p))

open Classical in
private def retractToComplement (K : Representative) (p : UnitS3) : Complement K :=
  if h : p ∈ (range K)ᶜ then ⟨p,h⟩ else chosenPoint K

private def coverPoint (K : Representative) (n : ℕ) (c : Circle) (z : Sp) : Complement K :=
  retractToComplement K (axisCover K n c z)

private theorem project_coverPoint {K : Representative} {n : ℕ} {c : Circle} {z : Sp}
    (h : axisCover K n c z ∉ range K) : (coverPoint K n c z).val = axisCover K n c z := by
  unfold coverPoint retractToComplement
  rw [dite_eq_left (show axisCover K n c z ∈ (range K)ᶜ from h)]

private theorem measure_coverPoint (K : Representative) (n : ℕ) (c : Circle) :
    Measurable (coverPoint K n c) := by
  classical
  have hi : Measurable (id : ↥((range K)ᶜ : Set UnitS3) → Complement K) :=
    measurable_id
  have h : Measurable (retractToComplement K) :=
    Measurable.dite (s := (range K)ᶜ) (f := id) (g := fun _ => chosenPoint K)
      hi measurable_const (complement_isOpen K).measurableSet
  have ht : Continuous (tubeMap K) := (tubeMap_contMDiff K).continuous
  have ha : Continuous (tubeArclengthSpatialChart K c).symm :=
    (tubeArclengthSpatialChart_symm_contMDiff K c).continuous
  have hc : Continuous (axisCover K n c) :=
    ht.comp ((tubeSourceCover_continuous n).comp ha)
  exact h.comp hc.measurable

private theorem W₀_open (r : ℝ) : IsOpen (W₀ r) :=
  isOpen_ball.inter (isOpen_ne_fun N.continuous continuous_const)

private theorem D₀_open (K : Representative) (c : Circle) (R : ℝ) : IsOpen (D₀ K c R) :=
  (tubeArclengthSpatialRegion_isOpen K c R).inter (isOpen_ne_fun N.continuous continuous_const)

private theorem W₀_connected (r : ℝ) (hr : 0 < r) : IsPreconnected (W₀ r) := by
  let C := arclengthSpatialCoordinates
  let L : Sp →ₗ[ℝ] ℂ := (normalComplexCLM.comp N).toLinearMap
  have hL : Surjective L := by
    intro z
    obtain ⟨x,hx⟩ := Complex.orthonormalBasisOneI.repr.symm.surjective z
    refine ⟨C (0,x),?_⟩
    change normalComplexCLM (C.symm (C (0,x))).2 = z
    rw [C.symm_apply_apply]
    exact hx
  have hker : {z | L z ≠ 0} = {z : Sp | N z ≠ 0} := by
    ext z
    change normalComplexCLM (N z) ≠ 0 ↔ N z ≠ 0
    constructor
    · intro h he
      exact h (by rw [he,map_zero])
    · intro h he
      exact h (CompatibleCover.normalComplexCLM_injective (he.trans (map_zero normalComplexCLM).symm))
  have h := punctured L hL r hr
  rw [hker] at h
  exact h

private theorem split_norm (z : Sp) :
    ‖z‖ ^ 2 = (arclengthSpatialCoordinates.symm z).1 ^ 2 + ‖N z‖ ^ 2 := by
  have h := arclengthSpatialCoordinates_norm_sq (arclengthSpatialCoordinates.symm z)
  rw [arclengthSpatialCoordinates.apply_symm_apply] at h
  exact h

private theorem split_normal_part (z : Sp) :
    z - (arclengthSpatialCoordinates.symm z).1 • arclengthSpatialCoordinates (1,0) =
      arclengthSpatialCoordinates (0,N z) := by
  let C := arclengthSpatialCoordinates
  let t : ℝ := (C.symm z).1
  have hp : C.symm z - t • ((1,0) : ℝ × KnotHolonomy.Family.KnotNormalTwoFrame.E2) = (0,N z) := by
    apply Prod.ext
    · change t - t * (1 : ℝ) = 0
      rw [mul_one,sub_self]
    · change N z - t • (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2) = N z
      rw [smul_zero,sub_zero]
  have h := congrArg C hp
  rw [map_sub,map_smul,C.apply_symm_apply] at h
  exact h

private theorem axis_radius : Radius (fun z => ‖N z‖) := by
  let L : Sp →L[ℝ] ℂ := normalComplexCLM.comp N
  let u : Sp := arclengthSpatialCoordinates (1,0)
  have hu : ‖u‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg u) zero_le_one).mp
    unfold u
    rw [arclengthSpatialCoordinates_norm_sq]
    simp
  have hn (z : Sp) : ‖L z‖ = ‖N z‖ :=
    Complex.orthonormalBasisOneI.repr.symm.norm_map (N z)
  suffices h : Radius (fun z => ‖L z‖) from (congrArg Radius (funext hn)).mp h
  refine normal L u hu ?_
  intro z hz
  let t : ℝ := (arclengthSpatialCoordinates.symm z).1
  refine ⟨t,?_,?_⟩
  · have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have he : t ^ 2 ≤ ‖z‖ ^ 2 :=
      (le_add_of_nonneg_right (sq_nonneg ‖N z‖)).trans_eq (split_norm z).symm
    apply (sq_lt_sq₀ (abs_nonneg t) zero_le_one).mp
    rw [sq_abs]
    exact he.trans_lt ((sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr hlt)
  · change ‖z - (arclengthSpatialCoordinates.symm z).1 • arclengthSpatialCoordinates (1,0)‖ ≤ ‖L z‖
    rw [split_normal_part z,hn z]
    apply (sq_le_sq₀ (norm_nonneg (arclengthSpatialCoordinates (0,N z))) (norm_nonneg (N z))).mp
    rw [arclengthSpatialCoordinates_norm_sq]
    simp

private theorem deck_mult (d e : Circle) (z : Sp) :
    axisDeck (d*e) z = axisDeck d (axisDeck e z) := by
  apply arclengthSpatialCoordinates.symm.injective
  rw [deck_source_coordinates,deck_source_coordinates,deck_source_coordinates,
    CompatibleCover.normalRotation_mul]

private theorem deck_normal (d : Circle) (z : Sp) :
    N (axisDeck d z) = CompatibleCover.normalRotation d (N z) :=
  congrArg Prod.snd (deck_source_coordinates d z)

private theorem W₀_zero (K : Representative) (c : Circle) {R : ℝ} (hr : 0 < R) :
    (0:Sp) ∈ Ω K c R := by
  have hc : c ∈ (tubeArclengthChart K c).source := tubeLongitudeArc_self c
  have h0 := (tubeArclengthChart K c).map_source hc
  rw [tubeArclengthChart_self] at h0
  change arclengthSpatialCoordinates.symm (0:Sp) ∈
    (tubeArclengthChart K c).target ×ˢ ball (0:KnotHolonomy.Family.KnotNormalTwoFrame.E2) R
  rw [map_zero]
  exact ⟨h0,mem_ball_self hr⟩

private theorem shrink_axis (K : Representative) (c : Circle) {R : ℝ} (hr : 0 < R) :
    ∃ s : ℝ, 0 < s ∧ closedBall (0:Sp) (s*2) ⊆ Ω K c R := by
  obtain ⟨a,ha,h⟩ := Metric.mem_nhds_iff.mp
    ((tubeArclengthSpatialRegion_isOpen K c R).mem_nhds (W₀_zero K c hr))
  exact ⟨a/3,by positivity,(closedBall_subset_ball (show a/3*2 < a by linarith)).trans h⟩

private theorem shrink_good {K : Representative} {c : Circle} {R s : ℝ}
    (hs : 0 < s) (hb : closedBall (0:Sp) (s*2) ⊆ Ω K c R) {x : Sp} (hx : x ∈ W₀ 2) :
    s • x ∈ D₀ K c R :=
  ⟨hb (ball_subset_closedBall (by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs,
      mul_lt_mul_iff_right₀ hs]
    exact mem_ball_zero_iff.mp hx.1)),by
    change N (s • x) ≠ 0
    rw [map_smul]
    exact smul_ne_zero hs.ne' hx.2⟩

private theorem ordinary_zero_normal (K : Representative) (c : Circle) {z : Sp}
    (hz : N z = 0) : ψ₀ K c z = K ((tubeArclengthSpatialChart K c).symm z).1 := by
  have he : ((tubeArclengthSpatialChart K c).symm z).2 = 0 := hz
  unfold ψ₀
  let p := (tubeArclengthSpatialChart K c).symm z
  have hp : p = (p.1, (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)) := by
    apply Prod.ext
    · rfl
    · exact he
  exact (congrArg (tubeMap K) hp).trans (tubeMap_zero K p.1)

private theorem covered_eq_base (K : Representative) (n : ℕ) (c : Circle) {z : Sp}
    (hz : N z = 0) : axisCover K n c z = ψ₀ K c z := by
  unfold axisCover ψ₀
  apply congrArg (tubeMap K)
  apply Prod.ext
  · rfl
  · change NormalCone.coverMap n (N z) = N z
    rw [hz]
    exact norm_eq_zero.mp (by rw [NormalCone.coverMap_norm,norm_zero])

private theorem axis_zero (K : Representative) (n : ℕ) (c : Circle) :
    axisCover K n c 0 = K c := by
  have hc : c ∈ (tubeArclengthChart K c).source := tubeLongitudeArc_self c
  have hi := (tubeArclengthChart K c).left_inv hc
  rw [tubeArclengthChart_self K c] at hi
  have hp : ((tubeArclengthSpatialChart K c).symm (0 : Sp)).1 = c := by
    change (tubeArclengthChart K c).symm (arclengthSpatialCoordinates.symm (0 : Sp)).1 = c
    rw [map_zero arclengthSpatialCoordinates.symm]
    exact hi
  exact (covered_eq_base K n c (z := 0) (map_zero N)).trans
    ((ordinary_zero_normal K c (z := 0) (map_zero N)).trans (congrArg (fun x : Circle => K x) hp))

private theorem filled_zero {K : Representative} {c : Circle} {R : ℝ}
    (hR : R ≤ innerRadius K) (n : ℕ) {z : Sp} (hz : z ∈ Ω K c R) :
    axisBaseMap K n (ψ₀ K c z) = axisCover K n c z := by
  let p := (tubeArclengthSpatialChart K c).symm z
  have hp : p ∈ (tubularHomeomorph K).source := by
    rw [tubularHomeomorph_source]
    exact spatial_region_source K c hR hz
  have hi := (tubularHomeomorph K).left_inv hp
  rw [tubularHomeomorph_apply] at hi
  exact congrArg (fun q => tubeMap K (tubeSourceCover n q)) hi

private theorem axis_orbit (K : Representative) (n : ℕ) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K) {x y : Sp} (hx : x ∈ Ω K c R) (hy : y ∈ Ω K c R)
    (hxy : axisCover K n c x = axisCover K n c y) :
    ∃ d : CompatibleCover.deckSubgroup n, axisDeck d.val x = y := by
  have hM (z : Sp) (hz : z ∈ Ω K c R) : spatialCover n z ∈ Ω K c R := by
    change arclengthSpatialCoordinates.symm z ∈
      (tubeArclengthChart K c).target ×ˢ ball (0:KnotHolonomy.Family.KnotNormalTwoFrame.E2) R at hz
    change arclengthSpatialCoordinates.symm (arclengthSpatialCoordinates
      ((arclengthSpatialCoordinates.symm z).1,NormalCone.coverMap n (N z))) ∈
        (tubeArclengthChart K c).target ×ˢ ball (0:KnotHolonomy.Family.KnotNormalTwoFrame.E2) R
    rw [ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨hz.1,?_⟩
    change NormalCone.coverMap n (N z) ∈ ball (0:KnotHolonomy.Family.KnotNormalTwoFrame.E2) R
    rw [mem_ball_zero_iff,NormalCone.coverMap_norm]
    exact mem_ball_zero_iff.mp hz.2
  have hx' := hM x hx
  have hy' := hM y hy
  have hvx := spatial_region_source K c hR hx'
  have hvy := spatial_region_source K c hR hy'
  have eqMap :
      tubeMap K ((tubeArclengthSpatialChart K c).symm (spatialCover n x)) =
      tubeMap K ((tubeArclengthSpatialChart K c).symm (spatialCover n y)) := by
    rw [spatialCover_factors K c n x,spatialCover_factors K c n y]
    exact hxy
  have eqSrc := tubeMap_injOn K hvx hvy eqMap
  have hg : spatialCover n x = spatialCover n y :=
    (tubeArclengthSpatialChart K c).symm.injOn
      (spatial_region_target K c R hx') (spatial_region_target K c R hy') eqSrc
  obtain ⟨d,hd⟩ := (spatialCover_fiber n (fun d => axisDeck d.val)
    (fun d => axis_deck_apply d.val) x y).mp hg
  exact ⟨d,hd.symm⟩

end

theorem axis_orbit_and_ball :
    ∀ {K : Representative} (n : ℕ) (c : Circle) {R : ℝ}, R ≤ innerRadius K →
    ∀ {x y : EuclideanSpace ℝ (Fin 3)},
    x ∈ tubeArclengthSpatialRegion K c R →
    y ∈ tubeArclengthSpatialRegion K c R →
    axisCover K n c x = axisCover K n c y →
    (∃ d : CompatibleCover.deckSubgroup n, axisDeck d.val x = y) ∧ ‖x‖ = ‖y‖ := by
  intro K n c R hR x y hx hy hxy
  obtain ⟨d,hd⟩ := axis_orbit K n c hR (x := x) (y := y) hx hy hxy
  exact ⟨⟨d,hd⟩, ((axisDeck d.val).norm_map x).symm.trans (congrArg norm hd)⟩

private theorem checkedExpected :
  ∀ {K : Representative} (n : ℕ) (c : Circle) {R : ℝ}, R ≤ innerRadius K →
    ∀ {x y : EuclideanSpace ℝ (Fin 3)},
    x ∈ tubeArclengthSpatialRegion K c R →
    y ∈ tubeArclengthSpatialRegion K c R →
    axisCover K n c x = axisCover K n c y →
    (∃ d : CompatibleCover.deckSubgroup n, axisDeck d.val x = y) ∧ ‖x‖ = ‖y‖ := axis_orbit_and_ball

end KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAxisUsesOneDeckOrbitAndOneFilledMap
