import KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverFiniteDeck

noncomputable section
open Set Filter Function Topology Manifold
open scoped Manifold ContDiff
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SingularAnalysis SphereIntegration ReferenceConnection
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisBallDeckInvariantValuesDescendToTheirActualTube

def ExpectedWholeB2425 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ (K : Representative) (n : ℕ), n ≠ 0 →
    ∀ (c : Circle) (R : ℝ), 0 < R → R ≤ innerRadius K →
      let A := tubeArclengthSpatialChart K c
      let W := tubeArclengthSpatialRegion K c R
      let Φ := fun z : E => tubeMap K (tubeSourceCover n (A.symm z))
      let Ψ := fun z : E => tubeMap K (A.symm z)
      ∀ (a : E) (r : ℝ), 0 < r → (A.symm a).2 = 0 →
        Metric.closedBall a r ⊆ W →
        let B := Metric.ball a r
        let C := Metric.closedBall a r
        let U := Φ '' B
        let V := Φ '' C
        (Φ '' B = Ψ '' B ∧ Φ '' C = Ψ '' C ∧ IsOpen U ∧ Φ a ∈ U) ∧
        ∀ (deck : CompatibleCover.deckSubgroup n → (E ≃ₗᵢ[ℝ] E)),
          (∀ d z, deck d z = arclengthSpatialCoordinates
            ((arclengthSpatialCoordinates.symm z).1,
             CompatibleCover.normalRotation d.val (arclengthSpatialCoordinates.symm z).2)) →
          ∀ (f : E → ℝ), ContinuousOn f C →
            (∀ d z, z ∈ C → f (deck d z) = f z) →
            ∃ F : S3 → ℝ, ContinuousOn F V ∧ ∀ z ∈ C, F (Φ z) = f z

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

private abbrev Spatial := EuclideanSpace ℝ (Fin 3)
private abbrev coords := arclengthSpatialCoordinates

private def spatialCover (n : ℕ) (z : Spatial) : Spatial :=
  coords ((coords.symm z).1, NormalCone.coverMap n (coords.symm z).2)

private theorem chart_symm_split (K : Representative) (c : Circle) (z : Spatial) :
    (tubeArclengthSpatialChart K c).symm z =
      ((tubeArclengthChart K c).symm (coords.symm z).1, (coords.symm z).2) := rfl

private theorem spatialCover_factors (K : Representative) (c : Circle) (n : ℕ) (z : Spatial) :
    (tubeArclengthSpatialChart K c).symm (spatialCover n z) =
      tubeSourceCover n ((tubeArclengthSpatialChart K c).symm z) := by
  simp only [chart_symm_split, spatialCover, ContinuousLinearEquiv.symm_apply_apply, tubeSourceCover]

private theorem spatialCover_surjective (n : ℕ) (hn : n ≠ 0) : Surjective (spatialCover n) := by
  intro z
  obtain ⟨w, hw⟩ := NormalCone.coverMap_surjective hn (coords.symm z).2
  refine ⟨coords ((coords.symm z).1,w), ?_⟩
  simp only [spatialCover, ContinuousLinearEquiv.symm_apply_apply, hw,
    Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]

private theorem norm_sub_axis_sq {a : Spatial} (ha : (coords.symm a).2 = 0) (z : Spatial) :
    ‖z-a‖ ^ 2 = ((coords.symm z).1 - (coords.symm a).1) ^ 2 + ‖(coords.symm z).2‖ ^ 2 := by
  calc
    ‖z-a‖ ^ 2 = ‖coords (coords.symm (z-a))‖ ^ 2 := by
      rw [ContinuousLinearEquiv.apply_symm_apply]
    _ = _ := by
      rw [arclengthSpatialCoordinates_norm_sq, map_sub]
      change ((coords.symm z).1 - (coords.symm a).1) ^ 2 +
          ‖(coords.symm z).2 - (coords.symm a).2‖ ^ 2 = _
      rw [ha, sub_zero]

private theorem spatialCover_dist_axis (n : ℕ) {a : Spatial} (ha : (coords.symm a).2 = 0)
    (z : Spatial) : dist (spatialCover n z) a = dist z a := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).1
  rw [dist_eq_norm, dist_eq_norm, norm_sub_axis_sq ha, norm_sub_axis_sq ha]
  simp only [spatialCover, ContinuousLinearEquiv.symm_apply_apply, NormalCone.coverMap_norm]

private theorem image_of_surj_mem_iff {X : Type*} {S : Set X} {g : X → X}
    (hs : Surjective g) (hm : ∀ z, g z ∈ S ↔ z ∈ S) : g '' S = S := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (hm x).2 hx
  · intro y hy
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, (hm x).1 hy, rfl⟩

private theorem spatial_region_target (K : Representative) (c : Circle) (R : ℝ) :
    tubeArclengthSpatialRegion K c R ⊆ (tubeArclengthSpatialChart K c).target := by
  intro z hz
  change coords.symm z ∈ (tubeArclengthChart K c).target ×ˢ Metric.ball (0 : E2) R at hz
  rw [tubeArclengthSpatialChart_target]
  exact hz.1

private theorem spatial_region_source (K : Representative) (c : Circle) {R : ℝ} (hR : R ≤ innerRadius K) :
    MapsTo (tubeArclengthSpatialChart K c).symm (tubeArclengthSpatialRegion K c R)
      (tubeDomainOpen K : Set Source) := by
  intro z hz
  change coords.symm z ∈ (tubeArclengthChart K c).target ×ˢ Metric.ball (0 : E2) R at hz
  change ‖((tubeArclengthSpatialChart K c).symm z).2‖ < tubeRadius K
  rw [chart_symm_split]
  exact (mem_ball_zero_iff.mp hz.2).trans_le
    (hR.trans ((innerRadius_lt_outerRadius K).le.trans (outerRadius_lt_tubeRadius K).le))

private theorem spatialCover_fiber (n : ℕ) (deck : CompatibleCover.deckSubgroup n → (Spatial ≃ₗᵢ[ℝ] Spatial))
    (hd : ∀ d z, deck d z = coords ((coords.symm z).1,
      CompatibleCover.normalRotation d.val (coords.symm z).2))
    (x y : Spatial) : spatialCover n x = spatialCover n y ↔ ∃ d, y = deck d x := by
  constructor
  · intro he
    have hpair := coords.injective he
    have hLong := congrArg (fun p : ℝ × E2 => p.1) hpair
    change (coords.symm x).1 = (coords.symm y).1 at hLong
    have hNormal := congrArg (fun p : ℝ × E2 => p.2) hpair
    change NormalCone.coverMap n (coords.symm x).2 =
        NormalCone.coverMap n (coords.symm y).2 at hNormal
    by_cases h0 : (coords.symm x).2 = 0
    · have hNorm := congrArg norm hNormal
      rw [NormalCone.coverMap_norm, NormalCone.coverMap_norm, h0, norm_zero] at hNorm
      have hy0 : (coords.symm y).2 = 0 := norm_eq_zero.mp hNorm.symm
      have hxy : x = y := coords.symm.injective (Prod.ext hLong (h0.trans hy0.symm))
      refine ⟨1, ?_⟩
      rw [← hxy, hd]
      change x = coords ((coords.symm x).1, (CompatibleCover.normalRotation (1 : Circle)) (coords.symm x).2)
      rw [CompatibleCover.normalRotation_one]
      exact (coords.apply_symm_apply x).symm
    · obtain ⟨d, hpow, horbit⟩ :=
        (CompatibleCover.coverMap_fiber_iff n h0 (coords.symm y).2).1 hNormal.symm
      refine ⟨⟨d,hpow⟩, ?_⟩
      rw [hd]
      apply coords.symm.injective
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact Prod.ext hLong.symm horbit
  · rintro ⟨d, rfl⟩
    unfold spatialCover
    rw [hd, ContinuousLinearEquiv.symm_apply_apply]
    congr 1
    apply Prod.ext
    · rfl
    · change NormalCone.coverMap n (coords.symm x).2 =
        NormalCone.coverMap n (CompatibleCover.normalRotation d.val (coords.symm x).2)
      by_cases h0 : (coords.symm x).2 = 0
      · rw [h0, map_zero]
      · exact ((CompatibleCover.coverMap_fiber_iff n h0 _).2 ⟨d.val,d.property,rfl⟩).symm

private theorem compact_image_descent {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {S : Set X} (hS : IsCompact S) {φ : X → Y} (hφ : Continuous φ)
    {f : X → ℝ} (hf : ContinuousOn f S)
    (hFiber : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → f x = f y) :
    ∃ F : Y → ℝ, ContinuousOn F (φ '' S) ∧ ∀ z ∈ S, F (φ z) = f z := by
  classical
  let T := φ '' S
  let p (x : S) : T := ⟨φ x, ⟨x.val,x.property,rfl⟩⟩
  have hp : Continuous p := (hφ.comp continuous_subtype_val).subtype_mk _
  have hs : Surjective p := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hq : IsQuotientMap p := hp.isClosedMap.isQuotientMap hp hs
  let lift (y : T) : ℝ := f (hs y).choose
  have hRead (x : S) : lift (p x) = f x :=
    hFiber (hs (p x)).choose.val (hs (p x)).choose.property x.val x.property
      (congrArg Subtype.val (hs (p x)).choose_spec)
  have hc : Continuous lift := by
    apply hq.continuous_iff.2
    have he : lift ∘ p = fun x : S => f x := funext hRead
    rw [he]
    exact hf.domRestrict
  let F (y : Y) : ℝ := if hy : y ∈ T then lift ⟨y, hy⟩ else 0
  refine ⟨F, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.2
    have he : (fun y : T => F y.val) = lift := by
      funext y
      simp only [F, dite_eq_left y.property]
    change Continuous (fun y : T => F y.val)
    rw [he]
    exact hc
  · intro z hz
    have hv : φ z ∈ T := ⟨z,hz,rfl⟩
    simpa only [F, dite_eq_left hv] using hRead ⟨z,hz⟩

/-- The same deck-invariant closed-ball values descend continuously to the true tube image. -/
theorem the_same_original_axis_ball_deck_invariant_values_descend_to_their_actual_tube :
    ExpectedWholeB2425 := by
  classical
  intro K n hn c R _hRpos hR A W Φ Ψ a r hr ha hCW B C U V
  let g := spatialCover n
  have ha0 : (coords.symm a).2 = 0 := ha
  have hDist (z : Spatial) : dist (g z) a = dist z a := spatialCover_dist_axis n ha0 z
  have hBg (z : Spatial) : g z ∈ B ↔ z ∈ B := by
    change dist (g z) a < r ↔ dist z a < r
    rw [hDist]
  have hCg (z : Spatial) : g z ∈ C ↔ z ∈ C := by
    change dist (g z) a ≤ r ↔ dist z a ≤ r
    rw [hDist]
  have hΦ : Φ = Ψ ∘ g := by
    funext z
    change tubeMap K (tubeSourceCover n (A.symm z)) = tubeMap K (A.symm (spatialCover n z))
    rw [spatialCover_factors]
  have hImgB : Φ '' B = Ψ '' B := by
    rw [hΦ, image_comp, image_of_surj_mem_iff (spatialCover_surjective n hn) hBg]
  have hImgC : Φ '' C = Ψ '' C := by
    rw [hΦ, image_comp, image_of_surj_mem_iff (spatialCover_surjective n hn) hCg]
  have hWT : W ⊆ A.target := spatial_region_target K c R
  have hWD : MapsTo A.symm W (tubeDomainOpen K : Set Source) := spatial_region_source K c hR
  have hBW : B ⊆ W := Metric.ball_subset_closedBall.trans hCW
  have hOpen : IsOpen U := by
    change IsOpen (Φ '' B)
    rw [hImgB]
    change IsOpen ((tubeMap K ∘ A.symm) '' B)
    rw [image_comp]
    have hAOpen : IsOpen (A.symm '' B) :=
      A.symm.isOpen_image_of_subset_source Metric.isOpen_ball (hBW.trans hWT)
    have hImageDomain : A.symm '' B ⊆ (tubularHomeomorph K).source := by
      rintro _ ⟨z,hz,rfl⟩
      exact hWD (hBW hz)
    exact (tubularHomeomorph K).isOpen_image_of_subset_source hAOpen hImageDomain
  refine ⟨⟨hImgB,hImgC,hOpen,⟨a,Metric.mem_ball_self hr,rfl⟩⟩,?_⟩
  intro deck hd f hf hInvariant
  have hΨInj : InjOn Ψ W := by
    intro x hx y hy he
    apply A.symm.injOn (hWT hx) (hWT hy)
    exact (tubularHomeomorph K).injOn (hWD hx) (hWD hy) he
  have hΦContinuous : Continuous Φ :=
    (tubeMap_contMDiff K).continuous.comp
      ((tubeSourceCover_continuous n).comp (tubeArclengthSpatialChart_symm_contMDiff K c).continuous)
  apply compact_image_descent (isCompact_closedBall a r) hΦContinuous hf
  intro x hx y hy he
  have hCover : g x = g y := hΨInj (hCW ((hCg x).2 hx)) (hCW ((hCg y).2 hy)) (by simpa only [hΦ, comp_apply] using he)
  obtain ⟨d, hdy⟩ := (spatialCover_fiber n deck hd x y).1 hCover
  rw [hdy]
  exact (hInvariant d x hx).symm

end KnotHolonomy.ProofExecution20261113.OriginalAxisBallDeckInvariantValuesDescendToTheirActualTube
