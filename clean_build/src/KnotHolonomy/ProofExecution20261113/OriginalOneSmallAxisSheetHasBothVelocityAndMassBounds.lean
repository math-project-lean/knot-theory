import KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAxisUsesOneDeckOrbitAndOneFilledMap
import KnotHolonomy.ProofExecution20261113.OriginalBothActualEndChartsRescaleTheMeasureAndVelocity
import KnotHolonomy.ProofExecution20261113.OriginalAxisCoverOffAxisHasItsActualSmoothLocalSheet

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

open Set Function Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
open MeasureTheory
open scoped ENNReal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open Topology Metric
open scoped InnerProductSpace NNReal
open ReferenceConnection
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.FullContracts20261013
open OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
open OriginalAxisBallDeckInvariantValuesDescendToTheirActualTube
open private Sp unitMass from KnotHolonomy.ProofExecution20261113.OriginalBothActualEndChartsRescaleTheMeasureAndVelocity
open private W₀ Ω coverPoint from KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAxisUsesOneDeckOrbitAndOneFilledMap
open private Smooth from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private Forward Backward vel from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledGaugeControlsAllPhysicalCosts
open private scale_ball V₃ axis_comparison basis3 from KnotHolonomy.ProofExecution20261113.OriginalBothActualEndChartsRescaleTheMeasureAndVelocity
open KnotHolonomy.ProofExecution20261113.OriginalBothActualEndChartsRescaleTheMeasureAndVelocity
open KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAxisUsesOneDeckOrbitAndOneFilledMap
open private D₀ shrink_good ordinary_zero_normal covered_eq_base measure_coverPoint project_coverPoint from
  KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAxisUsesOneDeckOrbitAndOneFilledMap
open private N from
  KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAxisUsesOneDeckOrbitAndOneFilledMap
open private axisCover from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAxisValuesKeepTheirActualDeckCovariance
open private spatial_region_data inner_radius_le_tube from
  KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
open private complement_pull_derivative from KnotHolonomy.ProofExecution20261113.OriginalAxisCoverOffAxisHasItsActualSmoothLocalSheet
open KnotHolonomy.ProofExecution20261113.OriginalAxisCoverOffAxisHasItsActualSmoothLocalSheet

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmallAxisSheetHasBothVelocityAndMassBounds

variable {K : Representative} {n : ℕ} {c : Circle} {R s : ℝ}

private theorem axis_nonzero {z : Sp} (h : axisCover K n c z ∉ range K) : N z ≠ 0 := by
  intro hz
  apply h
  rw [covered_eq_base K n c hz,ordinary_zero_normal K c hz]
  exact mem_range_self _

private theorem axis_projects (hn : 0 < n) (hr : 0 < R) (hR : R ≤ innerRadius K)
    {z : Sp} (hz : z ∈ D₀ K c R) : (coverPoint K n c z).val = axisCover K n c z := by
  obtain ⟨_,_,hoff,_⟩ := the_original_end_axis_cover_has_its_actual_flat_arclength_geometry
    K n hn (Nat.cast_ne_zero.mpr hn.ne') c R hr hR
  exact project_coverPoint (hoff z hz)

private theorem axis_jet (hn : 0 < n) (hr : 0 < R) (hR : R ≤ innerRadius K)
    {z : Sp} (hz : z ∈ D₀ K c R) :
    ContMDiffAt 𝓘(ℝ,Sp) (𝓡 3) ∞ (coverPoint K n c) z ∧
    ∀ i j : Fin 3, BoundaryConeMetric.tensor K (n:ℝ) (coverPoint K n c z)
      (vel (coverPoint K n c) z (basis3 i)) (vel (coverPoint K n c) z (basis3 j)) =
        (if i = j then 1 else 0) := by
  obtain ⟨_,hD,hoff,hsm,hJet,_⟩ := the_original_end_axis_cover_has_its_actual_flat_arclength_geometry
    K n hn (Nat.cast_ne_zero.mpr hn.ne') c R hr hR
  let p := coverPoint K n c
  let Φ := axisCover K n c
  have he : (Subtype.val : Complement K → UnitS3) ∘ p =ᶠ[𝓝 z] Φ :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hz) fun y hy => project_coverPoint (hoff y hy)
  have hp : ContMDiffAt 𝓘(ℝ,Sp) (𝓡 3) ∞ p z :=
    (ContMDiffAt.subtypeVal_comp_iff (complementOpen K) p z).1
      ((hsm z hz).congr_of_eventuallyEq he)
  have hPt : p z = (⟨Φ z,hoff z hz⟩ : Complement K) :=
    Subtype.ext (project_coverPoint (hoff z hz))
  have hPull := complement_pull_derivative (hp.mdifferentiableAt (by simp)) he
  refine ⟨hp,?_⟩
  intro i j
  change BoundaryConeMetric.tensor K (n:ℝ) (p z)
    (mfderiv 𝓘(ℝ,Sp) (𝓡 3) p z (basis3 i))
    (mfderiv 𝓘(ℝ,Sp) (𝓡 3) p z (basis3 j)) = _
  rw [hPull,hPt]
  exact ((hJet z hz (hoff z hz)).2 (basis3 i) (basis3 j)).trans (basis3.inner_eq_ite i j)

private theorem axis_sheet (hn : 0 < n) (hr : 0 < R) (hR : R ≤ innerRadius K)
    (hs : 0 < s) (hb : closedBall (0:Sp) (s*2) ⊆ Ω K c R) :
    let π₀ := fun x : Sp => coverPoint K n c (s • x)
    (∀ x ∈ W₀ 2, ContMDiffAt 𝓘(ℝ,Sp) (𝓡 3) ∞ π₀ x) ∧
    (∀ x ∈ W₀ 2, ∃ f : Complement K → Sp, Smooth f (π₀ x) ∧
      π₀ ∘ f =ᶠ[𝓝 (π₀ x)] id ∧ f ∘ π₀ =ᶠ[𝓝 x] id) ∧
    ∃ C : ℝ, 0 ≤ C ∧ Forward n π₀ (W₀ 1) C ∧ Backward n π₀ (W₀ 1) C := by
  intro π₀
  have h2 : W₀ 1 ⊆ W₀ 2 := fun _ hx => ⟨ball_subset_ball (by norm_num) hx.1,hx.2⟩
  have hsm (x) (hx : x ∈ W₀ 2) := axis_jet hn hr hR (shrink_good hs hb hx)
  have hd : ContDiff ℝ ∞ (fun w : Sp => s • w) := (s • ContinuousLinearMap.id ℝ Sp).contDiff
  refine ⟨fun x hx => (hsm x hx).1.comp x hd.contMDiff.contMDiffAt,?_,?_⟩
  · intro x hx
    have hx' := shrink_good hs hb hx
    obtain ⟨e,he,_,_,hI,hE⟩ :=
      the_same_original_axis_cover_off_axis_has_its_actual_smooth_local_sheet K n hn
        (Nat.cast_ne_zero.mpr hn.ne') c R hr hR (Ω K c R)
        (tubeArclengthSpatialRegion_isOpen K c R) (Subset.refl _) (s • x) hx'.1 hx'.2
    have hq (y) (hy : y ∈ e.source) : coverPoint K n c y = e y := by
      obtain ⟨hoff,hY,_⟩ := hE y hy
      exact Subtype.ext ((project_coverPoint hoff).trans (congrArg Subtype.val hY).symm)
    have hp : π₀ x ∈ e.target := by
      show coverPoint K n c (s • x) ∈ e.target
      rw [hq _ he]
      exact e.map_source he
    let f (p : Complement K) := s⁻¹ • e.symm p
    refine ⟨f,?_,?_,?_⟩
    · have hf : ContDiff ℝ ∞ (fun w : Sp => s⁻¹ • w) := (s⁻¹ • ContinuousLinearMap.id ℝ Sp).contDiff
      exact hf.contMDiff.contMDiffAt.comp _ (hI.contMDiffAt (e.open_target.mem_nhds hp))
    · filter_upwards [e.open_target.mem_nhds hp] with p h
      change coverPoint K n c (s • s⁻¹ • e.symm p) = p
      rw [smul_inv_smul₀ hs.ne',hq _ (e.map_target h),e.right_inv h]
    · have hpre : (fun w : Sp => s • w) ⁻¹' e.source ∈ 𝓝 x :=
        (e.open_source.preimage hd.continuous).mem_nhds he
      filter_upwards [hpre] with y hy
      change s • y ∈ e.source at hy
      change s⁻¹ • e.symm (coverPoint K n c (s • y)) = y
      rw [hq _ hy,e.left_inv hy,inv_smul_smul₀ hs.ne']
  · refine scaled_rows (n := n) (Nat.cast_ne_zero.mpr hn.ne') (coverPoint K n c) (W₀ 1) hs
      (fun x hx => (hsm x (h2 hx)).1) ?_
    intro x hx i j
    rw [(hsm x (h2 hx)).2 i j,sub_self,abs_zero]
    norm_num

private theorem axis_image (hn : 0 < n) (hr : 0 < R) (hR : R ≤ innerRadius K)
    (hs : 0 < s) (hb : closedBall (0:Sp) (s*2) ⊆ Ω K c R) {r : ℝ} (hr₂ : r ≤ 2) :
    (fun x : Sp => coverPoint K n c (s • x)) '' W₀ r =
      (Subtype.val : Complement K → UnitS3) ⁻¹' (axisCover K n c '' ball (0:Sp) (s*r)) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨s • x,(scale_ball hs x r).mpr hx.1,
      (axis_projects hn hr hR (shrink_good hs hb
        (show x ∈ W₀ 2 from ⟨ball_subset_ball hr₂ hx.1,hx.2⟩))).symm⟩
  · rintro p ⟨z,hz,he⟩
    have hoff : axisCover K n c z ∉ range K := by
      rw [he]
      exact point_not_mem_image p
    refine ⟨s⁻¹ • z,⟨?_,?_⟩,?_⟩
    · apply (scale_ball hs _ r).mp
      rw [smul_inv_smul₀ hs.ne']
      exact hz
    · change N (s⁻¹ • z) ≠ 0
      rw [map_smul]
      exact smul_ne_zero (inv_ne_zero hs.ne') (axis_nonzero hoff)
    · apply Subtype.ext
      change (coverPoint K n c (s • s⁻¹ • z)).val = p.val
      rw [smul_inv_smul₀ hs.ne',project_coverPoint hoff,he]


private abbrev plateau (K : Representative) (c : Circle) (R : ℝ) :=
  complementTubeBall K R ∩ {q : Complement K | (tubeInverse K q).1 ∈ tubeLongitudeArc c}

private theorem plateau_mem (hn : 0 < n) (hr : 0 < R) (hR : R ≤ innerRadius K)
    {z : Sp} (hz : z ∈ D₀ K c R) : coverPoint K n c z ∈ plateau K c R := by
  let A := tubeArclengthSpatialChart K c
  let y := A.symm z
  have hy := spatial_region_data K c hz.1
  have hv : ‖(tubeSourceCover n y).2‖ < R := by
    change ‖NormalCone.coverMap n y.2‖ < R
    rw [NormalCone.coverMap_norm]
    exact hy.2
  have he := (axis_projects hn hr hR hz).symm
  have hInv : tubeInverse K (coverPoint K n c z) = tubeSourceCover n y := by
    unfold tubeInverse
    rw [← he]
    exact (tubularHomeomorph K).left_inv (hv.trans_le (hR.trans (inner_radius_le_tube K)))
  refine ⟨⟨tubeSourceCover n y,hv,he⟩,?_⟩
  change (tubeInverse K (coverPoint K n c z)).1 ∈ tubeLongitudeArc c
  rw [hInv]
  have ht := A.map_target hy.1
  unfold A at ht
  rw [tubeArclengthSpatialChart_source] at ht
  exact ht

private theorem plateau_degree (hn : 0 < n) (hr : 0 < R) (hR : R ≤ innerRadius K)
    (c₀ : Circle) (A : Set (Complement K)) (hA : MeasurableSet A) :
    V₃ (coverPoint K n c₀ ⁻¹' A ∩ D₀ K c₀ R) =
      (n:ℝ≥0∞) * patchedConeMeasure K (n:ℝ) (A ∩ plateau K c₀ R) := by
  let D := D₀ K c₀ R
  let inc := (Subtype.val : Complement K → UnitS3)
  let V := plateau K c₀ R
  let Φ := axisCover K n c₀
  let μ := patchedConeMeasure K (n:ℝ)
  have hInc : MeasurableEmbedding inc :=
    MeasurableEmbedding.subtype_coe (complement_isOpen K).measurableSet
  have hA' : MeasurableSet (inc '' A) := hInc.measurableSet_image.mpr hA
  obtain ⟨_,hD,hoff,_,_,hm,hvol,hmap⟩ :=
    the_original_end_axis_cover_has_its_actual_flat_arclength_geometry
      K n hn (Nat.cast_ne_zero.mpr hn.ne') c₀ R hr hR
  have hmeas : AEMeasurable Φ (V₃.restrict D) := by
    rw [hvol] at hm
    exact hm
  have hmass : Measure.map Φ (V₃.restrict D) = (n:ℝ≥0∞) • Measure.map inc (μ.restrict V) := by
    rw [hvol] at hmap
    exact hmap
  have he : coverPoint K n c₀ ⁻¹' A ∩ D₀ K c₀ R = Φ ⁻¹' (inc '' A) ∩ D := by
    ext z
    constructor
    · intro h
      exact ⟨⟨coverPoint K n c₀ z,h.1,project_coverPoint (hoff z h.2)⟩,h.2⟩
    · rintro ⟨⟨p,hp,hpz⟩,hz⟩
      have hq : p = coverPoint K n c₀ z :=
        Subtype.ext (hpz.trans (project_coverPoint (hoff z hz)).symm)
      rw [hq] at hp
      exact ⟨hp,hz⟩
  rw [he]
  change V₃ (Φ ⁻¹' (inc '' A) ∩ D) = (n:ℝ≥0∞) * μ (A ∩ V)
  calc
    _ = Measure.map Φ (V₃.restrict D) (inc '' A) := by
      rw [Measure.map_apply_of_aemeasurable hmeas hA',Measure.restrict_apply' (show MeasurableSet D from hD.measurableSet)]
    _ = _ := by
      rw [hmass,Measure.smul_apply,smul_eq_mul,Measure.map_apply hInc.measurable hA',
        preimage_image_eq _ hInc.injective,Measure.restrict_apply hA]

private theorem axis_mass (hn : 0 < n) (hr : 0 < R) (hR : R ≤ innerRadius K)
    (hs : 0 < s) (hb : closedBall (0:Sp) (s*2) ⊆ Ω K c R) :
    let π₀ := fun x : Sp => coverPoint K n c (s • x)
    let μ := patchedConeMeasure K (n:ℝ)
    ∃ C : ℝ, Measure.map π₀ unitMass ≤ ENNReal.ofReal C • μ ∧
      μ.restrict (π₀ '' W₀ 1) ≤ ENNReal.ofReal C • Measure.map π₀ unitMass := by
  intro π₀ μ
  let X := π₀ '' W₀ 1
  let Φ := axisCover K n c
  let D := D₀ K c R
  let V := plateau K c R
  let W := Ω K c R
  have hb₁ : closedBall (0:Sp) s ⊆ W :=
    (closedBall_subset_closedBall (show s ≤ s*2 by linarith)).trans hb
  have hx : X = (Subtype.val : Complement K → UnitS3) ⁻¹' (Φ '' ball (0:Sp) s) := by
    simpa only [mul_one] using
      axis_image hn hr hR hs hb (r := 1) (by norm_num)
  have ho : IsOpen (Φ '' ball (0:Sp) s) :=
    (the_same_original_axis_ball_deck_invariant_values_descend_to_their_actual_tube
      K n hn.ne' c R hr hR 0 s hs (map_zero N) hb₁).1.2.2.1
  have hX : MeasurableSet X := by
    rw [hx]
    exact (ho.preimage continuous_subtype_val).measurableSet
  have hXV : X ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact plateau_mem hn hr hR (shrink_good hs hb
      (show x ∈ W₀ 2 from ⟨ball_subset_ball (by norm_num) hx.1,hx.2⟩))
  obtain ⟨hW,hD,_,_,_,_,hvol,_⟩ :=
    the_original_end_axis_cover_has_its_actual_flat_arclength_geometry
      K n hn (Nat.cast_ne_zero.mpr hn.ne') c R hr hR
  have hm : Measurable π₀ := (measure_coverPoint K n c).comp
    (show Continuous (fun x : Sp => s • x) from (s • ContinuousLinearMap.id ℝ Sp).continuous).measurable
  refine axis_comparison μ (coverPoint K n c) W D V X n hW.measurableSet hD.measurableSet
    hX hvol hXV (plateau_degree hn hr hR c) hn hs (ball_subset_closedBall.trans hb₁) ?_
    hm.aemeasurable
  intro z hz
  rw [hx,mem_preimage,axis_projects hn hr hR hz]
  constructor
  · rintro ⟨w,hw,hwe⟩
    have hnorm := (axis_orbit_and_ball n c hR (hb₁ (ball_subset_closedBall hw)) hz.1 hwe).2
    exact mem_ball_zero_iff.mpr (hnorm.symm.le.trans_lt (mem_ball_zero_iff.mp hw))
  · intro h
    exact ⟨z,h,rfl⟩

theorem axis_sheet_and_mass :
    ∀ {K : Representative} {n : ℕ} {c : Circle} {R s : ℝ},
    0 < n → 0 < R → R ≤ innerRadius K →
    0 < s → closedBall (0:Sp) (s*2) ⊆ Ω K c R →
    (let π₀ := fun x : Sp => coverPoint K n c (s • x);
      (∀ x ∈ W₀ 2, ContMDiffAt 𝓘(ℝ,Sp) (𝓡 3) ∞ π₀ x) ∧
      (∀ x ∈ W₀ 2, ∃ f : Complement K → Sp, Smooth f (π₀ x) ∧
        π₀ ∘ f =ᶠ[𝓝 (π₀ x)] id ∧ f ∘ π₀ =ᶠ[𝓝 x] id) ∧
      ∃ C : ℝ, 0 ≤ C ∧ Forward n π₀ (W₀ 1) C ∧ Backward n π₀ (W₀ 1) C) ∧
    (let π₀ := fun x : Sp => coverPoint K n c (s • x);
      let μ := patchedConeMeasure K (n:ℝ);
      ∃ C : ℝ, Measure.map π₀ unitMass ≤ ENNReal.ofReal C • μ ∧
        μ.restrict (π₀ '' W₀ 1) ≤ ENNReal.ofReal C • Measure.map π₀ unitMass) := by
  intro K n c R s hn hr hR hs hb
  exact ⟨axis_sheet hn hr hR hs hb,axis_mass hn hr hR hs hb⟩

private theorem checkedExpected :
  ∀ {K : Representative} {n : ℕ} {c : Circle} {R s : ℝ},
    0 < n → 0 < R → R ≤ innerRadius K →
    0 < s → closedBall (0:Sp) (s*2) ⊆ Ω K c R →
    (let π₀ := fun x : Sp => coverPoint K n c (s • x);
      (∀ x ∈ W₀ 2, ContMDiffAt 𝓘(ℝ,Sp) (𝓡 3) ∞ π₀ x) ∧
      (∀ x ∈ W₀ 2, ∃ f : Complement K → Sp, Smooth f (π₀ x) ∧
        π₀ ∘ f =ᶠ[𝓝 (π₀ x)] id ∧ f ∘ π₀ =ᶠ[𝓝 x] id) ∧
      ∃ C : ℝ, 0 ≤ C ∧ Forward n π₀ (W₀ 1) C ∧ Backward n π₀ (W₀ 1) C) ∧
    (let π₀ := fun x : Sp => coverPoint K n c (s • x);
      let μ := patchedConeMeasure K (n:ℝ);
      ∃ C : ℝ, Measure.map π₀ unitMass ≤ ENNReal.ofReal C • μ ∧
        μ.restrict (π₀ '' W₀ 1) ≤ ENNReal.ofReal C • Measure.map π₀ unitMass) := axis_sheet_and_mass

end KnotHolonomy.ProofExecution20261113.OriginalOneSmallAxisSheetHasBothVelocityAndMassBounds
