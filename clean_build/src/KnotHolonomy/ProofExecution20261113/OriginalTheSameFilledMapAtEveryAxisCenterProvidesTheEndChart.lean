import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryPointProvidesTheActualEndChart
import KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAxisUsesOneDeckOrbitAndOneFilledMap
import KnotHolonomy.ProofExecution20261113.OriginalOneSmallAxisSheetHasBothVelocityAndMassBounds
import KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeSource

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
open private Frame Frame.π from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private Large Large.F Large.W Large.region finiteOffset from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
open private Ambient AxisAt AxisAt.mk N from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
open ReferenceConnection
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.FullContracts20261013
open OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
open OriginalAxisBallDeckInvariantValuesDescendToTheirActualTube
open private Sp scale_ball from KnotHolonomy.ProofExecution20261113.OriginalBothActualEndChartsRescaleTheMeasureAndVelocity
open private axisCover from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAxisValuesKeepTheirActualDeckCovariance
open private spatial_region_target spatial_region_source from
  KnotHolonomy.ProofExecution20261113.OriginalAxisBallDeckInvariantValuesDescendToTheirActualTube
open private W₀ D₀ Ω ψ₀ coverPoint axisBaseMap shrink_good axis_zero ordinary_zero_normal
  filled_zero covered_eq_base W₀_connected project_coverPoint from
  KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAxisUsesOneDeckOrbitAndOneFilledMap
open private axis_nonzero axis_projects axis_image from KnotHolonomy.ProofExecution20261113.OriginalOneSmallAxisSheetHasBothVelocityAndMassBounds
open private AtEnd from KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryPointProvidesTheActualEndChart

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFilledMapAtEveryAxisCenterProvidesTheEndChart

variable {K : Representative} {n : ℕ} {c : Circle} {R s : ℝ} {Γ : Type} [Group Γ]
    {ψ : Matrix2 →L[ℝ] ℍ}

private theorem W_cut {r t : ℝ} (h : r ≤ t) :
    W₀ t ∩ ball (0:Sp) r = W₀ r := by
  ext z
  exact ⟨fun hz => ⟨hz.2,hz.1.2⟩,
    fun hz => ⟨⟨ball_subset_ball h hz.1,hz.2⟩,hz.1⟩⟩

private theorem axis_ball (hn : 0 < n) (hr : 0 < R) (hR : R ≤ innerRadius K)
    {z : Sp} {r : ℝ} (hz : N z = 0) (h : 0 < r) (hb : closedBall z r ⊆ Ω K c R) :
    axisCover K n c '' ball z r = ψ₀ K c '' ball z r ∧
    IsOpen (axisCover K n c '' ball z r) ∧
    ψ₀ K c z ∈ axisCover K n c '' ball z r := by
  obtain ⟨he,_,ho,hm⟩ :=
    (the_same_original_axis_ball_deck_invariant_values_descend_to_their_actual_tube
      K n hn.ne' c R hr hR z r h hz hb).1
  refine ⟨he,ho,?_⟩
  rw [← covered_eq_base K n c hz]
  exact hm

private theorem axis_onto (hn : 0 < n) (hr : 0 < R) (hR : R ≤ innerRadius K)
    (hs : 0 < s) (hb : closedBall (0:Sp) (s*2) ⊆ Ω K c R)
    {a : Sp} (ha : a ∈ ball (0:Sp) 1) (ha₀ : N a = 0) (r : ℝ) (h : 0 < r) :
    ∀ᶠ u in 𝓝 (ψ₀ K c (s • a)), ∀ p : Complement K, p.val = u →
      ∃ y : Sp, ‖y - a‖ < r ∧ N y ≠ 0 ∧ coverPoint K n c (s • y) = p := by
  have ha' : s • a ∈ ball (0:Sp) (s*2) :=
    (scale_ball hs a 2).mpr (ball_subset_ball (by norm_num) ha)
  obtain ⟨d,hd,hb'⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds ha')
  let t := min (d/2) (s*r)
  have ht : 0 < t := by unfold t; positivity
  have hc : closedBall (s • a) t ⊆ Ω K c R :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (show d/2 < d by linarith))).trans
      (hb'.trans (ball_subset_closedBall.trans hb))
  have hz : N (s • a) = 0 := by rw [map_smul,ha₀,smul_zero]
  obtain ⟨_,ho,hm⟩ := axis_ball hn hr hR hz ht hc
  filter_upwards [ho.mem_nhds hm] with u hu
  intro p he
  obtain ⟨z,hz,hze⟩ := hu
  have hp := hze.trans he.symm
  have hoff : axisCover K n c z ∉ range K := hp.symm ▸ point_not_mem_image p
  refine ⟨s⁻¹ • z,?_,?_,?_⟩
  · have hdist : dist z (s • a) = s * ‖s⁻¹ • z - a‖ := by
      calc
        _ = ‖s • (s⁻¹ • z - a)‖ := by rw [smul_sub,smul_inv_smul₀ hs.ne',dist_eq_norm]
        _ = _ := by rw [norm_smul,Real.norm_of_nonneg hs.le]
    have hlt := (mem_ball.mp hz).trans_le (show t ≤ s*r from min_le_right _ _)
    rw [hdist] at hlt
    exact (mul_lt_mul_iff_right₀ hs).mp hlt
  · rw [map_smul]
    exact smul_ne_zero (inv_ne_zero hs.ne') (axis_nonzero hoff)
  · rw [smul_inv_smul₀ hs.ne']
    exact Subtype.ext ((project_coverPoint hoff).trans hp)

private theorem axis_at {J : SmoothConnection K} (H : Large n ψ J Γ)
    (hn : 0 < n) (hr : 0 < R) (hR : R ≤ innerRadius K)
    (hs : 0 < s) (hb : closedBall (0:Sp) (s*2) ⊆ Ω K c R)
    (hπ : Frame.π (Large.F H) = fun z : Sp => coverPoint K n c (s • z))
    (hW : Large.W H = W₀ 1)
    {a : Sp} (ha : a ∈ ball (0:Sp) 1) (ha₀ : N a = 0) :
    Nonempty (AxisAt H (axisBaseMap K n) (ψ₀ K c (s • a))) := by
  let A := tubeArclengthSpatialChart K c
  let B := tubularHomeomorph K
  let U := fun x : Sp => ψ₀ K c (s • x)
  let V := fun p : UnitS3 => s⁻¹ • A (B.symm p)
  have hU : ContMDiff 𝓘(ℝ,Sp) (𝓡 3) ∞ U := by
    have hd : ContDiff ℝ ∞ (fun x : Sp => s • x) := (s • ContinuousLinearMap.id ℝ Sp).contDiff
    exact (tubeMap_contMDiff K).comp
      ((tubeArclengthSpatialChart_symm_contMDiff K c).comp hd.contMDiff)
  have hv (z) (hz : z ∈ Ω K c R) : V (ψ₀ K c z) = s⁻¹ • z ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ,Sp) ∞ V (ψ₀ K c z) := by
    have ht := spatial_region_target K c R hz
    have hq := spatial_region_source K c hR hz
    have hi : B.symm (ψ₀ K c z) = A.symm z := B.left_inv hq
    have hsA : B.symm (ψ₀ K c z) ∈ A.source := hi.symm ▸ A.map_target ht
    have hsB : ψ₀ K c z ∈ B.target := B.map_source hq
    constructor
    · unfold V
      rw [hi,A.right_inv ht]
    · have hf : ContDiff ℝ ∞ (fun x : Sp => s⁻¹ • x) := (s⁻¹ • ContinuousLinearMap.id ℝ Sp).contDiff
      exact hf.contMDiff.contMDiffAt.comp _
        ((tubeArclengthSpatialChart_contMDiffAt K c hsA).comp _
          ((tubularHomeomorph_contMDiffOn_symm K).contMDiffAt (B.open_target.mem_nhds hsB)))
  refine ⟨AxisAt.mk a ha₀ U V rfl hU.continuous.continuousAt ?_ ?_ ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds ha] with x hx
    intro hxN
    have hx' := shrink_good hs hb (show x ∈ W₀ 2 from
      ⟨ball_subset_ball (by norm_num) hx,hxN⟩)
    refine ⟨hW.symm ▸ (show x ∈ W₀ 1 from ⟨hx,hxN⟩),hU x,?_,?_⟩
    · exact nativeTubeSource_not_mem_knot K
        ⟨A.symm (s • x),spatial_region_source K c hR hx'.1,hx'.2⟩
    · rw [hπ]
      exact (axis_projects hn hr hR hx').trans (filled_zero hR n hx'.1).symm
  · have h1 : closedBall (0:Sp) (s*1) ⊆ Ω K c R :=
      (closedBall_subset_closedBall (by linarith)).trans hb
    obtain ⟨he,ho,_⟩ := axis_ball hn hr hR (map_zero N) (show 0 < s*1 by positivity) h1
    rw [he] at ho
    have ha' : U a ∈ ψ₀ K c '' ball (0:Sp) (s*1) := ⟨s • a,(scale_ball hs _ 1).mpr ha,rfl⟩
    filter_upwards [ho.mem_nhds ha'] with p hp
    intro hp'
    obtain ⟨z,hz,rfl⟩ := hp
    have hz' := h1 (ball_subset_closedBall hz)
    have hnz : N z ≠ 0 := by
      intro h
      exact hp' ⟨_,(ordinary_zero_normal K c h).symm⟩
    obtain ⟨hV,hsm⟩ := hv z hz'
    refine ⟨?_,hsm,?_⟩
    · rw [hV,hW]
      refine ⟨(scale_ball hs _ 1).mp ?_,?_⟩
      · rw [smul_inv_smul₀ hs.ne']
        exact hz
      · change N (s⁻¹ • z) ≠ 0
        rw [map_smul]
        exact smul_ne_zero (inv_ne_zero hs.ne') hnz
    · rw [hπ,hV]
      change (coverPoint K n c (s • s⁻¹ • z)).val = axisBaseMap K n (ψ₀ K c z)
      rw [smul_inv_smul₀ hs.ne']
      exact (axis_projects hn hr hR (show z ∈ D₀ K c R from ⟨hz',hnz⟩)).trans
        (filled_zero hR n hz').symm
  · rw [hπ]
    exact axis_onto hn hr hR hs hb ha ha₀


/-- The actual projection and the actual deck domain suffice for all four
ambient obligations.  No extension of the developing gauge is needed. -/
theorem axis_finished :
    ∀ {K : Representative} {n : ℕ} {c : Circle} {R s : ℝ} {Γ : Type} [Group Γ]
    {ψ : Matrix2 →L[ℝ] ℍ} (J : FlatConnection K) (H : Large n ψ J.val Γ),
    0 < n → 0 < R → R ≤ innerRadius K → 0 < s →
    closedBall (0:Sp) (s*2) ⊆ Ω K c R →
    Frame.π (Large.F H) = (fun z : Sp => coverPoint K n c (s • z)) →
    Large.W H = W₀ 1 →
    AtEnd n J.val (axisBaseMap K n) Γ ψ (K c) := by
  intro K n c R s Γ _ ψ J H hn hr hR hs hb hπ hW
  let Φ := fun x : Sp => axisCover K n c (s • x)
  let Z := Large.W H ∩ ball (0:Sp) (3/4)
  have hz : Z = W₀ (3/4) := by unfold Z; rw [hW,W_cut (r := 3/4) (t := 1) (by norm_num)]
  have hπ' (x) (hx : x ∈ W₀ 1) : ((Frame.π (Large.F H)) x).val = Φ x := by
    rw [hπ]
    exact axis_projects hn hr hR (shrink_good hs hb
      (show x ∈ W₀ 2 from ⟨ball_subset_ball (by norm_num) hx.1,hx.2⟩))
  have hc : Continuous Φ :=
    ((tubeMap_contMDiff K).continuous.comp
      ((tubeSourceCover_continuous n).comp
        (tubeArclengthSpatialChart_symm_contMDiff K c).continuous)).comp
        (show Continuous (fun x : Sp => s • x) from (s • ContinuousLinearMap.id ℝ Sp).continuous)
  have hcl : closure (Ambient ((Frame.π (Large.F H)) '' Z)) ⊆
      Φ '' closedBall (0:Sp) (3/4) := by
    refine closure_minimal ?_ ((isCompact_closedBall _ _).image hc).isClosed
    rintro _ ⟨_,⟨z,hz',rfl⟩,rfl⟩
    exact ⟨z,ball_subset_closedBall hz'.2,(hπ' z (hW ▸ hz'.1)).symm⟩
  have h1 : closedBall (0:Sp) (3/4) ⊆ ball (0:Sp) 1 := closedBall_subset_ball (by norm_num)
  refine ⟨J,H,⟨0,by intro p hp; simp⟩,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,he⟩ := hcl hp
    have hd : x ∈ W₀ 1 := by
      refine ⟨h1 hx,?_⟩
      have hoff : Φ x ∉ range K := by rw [he]; exact point_not_mem_image p
      have hne : N (s • x) ≠ 0 := axis_nonzero (K := K) (n := n) (c := c) (z := s • x) hoff
      change N x ≠ 0
      exact fun h => hne (by rw [map_smul,h,smul_zero])
    exact ⟨x,hW.symm ▸ hd,Subtype.ext ((hπ' x hd).trans he)⟩
  · change IsPreconnected Z
    rw [hz]
    exact W₀_connected _ (by norm_num)
  · intro u hu hu'
    obtain ⟨x,hx,hxu⟩ := hcl hu
    have ha : N x = 0 := by
      by_contra h
      have he := (hπ' x ⟨h1 hx,h⟩).trans hxu
      exact point_not_mem_image ((Frame.π (Large.F H)) x) (he.symm ▸ hu')
    have hu₀ : ψ₀ K c (s • x) = u :=
      (covered_eq_base K n c (show N (s • x) = 0 by rw [map_smul,ha,smul_zero])).symm.trans hxu
    rw [← hu₀]
    exact axis_at H hn hr hR hs hb hπ hW (h1 hx) ha
  · have hsub : closedBall (0:Sp) (s*(1/4)) ⊆ Ω K c R :=
      (closedBall_subset_closedBall (by linarith)).trans hb
    obtain ⟨_,ho,_⟩ := axis_ball hn hr hR (map_zero N) (show 0 < s*(1/4) by positivity) hsub
    refine ⟨_,ho,?_,⟨0,mem_ball_self (by positivity),axis_zero K n c⟩⟩
    intro p hp
    rw [hπ,hW,W_cut (r := 1/4) (t := 1) (by norm_num),
      axis_image hn hr hR hs hb (r := 1/4) (by norm_num)]
    exact hp

private theorem checkedExpected :
  ∀ {K : Representative} {n : ℕ} {c : Circle} {R s : ℝ} {Γ : Type} [Group Γ]
    {ψ : Matrix2 →L[ℝ] ℍ} (J : FlatConnection K) (H : Large n ψ J.val Γ),
    0 < n → 0 < R → R ≤ innerRadius K → 0 < s →
    closedBall (0:Sp) (s*2) ⊆ Ω K c R →
    Frame.π (Large.F H) = (fun z : Sp => coverPoint K n c (s • z)) →
    Large.W H = W₀ 1 →
    AtEnd n J.val (axisBaseMap K n) Γ ψ (K c) := axis_finished

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFilledMapAtEveryAxisCenterProvidesTheEndChart
