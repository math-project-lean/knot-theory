import KnotHolonomy.ProofExecution20261113.OriginalBothActualEndChartsRescaleTheMeasureAndVelocity
import KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
import KnotHolonomy.ProofExecution20261113.OriginalEndConeMetricHasItsActualNormalizedSpatialCells
import KnotHolonomy.ProofExecution20261113.OriginalEndConeCompactChartsHaveTheirActualFirstJetEstimate
import KnotHolonomy.ProofExecution20261113.OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows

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
open private Read Smooth from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private Frame Frame.mk Frame.D Frame.π Frame.inv Frame.smooth Frame.G from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private readA from
  KnotHolonomy.ProofExecution20261113.OriginalTheLiftedTagsControlActualFlatRows
open private Large Large.mk Large.F Large.W Large.region finiteOffset from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
open private Ambient AxisAt from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
open private ordinary from
  KnotHolonomy.ProofExecution20261113.OriginalThePuncturedCutCostsOnlyOneSmallError
open private vel from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledGaugeControlsAllPhysicalCosts
open private ext shift pointAt coordAt chartDomain point_inverse coord_inverse coord_continuousOn
  chart_domain_open coord_in_domain point_contMDiffOn normalized_measure from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeCompactChartsHaveTheirActualFirstJetEstimate
open private Sp unitMass scale_ball regular_comparison from
  KnotHolonomy.ProofExecution20261113.OriginalBothActualEndChartsRescaleTheMeasureAndVelocity
open OriginalBothActualEndChartsRescaleTheMeasureAndVelocity
open OriginalEndConeMetricHasItsActualNormalizedSpatialCells
open OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryPointProvidesTheActualEndChart

variable {K : Representative} {n : ℕ}

private def AtEnd (n : ℕ) (Base : SmoothConnection K) (T : UnitS3 → UnitS3)
    (Γ : Type) [Group Γ] (ψ : Matrix2 →L[ℝ] ℍ) (q : UnitS3) : Prop :=
  ∃ (J : FlatConnection K) (H : Large n ψ J.val Γ),
    finiteOffset n Base J.val (Large.region H) ∧
    (∀ p : Complement K, p.val ∈ closure (Ambient
      ((Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : Sp) (3/4)))) → p ∈ (Large.region H)) ∧
    IsPreconnected ((Large.W H) ∩ Metric.ball (0 : Sp) (3/4)) ∧
    (∀ x ∈ closure (Ambient ((Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : Sp) (3/4)))),
      x ∈ range K → Nonempty (AxisAt H T x)) ∧
    ∃ core : Set UnitS3, IsOpen core ∧
      (∀ p : Complement K, p.val ∈ core →
        p ∈ (Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : Sp) (1/4))) ∧ q ∈ core

/-- Ordinary balls may use the connection with identically zero matrix form.
Only the bound on the offset is local. -/
private theorem empty_form (K : Representative) :
    ∃ J : FlatConnection K, ∀ p v, J.val.val p v = 0 := by
  let Z : TangentMatrixForm (𝓡 3) (M := Complement K) := 0
  let A : SmoothConnection K := ⟨Z,fun _ _ => su2.toSubmodule.zero_mem,contMDiff_const⟩
  have hz (p : Complement K) : complementChartForm K Z p = fun _ => 0 := by
    funext w
    apply ContinuousLinearMap.ext
    intro v
    rfl
  refine ⟨⟨A,?_⟩,fun _ _ => rfl⟩
  intro p
  change complementCurvature K Z p = 0
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [complementCurvature_apply,hz]
  simp [matrixFormCurvature]

private theorem regular_finished {Base : SmoothConnection K} {T : UnitS3 → UnitS3}
    {Γ : Type} [Group Γ] {ψ : Matrix2 →L[ℝ] ℍ} (hn : 0 < (n:ℝ))
    (q : Complement K) (J : FlatConnection K) (H : Large n ψ J.val Γ)
    (hD : Frame.D (Large.F H) = Metric.ball (0:Sp) 2) (hq : Frame.π (Large.F H) 0 = q) :
    AtEnd n Base T Γ ψ q.val := by
  let F := Large.F H
  let π₀ := Frame.π F
  have hW : Large.W H = Metric.ball (0:Sp) 1 := by
    change Frame.D F ∩ Metric.ball (0:Sp) 1 = _
    rw [show Frame.D F = Metric.ball (0 : Sp) 2 from hD, inter_eq_self_of_subset_right (ball_subset_ball (show (1:ℝ) ≤ 2 by norm_num))]
  have b : closedBall (0:Sp) 1 ⊆ Frame.D F := by
    rw [show Frame.D F = Metric.ball (0 : Sp) 2 from hD]
    exact closedBall_subset_ball (by norm_num)
  have hc : ContinuousOn π₀ (closedBall (0:Sp) 1) :=
    fun _ hx => (Frame.smooth F _ (b hx)).continuousAt.continuousWithinAt
  have ho : finiteOffset n Base J.val (Large.region H) := by
    obtain ⟨hcnt,_⟩ :=
      the_same_continuous_smooth_physical_difference_is_bounded_and_square_integrable_from_local_axis_control
        K n hn Base J.val
    obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:Sp) 1).image_of_continuousOn hc
      ).exists_bound_of_continuousOn hcnt.continuousOn
    refine ⟨C,?_⟩
    rintro p ⟨x,hx,rfl⟩
    exact hC _ ⟨x,ball_subset_closedBall (hW ▸ hx : x ∈ Metric.ball (0:Sp) 1),rfl⟩
  let Z := (Large.W H) ∩ Metric.ball (0:Sp) (3/4)
  have hz : Z = Metric.ball (0:Sp) (3/4) := by
    unfold Z
    rw [hW,inter_eq_self_of_subset_right (ball_subset_ball (show (3:ℝ)/4 ≤ 1 by norm_num))]
  let Y := (Large.W H) ∩ Metric.ball (0:Sp) (1/4)
  have hy : IsOpen Y := by
    unfold Y
    rw [hW]
    exact isOpen_ball.inter isOpen_ball
  have hb₀ : closedBall (0:Sp) (3/4) ⊆ Large.W H := by
    rw [hW]
    exact closedBall_subset_ball (by norm_num)
  have hcl : closure (Ambient (π₀ '' Z)) ⊆ Ambient (Large.region H) := by
    have he : IsCompact (Ambient (π₀ '' closedBall (0:Sp) (3/4))) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        (hc.mono (closedBall_subset_closedBall (show (3:ℝ)/4 ≤ 1 by norm_num)))).image continuous_subtype_val
    have hz₀ : Z ⊆ closedBall (0:Sp) (3/4) := by rw [hz]; exact ball_subset_closedBall
    exact (closure_minimal (image_mono (image_mono hz₀))
      he.isClosed).trans (image_mono (image_mono hb₀))
  refine ⟨J,H,ho,?_,?_,?_,Ambient (π₀ '' Y),?_,?_,?_⟩
  · intro p hp
    obtain ⟨p',hp',he⟩ := hcl hp
    exact (Subtype.ext he : p' = p) ▸ hp'
  · change IsPreconnected Z
    rw [hz]
    exact (convex_ball _ _).isPreconnected
  · intro x hx hx'
    obtain ⟨p,_,he⟩ := hcl hx
    exact (point_not_mem_image p (he.symm ▸ hx')).elim
  · apply (complement_isOpen K).isOpenEmbedding_subtypeVal.isOpenMap
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨f,hf,hr,hl⟩ := Frame.inv F x hx.1.1
    have he : f (π₀ x) = x := hl.eq_of_nhds
    have hy' : f (π₀ x) ∈ Y := he.symm ▸ hx
    have hnear := (hf.continuousAt : Tendsto f _ _).eventually
      (hy.mem_nhds hy' : ∀ᶠ z in 𝓝 (f (π₀ x)), z ∈ Y)
    filter_upwards [hnear,hr] with p hp he'
    exact ⟨f p,hp,he'⟩
  · rintro p ⟨q',hq',he⟩
    exact (Subtype.ext he : q' = p) ▸ hq'
  · refine ⟨q,⟨0,⟨?_,mem_ball_self (by norm_num)⟩,hq⟩,rfl⟩
    rw [hW]
    exact mem_ball_self (by norm_num)


section

variable (q : Complement K) (L : Sp ≃L[ℝ] Sp)

private theorem chart_smooth {w : Sp} (hw : shift q L w ∈ (ext q).target) :
    ContMDiffAt 𝓘(ℝ,Sp) (𝓡 3) ∞ (pointAt q L) w := by
  have h : Continuous (shift q L) := continuous_const.add L.continuous
  exact (point_contMDiffOn q L).contMDiffAt
    (((isOpen_extChartAt_target q).preimage h).mem_nhds hw)

private theorem chart_deriv {w : Sp} (hw : shift q L w ∈ (ext q).target)
    (v : Sp) :
    vel (pointAt q L) w v =
      mfderiv 𝓘(ℝ,Sp) (𝓡 3) (ext q).symm (shift q L w) (L v) := by
  have h := (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hw)
  have he : HasFDerivAt (shift q L) L.toContinuousLinearMap w :=
    L.toContinuousLinearMap.hasFDerivAt.const_add (ext q q)
  change mfderiv 𝓘(ℝ,Sp) (𝓡 3) ((ext q).symm ∘ shift q L) w v = _
  have dh : mfderiv 𝓘(ℝ,Sp) 𝓘(ℝ,Sp) (shift q L) w v = L v := by
    rw [mfderiv_eq_fderiv]
    exact DFunLike.congr_fun he.fderiv v
  rw [mfderiv_comp (f := shift q L) w (h.mdifferentiableAt (by simp))
    (mdifferentiableAt_iff_differentiableAt.mpr he.differentiableAt)]
  exact congrArg (fun z : Sp => mfderiv 𝓘(ℝ,Sp) (𝓡 3) (ext q).symm (shift q L w) z) dh

private theorem regular_data (hn : (n:ℝ) ≠ 0) {s : ℝ} (hs : 0 < s)
    (ht : ∀ w ∈ closedBall (0:Sp) (s*2), shift q L w ∈ (ext q).target) :
    let π₀ := fun x : Sp => pointAt q L (s • x)
    let D := Metric.ball (0:Sp) 2
    let W := D ∩ Metric.ball (0:Sp) 1
    let μ := patchedConeMeasure K (n:ℝ)
    (∀ x ∈ D, ContMDiffAt 𝓘(ℝ,Sp) (𝓡 3) ∞ π₀ x) ∧
    (∀ x ∈ D, ∃ f : Complement K → Sp, Smooth f (π₀ x) ∧
      π₀ ∘ f =ᶠ[𝓝 (π₀ x)] id ∧ f ∘ π₀ =ᶠ[𝓝 x] id) ∧
    InjOn π₀ D ∧
    ∃ c : ℝ, Measure.map π₀ unitMass ≤ ENNReal.ofReal c • μ ∧
      μ.restrict (π₀ '' W) ≤ ENNReal.ofReal c • Measure.map π₀ unitMass := by
  intro π₀ D W μ
  have hts (w) (hw : w ∈ closedBall (0:Sp) s) :=
    ht w (closedBall_subset_closedBall (show s ≤ s*2 by linarith) hw)
  have htd (w) (hw : w ∈ D) :=
    ht (s • w) (ball_subset_closedBall ((scale_ball hs w 2).mpr hw))
  have h1 : Metric.ball (0:Sp) 1 ⊆ D := ball_subset_ball (by norm_num)
  have hπ : ∀ x ∈ D, ContMDiffAt 𝓘(ℝ,Sp) (𝓡 3) ∞ π₀ x := by
    have hd : ContDiff ℝ ∞ (fun w : Sp => s • w) :=
      (s • ContinuousLinearMap.id ℝ Sp).contDiff
    exact fun x hx => (chart_smooth q L (htd x hx)).comp x hd.contMDiff.contMDiffAt
  let f := fun p => s⁻¹ • coordAt q L p
  have hf (x) (hx : x ∈ D) : f (π₀ x) = x := by
    unfold f π₀
    rw [coord_inverse q L (htd x hx),inv_smul_smul₀ hs.ne']
  have hg (p) (hp : p ∈ (ext q).source) : π₀ (f p) = p := by
    unfold π₀ f
    rw [smul_inv_smul₀ hs.ne',point_inverse q L hp]
  refine ⟨hπ,?_,fun x hx y hy he => (hf x hx).symm.trans ((congrArg f he).trans (hf y hy)),?_⟩
  · intro x hx
    have hp : π₀ x ∈ (ext q).source := (ext q).map_target (htd x hx)
    refine ⟨f,?_,?_,?_⟩
    · let k := fun z : Sp => s⁻¹ • L.symm (z - ext q q)
      have hk : ContDiff ℝ ∞ k := by
        have hsub : ContDiff ℝ ∞ (fun z : Sp => z - ext q q) := by fun_prop
        exact (s⁻¹ • L.symm.toContinuousLinearMap).contDiff.comp hsub
      have hu : ContMDiffAt (𝓡 3) 𝓘(ℝ,Sp) ∞ (ext q) (π₀ x) :=
        contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) (x := q) (by
          rw [← extChartAt_source (𝓡 3) q]
          exact hp)
      exact hk.contMDiff.contMDiffAt.comp _ hu
    · filter_upwards [(isOpen_extChartAt_source q).mem_nhds hp] with p hp'
      exact hg p hp'
    · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hf y hy
  · obtain ⟨m,M,hm,hM,hd,he⟩ := normalized_measure n hn q L s hs hts
    let R := chartDomain q L s
    have hR := (chart_domain_open q L s).measurableSet
    have hV : π₀ '' W = R := by
      unfold W
      rw [inter_eq_self_of_subset_right h1]
      apply Subset.antisymm
      · rintro _ ⟨x,hx,rfl⟩
        exact coord_in_domain q L (by simpa using (scale_ball hs x 1).mpr hx) (htd x (h1 hx))
      · intro p hp
        refine ⟨f p,?_,hg p hp.1⟩
        apply (scale_ball hs (f p) 1).mp
        unfold f
        rw [smul_inv_smul₀ hs.ne',mul_one]
        exact hp.2
    rw [hV]
    have hc : ContinuousOn (coordAt q L) R := (coord_continuousOn q L).mono inter_subset_left
    have hp : ContinuousOn (pointAt q L) (Metric.ball (0:Sp) s) :=
      fun x hx => (chart_smooth q L (hts x (ball_subset_closedBall hx))).continuousAt.continuousWithinAt
    have hp' : ContinuousOn π₀ (Metric.ball (0:Sp) 1) :=
      fun x hx => (hπ x (h1 hx)).continuousAt.continuousWithinAt
    exact regular_comparison μ R hR (pointAt q L) (coordAt q L)
      (fun w => |(fderiv ℝ (SourceCoordinateDensity.coordinates K 1 ∘ pointAt q L) w).toLinearMap.det| *
        SourceCoordinateDensity.density K (n : ℝ) 1 (SourceCoordinateDensity.coordinates K 1 (pointAt q L w)))
      hs hm hM.le
      (fun x hx => hd x (ball_subset_closedBall hx)) he (hc.aemeasurable hR)
      (hp.aemeasurable isOpen_ball.measurableSet)
      (fun p hp => point_inverse q L hp.1) (hp'.aemeasurable isOpen_ball.measurableSet)

end

theorem ordinary_end :
    ∀ {K : Representative} {n : ℕ}, 0 < (n:ℝ) →
    ∀ (Base : SmoothConnection K)
    (T : UnitS3 → UnitS3) (Γ : Type) [Group Γ]
    (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
    ∀ (q₀ : Complement K),
  ∃ (J : FlatConnection K) (H : Large n ψ J.val Γ),
    finiteOffset n Base J.val (Large.region H) ∧
    (∀ p : Complement K, p.val ∈ closure (Ambient
      ((Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : Sp) (3/4)))) → p ∈ (Large.region H)) ∧
    IsPreconnected ((Large.W H) ∩ Metric.ball (0 : Sp) (3/4)) ∧
    (∀ x ∈ closure (Ambient ((Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : Sp) (3/4)))),
      x ∈ range K → Nonempty (AxisAt H T x)) ∧
    ∃ core : Set UnitS3, IsOpen core ∧
      (∀ p : Complement K, p.val ∈ core →
        p ∈ (Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : Sp) (1/4))) ∧ q₀.val ∈ core := by
  intro K n hn Base T Γ _ ρ ψ h q₀
  change AtEnd n Base T Γ ψ q₀.val
  obtain ⟨L₀,_,hmat⟩ :=
    the_same_original_end_cone_metric_has_its_actual_normalized_spatial_cells K n hn.ne' q₀
  obtain ⟨r,_,hr,_,ht,_,_,hg⟩ := hmat.2 (1/18) (by norm_num)
  let s := r/2
  have hs : 0 < s := by unfold s; positivity
  have ht' : ∀ w ∈ closedBall (0:Sp) (s*2), shift q₀ L₀ w ∈ (ext q₀).target := by
    rw [show s*2 = r by unfold s; ring]
    exact ht
  obtain ⟨hsm,hinv,hinj,c,hpush,hpull⟩ := regular_data q₀ L₀ hn.ne' hs ht'
  let D := Metric.ball (0:Sp) 2
  let W := D ∩ Metric.ball (0:Sp) 1
  have hw (x) (hx : x ∈ W) : s • x ∈ closedBall (0:Sp) r := by
    rw [show r = s*2 by unfold s; ring]
    exact ball_subset_closedBall ((scale_ball hs _ 2).mpr hx.1)
  have hsq (x) (hx : x ∈ W) := chart_smooth q₀ L₀ (ht _ (hw x hx))
  obtain ⟨C,hC,hu,hl⟩ := scaled_rows hn.ne' (pointAt q₀ L₀) W hs hsq (by
    intro x hx i j
    rw [chart_deriv q₀ L₀ (ht _ (hw x hx)),chart_deriv q₀ L₀ (ht _ (hw x hx))]
    exact (hg (s • x) (hw x hx) i j).1.le)
  obtain ⟨J,hJ⟩ := empty_form K
  let π₀ := fun x : Sp => pointAt q₀ L₀ (s • x)
  let F : Frame univ (readA ψ J.val) :=
    Frame.mk (U := univ) (B := readA ψ J.val) D isOpen_ball (convex_ball _ _).isPreconnected π₀
      (fun _ _ => trivial) hsm hinv (fun _ => 1) (fun _ _ => norm_one)
      (fun _ _ => contDiffAt_const) (by
        intro x _ v
        simp [readA,hJ])
  have hψ : ψ ((1:SU2).val) = 1 := by
    change ψ 1 = 1
    exact (congrArg ψ h.2.2.1.symm).trans (h.2.2.2.1 1)
  let H : Large n ψ J.val Γ :=
    Large.mk (ν := n) (ψ := ψ) (J := J.val) (Γ := Γ) F (fun _ => 1) ordinary (by
        intro x
        change x ∈ Metric.ball (0:Sp) 2 ↔ ‖x‖ < 2 ∧ 0 < (1:ℝ)
        simp [Metric.mem_ball])
      (fun _ => LinearIsometryEquiv.refl ℝ Sp) (fun _ => 1)
      (fun _ _ _ => rfl) (fun _ _ => (one_mul _).symm) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => by
        change (1:ℍ) = ψ ((1:SU2).val) * 1
        rw [hψ,one_mul])
      (fun _ hx _ hy he => ⟨1,hinj hx.1 hy.1 he⟩) C hC hu hl c hpush hpull
  refine regular_finished (Base := Base) (T := T) hn q₀ J H rfl ?_
  change pointAt q₀ L₀ (s • (0:Sp)) = q₀
  rw [smul_zero]
  unfold pointAt shift
  rw [map_zero,add_zero]
  exact (ext q₀).left_inv (mem_extChartAt_source _)

private theorem checkedExpected :
  ∀ {K : Representative} {n : ℕ}, 0 < (n:ℝ) →
    ∀ (Base : SmoothConnection K)
    (T : UnitS3 → UnitS3) (Γ : Type) [Group Γ]
    (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
    ∀ (q₀ : Complement K),
  ∃ (J : FlatConnection K) (H : Large n ψ J.val Γ),
    finiteOffset n Base J.val (Large.region H) ∧
    (∀ p : Complement K, p.val ∈ closure (Ambient
      ((Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : Sp) (3/4)))) → p ∈ (Large.region H)) ∧
    IsPreconnected ((Large.W H) ∩ Metric.ball (0 : Sp) (3/4)) ∧
    (∀ x ∈ closure (Ambient ((Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : Sp) (3/4)))),
      x ∈ range K → Nonempty (AxisAt H T x)) ∧
    ∃ core : Set UnitS3, IsOpen core ∧
      (∀ p : Complement K, p.val ∈ core →
        p ∈ (Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : Sp) (1/4))) ∧ q₀.val ∈ core := ordinary_end

end KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryPointProvidesTheActualEndChart
