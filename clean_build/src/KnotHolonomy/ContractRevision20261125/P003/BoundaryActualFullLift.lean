import KnotHolonomy.ContractRevision20261125.P003.BoundaryFullSignedLift
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualNativeLift
import KnotHolonomy.ContractRevision20261125.P003.BoundaryRotationAdjustment

/-! An actual four-dimensional lift with a genuine smooth local inverse.
It is constructed as the original end chart F composed with the explicit
smooth base-dependent normal rotation Q. Every property below is an output
of the original Raw.GeometryConditions, not a new B01 premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function Filter Manifold Bundle Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualFullLift
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open BoundaryNativeEndChart BoundaryNativeEndFullChart BoundaryNativeEndMetricPullback
open BoundaryActualNormalIsometry BoundaryActualOrthogonalForm
open BoundaryNormalOrthogonal BoundaryNormalOrthogonalFamily BoundaryNormalPhaseCircle
open BoundarySignedNormalLift BoundaryLocalRootLift BoundaryNormalReflection
open BoundaryConeRadialNeighborhood BoundaryLocalRootNeighborhood
open BoundaryNativeRotationDomain BoundaryFullNativeCover BoundaryFullSignedLift
open BoundaryBaseRotationDiffeomorph BoundaryRotationAdjustment

universe u
variable {K : Representative} {d : ImmersedDisk K}

structure FullLift (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (n : ℕ) (b₀ : normalBase) where
  chart : PartialDiffeomorph fullEndModel 𝓘(ℝ,Model 4) fullEndSource (Model 4) ∞
  reverse : Bool
  axis_mem : axisBasePoint b₀ ∈ chart.source
  source_native : ∀ p ∈ chart.source,
    p.1 ∈ BoundaryFullCore.fullDomain (ASDGeometry.endKnot (K := K) side)
  source_time : ∀ p ∈ chart.source, 1 < p.2.val
  source_rotation : ∀ p ∈ chart.source, ∀ k : Circle, rotateNative k p ∈ chart.source
  target_uniform : chart.target ⊆ ASDGeometry.uniformizingSource G n C
  coordinate_square : ∀ p ∈ chart.source,
    ASDGeometry.normalUniformizingCoordinates n (chart p) =
      fullEndChartDiffeomorph G C side (fullNativeCover n p)
  physical_square : ∀ p ∈ chart.source,
    ASDGeometry.uniformizingMap G n C (chart p) =
      fullEndTubePoint (d := d) side (fullNativeCover n p)
  deck : ∀ (k : ℤ) (p : fullEndSource), p ∈ chart.source →
    chart (rotateNative (ASDAdjoint.deckCircle n k) p) =
      ASDAdjoint.deckCoordinates n (if reverse then -k else k) (chart p)
  normal_norm : ∀ p ∈ chart.source, ‖ASDGeometry.normalProjection (chart p)‖ = ‖p.1.2‖

theorem metric_full_lift (G : Completion.Geometry d) (D : ASDGeometry.MetricData G)
    {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (c : Circle)
    (hsource : ((c,(0 : E2)),t) ∈
      (fullEndChartDiffeomorph G (D.normalCharts a) side).source) :
    Nonempty (FullLift G (D.normalCharts a) side n (c,t)) := by
  obtain ⟨W,O,hW,hW0,hstar,hO,hform⟩ :=
    actual_orthogonal_form_near_axis G D hD a side c t ht hsource
  let F := fullEndChartDiffeomorph G (D.normalCharts a) side
  let U₀ := coverRotationalDomain n W
  have hU₀ : IsOpen U₀ := coverRotationalDomain_isOpen n hW
  have hU₀W : U₀ ⊆ W := coverRotationalDomain_subset n W
  have hU₀cover : ∀ p ∈ U₀, fullNativeCover n p ∈ W :=
    fun _ hp => coverRotationalDomain_cover n W hp
  have hU₀axis : axisBasePoint (c,t) ∈ U₀ := axis_mem_coverRotationalDomain n (c,t) hW0
  have haxis : ∀ p ∈ U₀, axisBasePoint (basePoint p) ∈ W := by
    intro p hp
    simpa only [nativeRadialSegment,zero_smul,axisBasePoint,basePoint] using
      hstar p (hU₀W hp) 0 ⟨le_rfl,zero_le_one⟩
  have hor : ∃ reverse : Bool, ∀ᶠ b in 𝓝 (c,t),
      ∀ z, O b z = signedNormalMap reverse (phase (O b)) z := by
    rcases locally_rotation_or_reflectionAt O (c,t) (hO (c,t) hW0).1.continuousAt with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨reverse,hor⟩ := hor
  obtain ⟨V,hVsub,hV,hV0⟩ := mem_nhds_iff.1 hor
  obtain ⟨R,hR,hR0,hroot⟩ := exists_open_localRoot n (phase (O (c,t)))
  let phaseFull : fullEndSource → Circle := fun p => phase (O (basePoint p))
  have hphase : ∀ p ∈ U₀,
      ContMDiffAt fullEndModel (𝓡 1) ∞ phaseFull p := by
    intro p hp
    exact (phase_circle_contMDiffAt normalBaseModel O (basePoint p)
      (hO _ (haxis p hp)).1).comp p basePoint_smooth.contMDiffAt
  let U₁ := U₀ ∩ basePoint ⁻¹' V
  have hU₁ : IsOpen U₁ := hU₀.inter (hV.preimage basePoint_smooth.continuous)
  let U := U₁ ∩ phaseFull ⁻¹' R
  have hphaseOn : ContinuousOn phaseFull U₁ :=
    fun p hp => (hphase p hp.1).continuousAt.continuousWithinAt
  have hU : IsOpen U := hphaseOn.isOpen_inter_preimage hU₁ hR
  have hUaxis : axisBasePoint (c,t) ∈ U := ⟨⟨hU₀axis,hV0⟩,hR0⟩
  have hUW : U ⊆ W := fun _ hp => hU₀W hp.1.1
  have hUrot : ∀ p ∈ U, ∀ k : Circle, rotateNative k p ∈ U := by
    intro p hp k
    exact ⟨⟨coverRotationalDomain_invariant n W k hp.1.1,hp.1.2⟩,hp.2⟩
  let q : normalBase → Circle := fun b => rotationAdjustment reverse (phase (O b))
    (localRoot n (phase (O (c,t))) (phase (O b)))
  have hq : ∀ p ∈ U, ContMDiffAt normalBaseModel (𝓡 1) ∞ q (basePoint p) := by
    intro p hp
    have hc := phase_circle_contMDiffAt normalBaseModel O (basePoint p)
      (hO _ (haxis p hp.1.1)).1
    have hr := ((hroot _ hp.2).contMDiffAt (hR.mem_nhds hp.2)).comp (basePoint p) hc
    exact rotationAdjustment_smoothAt reverse (fun b => phase (O b))
      (fun b => localRoot n (phase (O (c,t))) (phase (O b))) (basePoint p) hc hr
  let Q := BoundaryBaseRotationDiffeomorph.partialDiffeomorph q U hU hUrot hq
  let H := Q.trans F
  have hQU : ∀ p ∈ U, baseRotation q p ∈ U := fun p hp => hUrot p hp (q (basePoint p))
  have hHsource : H.source = U := by
    ext p
    change (p ∈ U ∧ baseRotation q p ∈ F.source) ↔ p ∈ U
    exact ⟨And.left,fun hp => ⟨hp,(hform _ (hUW (hQU p hp))).1⟩⟩
  have hformula : ∀ p ∈ U,
      H p = fullSignedLift G (D.normalCharts a) side n (c,t) O reverse p := by
    intro p hp
    have hf := (hform (baseRotation q p) (hUW (hQU p hp))).2.2.2
    change F (baseRotation q p) =
      assemble (F (axisBasePoint (basePoint p)))
        (O (basePoint p) (normalRotation (q (basePoint p)) p.1.2)) at hf
    rw [hVsub hp.1.2] at hf
    change F (baseRotation q p) = fullSignedLift G (D.normalCharts a) side n (c,t) O reverse p
    simpa only [q,signed_rotationAdjustment,fullSignedLift] using hf
  have hsquare : ∀ p ∈ U,
      ASDGeometry.normalUniformizingCoordinates n (H p) = F (fullNativeCover n p) := by
    intro p hp
    rw [hformula p hp]
    exact fullSignedLift_square G (D.normalCharts a) side (Nat.ne_of_gt hD.1) (c,t) O reverse p
      (hform _ (hU₀cover p hp.1.1)).2.2.2 (hVsub hp.1.2)
  have htarget : ∀ p ∈ U,
      ASDGeometry.normalUniformizingCoordinates n (H p) ∈ (D.normalCharts a).chart.source := by
    intro p hp
    rw [hsquare p hp]
    exact (D.normalCharts a).chart.map_target
      ((fullEndChart_source_iff G (D.normalCharts a) side (fullNativeCover n p)).1
        (hform _ (hU₀cover p hp.1.1)).1).2
  refine ⟨{ chart := H
            reverse := reverse
            axis_mem := ?_
            source_native := ?_
            source_time := ?_
            source_rotation := ?_
            target_uniform := ?_
            coordinate_square := ?_
            physical_square := ?_
            deck := ?_
            normal_norm := ?_ }⟩
  · rw [hHsource]
    exact hUaxis
  · intro p hp
    rw [hHsource] at hp
    exact ((fullEndChart_source_iff G (D.normalCharts a) side p).1 (hform p (hUW hp)).1).1
  · intro p hp
    rw [hHsource] at hp
    exact (hform p (hUW hp)).2.1
  · intro p hp k
    rw [hHsource] at hp ⊢
    exact hUrot p hp k
  · intro z hz
    have hp : H.symm z ∈ U := by
      rw [← hHsource]
      exact H.map_target hz
    have h := htarget (H.symm z) hp
    have hi : H (H.symm z) = z := H.right_inv hz
    rw [hi] at h
    exact h
  · intro p hp
    rw [hHsource] at hp
    exact hsquare p hp
  · intro p hp
    rw [hHsource] at hp
    change (D.normalCharts a).chart (ASDGeometry.normalUniformizingCoordinates n (H p)) = _
    rw [hsquare p hp]
    exact (D.normalCharts a).chart.right_inv
      ((fullEndChart_source_iff G (D.normalCharts a) side (fullNativeCover n p)).1
        (hform _ (hU₀cover p hp.1.1)).1).2
  · intro k p hp
    rw [hHsource] at hp
    rw [hformula _ (hUrot p hp _),hformula p hp]
    exact fullSignedLift_deck G (D.normalCharts a) side n (c,t) O reverse k p
  · intro p hp
    rw [hHsource] at hp
    rw [hformula p hp]
    exact fullSignedLift_normal_norm G (D.normalCharts a) side n (c,t) O reverse p

/-- A proved constructor on the same original S and hS, including a genuine
smooth inverse on its original four-dimensional uniformizer target. -/
def actualFullLift {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (t : Completion.PositiveTime)
    (ht : 1 < t.val) (c : Circle) :
    FullLift S.completion
      (S.atlas.charts (BoundaryConnectionRestriction.endSurfacePoint (d := d) side t c)).chart
      side n (c,t) := by
  let a := BoundaryConnectionRestriction.endSurfacePoint (d := d) side t c
  have he := hS.atlasReduction.1 a
  have hdom := actual_axis_mem_domain S side t c
  rw [he] at hdom
  have hs := (fullEndChart_source_iff S.completion (S.metricData.normalCharts a) side
    ((c,(0 : E2)),t)).2 hdom
  have h := metric_full_lift S.completion S.metricData hS.metric a side t ht c hs
  rw [← he] at h
  exact Classical.choice h

#print axioms metric_full_lift
#print axioms actualFullLift

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualFullLift
