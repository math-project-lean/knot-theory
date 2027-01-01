import CT04ExactActualXChartPropagation
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalXComponentAnchor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

open CT04OriginalSignedCubeCallsite
open KnotHolonomy.Geometry.SurfaceLocalGeometry

open KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph





open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open CT04PhysicalCubeCarrierTransport CT04ActualPhysicalFrozenCube
open CT04OriginalPointExcision CT04ActualXSamePointH4Injectivity CT04ActualSamePointAbsoluteCalibration
open CT04ActualOriginalWRegularPointInjection CT04ActualOriginalWAllPointInjection
open CT04OriginalCubeNativePrimitive CT04SharedLocalAndRelativePrimal
open CT05Packet CT06NativeCapHomology CT06OriginalCapNaturality CT06OriginalFrontCap24
open KnotHolonomy.Unknotting.KnotType


open Metric
open CT04ExactActualXChartPropagation
open CT04OriginalAmbientAbsoluteLift CT04ActualPhysicalSamePrimal

private theorem nativeUnitBall_joined (a b : ↥(ball (0:E4) 1)) : Joined a b := by
  let F : C(unitInterval,E4) := ⟨fun u => (1-u.val) • a.val + u.val • b.val,by fun_prop⟩
  have hm (u : unitInterval) : F u ∈ ball (0:E4) 1 :=
    (convex_ball (0:E4) 1) a.property b.property
      (sub_nonneg.mpr u.property.2) u.property.1 (sub_add_cancel 1 u.val)
  refine ⟨{ toContinuousMap := ⟨fun u => ⟨F u,hm u⟩,F.continuous.subtype_mk hm⟩
            source' := ?_, target' := ?_ }⟩
  · apply Subtype.ext
    change (1-(0:ℝ)) • a.val + (0:ℝ) • b.val = a.val
    simp
  · apply Subtype.ext
    change (1-(1:ℝ)) • a.val + (1:ℝ) • b.val = b.val
    simp

section Actual
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "XX" => ActualTwoCapAttachment x d G
local notation "WW" => GlobalBlowup d.disk
local notation "UU" => ambientRetainedOpen x d G
local notation "VV" => ambientCapsOpen x d G
local notation "gg" => actualTwoCapOverlap x d G

private theorem actual_retained_joins_core (p : XX) (hp : p ∈ UU) :
    ∃ q : WW, Joined p (actualCT09WInX x d G q) := by
  let z : ↥UU := ⟨p,hp⟩
  obtain ⟨r,H,_,h0,h1,_,_⟩ := actual_CT09_retained_W_common_theta_homotopy x d G
  let F : C(unitInterval,XX) :=
    ⟨fun u => (H (u,z)).val,continuous_subtype_val.comp (H.continuous.comp
      (continuous_id.prodMk continuous_const))⟩
  refine ⟨r z,⟨{ toContinuousMap := F, source' := ?_, target' := ?_ }⟩⟩
  · exact congrArg Subtype.val (h0 z)
  · exact congrArg Subtype.val (h1 z)

/-- Both actual caps reach a literal retained collar point in their own
original cap chart, then the original retained SDR reaches the exact W. -/
theorem actual_CT04_every_original_X_point_joins_W_core (p : XX) :
    ∃ q : WW, Joined p (actualCT09WInX x d G q) := by
  have cov := (actual_ambient_open_cover x d G).2.2
  have hp : p ∈ UU ∪ VV := cov.symm ▸ mem_univ p
  rcases hp with hu|hv
  · exact actual_retained_joins_core x d G p hu
  obtain ⟨b,rfl⟩ := hv
  let anchor := capAttachmentAnchor x d
  rcases b with a|a
  · have join := (nativeUnitBall_joined a (capAttachmentCapPoint x d anchor)).map
      ((leftInclusion_isOpenEmbedding gg).continuous.comp continuous_inl)
    change Joined (leftInclusion gg (Sum.inl a))
      (leftInclusion gg (Sum.inl (capAttachmentCapPoint x d anchor))) at join
    have eq := actualTwoCapAttachment_outgoing_identification x d G anchor
    rw [eq] at join
    obtain ⟨q,hq⟩ := actual_retained_joins_core x d G
      (rightInclusion gg (capAttachmentOriginalPoint x d G anchor)) (mem_range_self _)
    exact ⟨q,join.trans hq⟩
  · have join := (nativeUnitBall_joined a (incomingAttachmentCapPoint x d anchor)).map
      ((leftInclusion_isOpenEmbedding gg).continuous.comp continuous_inr)
    change Joined (leftInclusion gg (Sum.inr a))
      (leftInclusion gg (Sum.inr (incomingAttachmentCapPoint x d anchor))) at join
    have eq := actualTwoCapAttachment_incoming_identification x d G anchor
    rw [eq] at join
    obtain ⟨q,hq⟩ := actual_retained_joins_core x d G
      (rightInclusion gg (incomingAttachmentOriginalPoint x d G anchor)) (mem_range_self _)
    exact ⟨q,join.trans hq⟩

private def firstAxis : E4 := WithLp.toLp 2 (fun k : Fin 4 => if k = 0 then 1 else 0)

/-- Start at any original W point, including boundary and exceptional
points. Move slightly inside its actual intrinsic halfspace chart in the
positive coordinate-zero direction. -/
theorem actual_CT04_original_W_joins_intrinsic_interior (w : WW) :
    ∃ q : WW, (𝓡∂ 4).IsInteriorPoint q ∧ Joined w q := by
  let J0 := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) w
  have ws : w ∈ e.source := mem_chart_source _ _
  have et : e w ∈ e.target := e.map_source ws
  let y : E4 := J0 (e w)
  let B : Set E4 := J0.symm ⁻¹' e.target
  have Bopen : IsOpen B := e.open_target.preimage J0.continuous_symm
  have yB : y ∈ B := by
    change J0.symm (J0 (e w)) ∈ e.target
    rw [J0.left_inv]
    exact et
  obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp Bopen y yB
  have ypos : 0 ≤ y.ofLp 0 := (e w).property
  let n : E4 := firstAxis
  have n0 : n.ofLp 0 = 1 := by simp [n,firstAxis]
  let a : ℝ := r/(2*(‖n‖+1))
  have ha : 0 < a := div_pos hr (by positivity)
  have ah : a * (‖n‖+1) = r/2 := by
    dsimp only [a]
    field_simp
  have bound : a * ‖n‖ < r := by
    nlinarith
  let F : C(unitInterval,E4) :=
    ⟨fun u => y + (u.val*a) • n,by fun_prop⟩
  have normal (u : unitInterval) : (F u).ofLp 0 = y.ofLp 0 + u.val*a := by
    change y.ofLp 0 + (u.val*a)*n.ofLp 0 = y.ofLp 0 + u.val*a
    rw [n0,mul_one]
  have nonneg (u : unitInterval) : 0 ≤ (F u).ofLp 0 := by
    rw [normal]
    exact add_nonneg ypos (mul_nonneg u.property.1 ha.le)
  let c : C(unitInterval,EuclideanHalfSpace 4) :=
    ⟨fun u => J0.symm (F u),J0.continuous_symm.comp F.continuous⟩
  have c_read (u : unitInterval) : J0 (c u) = F u := by
    apply J0.right_inv
    exact ⟨⟨F u,nonneg u⟩,rfl⟩
  have inside (u : unitInterval) : c u ∈ e.target := by
    change F u ∈ B
    apply hin
    change dist (F u) y < r
    rw [dist_eq_norm]
    have ede : F u - y = (u.val*a) • n := by
      change y + (u.val*a) • n - y = (u.val*a) • n
      abel
    rw [ede,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg u.property.1 ha.le)]
    have hle : u.val*a ≤ a := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right u.property.2 ha.le
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg n)).trans_lt bound
  let q := e.symm (c 1)
  have qs : q ∈ e.source := e.map_target (inside 1)
  have hcoord : e q = c 1 := e.right_inv (inside 1)
  have hq : J0.IsInteriorPoint q := by
    apply (J0.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace 4) w) qs).mpr
    change J0 (e q) ∈ interior (e.extend J0).target
    have hx : q ∈ (e.extend J0).source := by
      simpa only [OpenPartialHomeomorph.extend_source] using qs
    have ht := (e.extend J0).map_source hx
    rw [OpenPartialHomeomorph.extend_target] at ht ⊢
    rw [interior_inter,(e.open_target.preimage J0.continuous_symm).interior_eq]
    refine ⟨ht.1,?_⟩
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    change 0 < (J0 (e q)).ofLp 0
    rw [hcoord,c_read]
    rw [normal]
    change 0 < y.ofLp 0 + 1*a
    linarith
  let cs : C(unitInterval,↥e.target) :=
    ⟨fun u => ⟨c u,inside u⟩,c.continuous.subtype_mk inside⟩
  let Wpath : C(unitInterval,WW) :=
    ⟨fun u => e.symm (c u),(e.symm.continuousOn.domRestrict).comp cs.continuous⟩
  refine ⟨q,hq,⟨{ toContinuousMap := Wpath, source' := ?_, target' := rfl }⟩⟩
  have e0 : c 0 = e w := by
    have f0 : F 0 = y := by
      change y + ((0:ℝ)*a) • n = y
      simp
    change J0.symm (F 0) = e w
    rw [f0]
    exact J0.left_inv (e w)
  change e.symm (c 0) = w
  rw [e0,e.left_inv ws]

/-- For each original point, construct an intrinsic original positive
anchor in its own actual connected component. No point is assumed. -/
theorem actual_CT04_original_X_every_component_has_retained_interior (p : XX) :
    ∃ q : WW, (𝓡∂ 4).IsInteriorPoint q ∧ actualCT09WInX x d G q ∈ connectedComponent p := by
  obtain ⟨w,hw⟩ := actual_CT04_every_original_X_point_joins_W_core x d G p
  obtain ⟨q,hq,h⟩ := actual_CT04_original_W_joins_intrinsic_interior x d w
  have j := hw.trans (h.map (actualCT09WInX x d G).continuous)
  refine ⟨q,hq,?_⟩
  obtain ⟨γ⟩ := j
  have hs : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have pS : p ∈ range γ := ⟨0,γ.source⟩
  have qS : actualCT09WInX x d G q ∈ range γ := ⟨1,γ.target⟩
  exact hs.subset_connectedComponent pS qS


/-- The original independent absolute class agrees with independently
realized original GP02 local marks everywhere, once their chart coherence
and their exact retained physical normalization are supplied. Component
anchors are constructed here and do not remain extra hypotheses. -/
theorem actual_CT04_lift_matches_all_original_X_marks
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    ∀ (m : (p : XX) → integralLocalHomology 4 p),
      (∀ p, Nonempty (ActualIntegralMarkedChartNeighborhood m p)) →
      (∀ (q : WW) (hq : (𝓡∂ 4).IsInteriorPoint q),
        m (actualCT09WInX x d G q) = actualRetainedPositivePointMark x d G q hq) →
      ∀ p : XX, integralAbsoluteToRelative 4 ({p}:Set XX)ᶜ
        (actual_CT04_original_ambient_absolute_lift x d G K) = m p := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  dsimp only
  intro m hm agree
  exact actual_CT04_original_X_lift_matches_component_anchored_marks x d G K D hz m hm
    (actual_CT04_original_X_every_component_has_retained_interior x d G) agree

#print axioms actual_CT04_every_original_X_point_joins_W_core
#print axioms actual_CT04_original_W_joins_intrinsic_interior
#print axioms actual_CT04_original_X_every_component_has_retained_interior
#print axioms actual_CT04_lift_matches_all_original_X_marks
end Actual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalXComponentAnchor
