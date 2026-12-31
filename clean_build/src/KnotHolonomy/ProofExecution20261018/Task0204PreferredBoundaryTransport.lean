import KnotHolonomy.ProofExecution20261018.Task0204BoundaryPeripheral

/-!
Closing candidate of original 02.04 preferred boundary transport. The private
actual producer and two public declarations below are extracted byteexact
from the frozen full candidate. BoundaryPeripheral and its transitive
Annular/Geometry/Core foundations are ROOT-adopted; this closing is uncompiled.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0204.PreferredBoundaryTransport
open KnotHolonomy.Unknotting
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.KnotExteriorRetraction
open KnotHolonomy.Family.KnotExteriorPolarCoordinates
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Annular
open KnotHolonomy.Family.KnotExteriorPeripheralLoops

#eval do
  IO.FS.createDirAll "_tmp_preferred_boundary_closing"
  IO.FS.writeFile "_tmp_preferred_boundary_closing/stage_00.txt" "ELAB_STAGE_CLOSING_00_IMPORTS_AND_OPTIONS\n"
  IO.println "ELAB_STAGE_CLOSING_00_IMPORTS_AND_OPTIONS"
  (← IO.getStdout).flush

/-- The original movie and original fixed path instantiate all typed geometric stages,
with the original core winding +1 and the original joining path unchanged. -/
private theorem exists_actual_endpoint_framed_boundary (m : ℕ) (hm : 2 ≤ m) :
    ∃ qL : TorusGroup, (torusDeckEquiv qL).toAdd.2 = 1 ∧
      boundaryComplementHom (sourceEndpointRepresentative m) qL =
        canonicalActualEndpointGroupEquiv m hm
          (complementFramedLongitude (OrientedDoubleTwistEmbedding.actualRepresentative m)) := by
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  let L := sourceEndpointRepresentative m
  obtain ⟨r, hr, hrc, hrK, hgood⟩ := exists_actual_movie_uniform_tube_radius m hm
  let r₀ : PositiveTubeRadius K := ⟨r, hr, hrK⟩
  let rcomp := actualComparisonSourceRadius m hm
  let f := actualLongitudeAnnulus m hm
  let small : C(Circle, ↥(tubePart L)) :=
    { toFun := fun z => ⟨f (r₀, z), tubeImage_subset_closedTube L
        (hgood z (r • circleCoordinates 1) (by
          rw [norm_smul, circleCoordinates_norm, mul_one, Real.norm_of_nonneg hr.le]))⟩
      continuous_toFun := (f.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _ }
  let δ := mappedAnnularJoiningPath (actualMappedSourceAnnulus m hm) rcomp r₀ 1
  have hδtube : ∀ t : unitInterval, (δ t : KnotType.S3) ∈ closedTube L := by
    intro t
    change actualEndpointSphereDiffeomorph m hm
      (tubeMap K (1, ((radialPath rcomp r₀ t : ℝ) • circleCoordinates
        (Circle.path 1 1 t)))) ∈ closedTube L
    apply tubeImage_subset_closedTube L
    apply actualMappedFiber_mem_endpoint_tube m hm
    rw [norm_smul, circleCoordinates_norm, mul_one,
      Real.norm_of_nonneg (radialPath rcomp r₀ t).property.1.le]
    have hrcomp : (r₀ : ℝ) ≤ (rcomp : ℝ) := hrc
    have hrt : (radialPath rcomp r₀ t : ℝ) ≤ (rcomp : ℝ) := by
      change Path.segment (rcomp : ℝ) (r₀ : ℝ) t ≤ (rcomp : ℝ)
      rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      change (1 - (t : ℝ)) * (rcomp : ℝ) + (t : ℝ) * (r₀ : ℝ) ≤ (rcomp : ℝ)
      nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr hrcomp)]
    exact hrt.trans ((actualComparisonRadius_le_mapped m hm))
  let pcomp : ↥(tubePart L) :=
    ⟨actualMappedSourceAnnulus m hm (rcomp, 1),
      (by
        change (actualMappedSourceAnnulus m hm (rcomp, 1) : KnotType.S3) ∈ closedTube L
        simpa only [δ.source] using hδtube 0)⟩
  let δtube : Path pcomp (small 1) :=
    { toFun := fun t => ⟨δ t, hδtube t⟩
      continuous_toFun := δ.continuous.subtype_mk _
      source' := Subtype.ext δ.source
      target' := Subtype.ext δ.target }
  let βtube : Path (small 1) (canonicalTubePoint L) :=
    δtube.symm.trans (actualLocalTubePath m hm)
  let β := βtube.map (continuous_subtype_val : Continuous (Subtype.val : ↥(tubePart L) → _))
  let ℓ := positiveLoop.map small.continuous
  let qL := tubeBasedClass L small βtube
  have hdeck : (torusDeckEquiv qL).toAdd.2 = 1 := by
    let e : C(KnotType.S3, KnotType.S3) :=
      ⟨actualEndpointSphereDiffeomorph m hm,
        (actualEndpointSphereDiffeomorph m hm).toHomeomorph.continuous⟩
    let σ : C(Circle, Circle) := ⟨TwoBoxSourceClock.sourceDiffeomorph m,
      (TwoBoxSourceClock.sourceDiffeomorph m).toHomeomorph.continuous⟩
    exact tube_based_core_one K L e σ (actual_sourceDiffeomorph_one m)
      (actualClockLoop_homotopic m) (actualEndpointSphereDiffeomorph_pointwise m hm) r hr
      (fun z v hv => tubeImage_subset_closedTube L (hgood z v hv)) small (fun _ => rfl) βtube
  let α := mappedAnnularJoiningPath (actualMappedSourceAnnulus m hm)
    (canonicalTubeRadiusPoint K) r₀ 1
  let αcomp := actualComparisonRadialJoiningPath m hm
  let η := actualLocalCanonicalJoiningPath m hm
  let γ := actualCanonicalMeridianJoiningPath m hm
  let ℓsource := (complementFramedLongitudeLoop K).map
    (actualEndpointComplementDiffeomorph m hm).toHomeomorph.continuous
  let ℓsmall := ℓ.map
    (continuous_subtype_val : Continuous (Subtype.val : ↥(tubePart L) → _))
  have hsource : annularPositiveLoop f (canonicalTubeRadiusPoint K) = ℓsource := by
    apply Path.ext
    funext t
    rfl
  have hsmall : FundamentalGroup.fundamentalGroupMulEquivOfPath α
      (FundamentalGroup.fromPath ⟦ℓsource⟧) = FundamentalGroup.fromPath ⟦ℓsmall⟧ := by
    apply fundamental_group_transport_of_conjugation
    have h := annularPositiveLoop_radius_homotopic f (canonicalTubeRadiusPoint K) r₀
    rw [hsource, actual_longitude_joining_eq] at h
    exact h
  have hα : α.Homotopic (αcomp.trans δ) :=
    mapped_annular_joining_comp (actualMappedSourceAnnulus m hm)
      (canonicalTubeRadiusPoint K) rcomp r₀
  have hδmap : δtube.map
      (continuous_subtype_val : Continuous
        (Subtype.val : ↥(tubePart L) → KnotComplement.Complement L)) = δ := by
    apply Path.ext
    funext t
    rfl
  have hηmap : (actualLocalTubePath m hm).map
      (continuous_subtype_val : Continuous
        (Subtype.val : ↥(tubePart L) → KnotComplement.Complement L)) = η := by
    apply Path.ext
    funext t
    rfl
  have hβ : β = δ.symm.trans η := by
    change (δtube.symm.trans (actualLocalTubePath m hm)).map
      (continuous_subtype_val : Continuous
        (Subtype.val : ↥(tubePart L) → KnotComplement.Complement L)) = δ.symm.trans η
    rw [Path.map_trans, ← Path.map_symm, hδmap, hηmap]
  have hγ : (α.trans β).Homotopic γ := by
    rw [hβ]
    have hcancel : (δ.trans (δ.symm.trans η)).Homotopic η :=
      (Path.Homotopic.trans_assoc δ δ.symm η).symm.trans
        (((Path.Homotopic.trans_symm δ).hcomp (Path.Homotopic.refl η)).trans
          (Path.Homotopic.refl_trans η))
    exact (hα.hcomp (Path.Homotopic.refl (δ.symm.trans η))).trans
      ((Path.Homotopic.trans_assoc αcomp δ (δ.symm.trans η)).trans
        ((Path.Homotopic.refl αcomp).hcomp hcancel))
  refine ⟨qL, hdeck, ?_⟩
  rw [tube_based_boundary]
  change FundamentalGroup.fundamentalGroupMulEquivOfPath β
      (FundamentalGroup.fromPath ⟦ℓsmall⟧) =
    FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (FundamentalGroup.fromPath ⟦ℓsource⟧)
  exact transport_concatenation α β γ ℓsource ℓsmall hsmall hγ

#eval do
  IO.FS.createDirAll "_tmp_preferred_boundary_closing"
  IO.FS.writeFile "_tmp_preferred_boundary_closing/stage_01.txt" "ELAB_STAGE_CLOSING_01_ACTUAL_ENDPOINT_FRAMED_BOUNDARY\n"
  IO.println "ELAB_STAGE_CLOSING_01_ACTUAL_ENDPOINT_FRAMED_BOUNDARY"
  (← IO.getStdout).flush

/-- The whole actual movie and literal endpoint reflection produce an actual
boundary torus class, with core degree +1, for the source framed longitude. -/
theorem exists_actual_target_framed_boundary (m : ℕ) (hm : 2 ≤ m) :
    ∃ qL : TorusGroup, (torusDeckEquiv qL).toAdd.2 = 1 ∧
      boundaryComplementHom (targetRepresentative m) qL =
        canonicalActualTargetGroupEquiv m hm
          (complementFramedLongitude (OrientedDoubleTwistEmbedding.actualRepresentative m)) := by
  obtain ⟨q, hq, hword⟩ := exists_actual_endpoint_framed_boundary m hm
  obtain ⟨qL, hcore, hboundary⟩ :=
    KnotHolonomy.ProofExecution20261018.Task0204.ReflectionPeripheral.canonicalEndpointTargetGroupEquiv_boundary m q
  refine ⟨qL, hcore.trans hq, ?_⟩
  have htransport :
      canonicalEndpointTargetGroupEquiv m
        (boundaryComplementHom (sourceEndpointRepresentative m) q) =
      canonicalEndpointTargetGroupEquiv m
        (canonicalActualEndpointGroupEquiv m hm
          (complementFramedLongitude (OrientedDoubleTwistEmbedding.actualRepresentative m))) :=
    congrArg (fun x => canonicalEndpointTargetGroupEquiv m x) hword
  have hfold :
      canonicalEndpointTargetGroupEquiv m
        (canonicalActualEndpointGroupEquiv m hm
          (complementFramedLongitude (OrientedDoubleTwistEmbedding.actualRepresentative m))) =
      canonicalActualTargetGroupEquiv m hm
        (complementFramedLongitude (OrientedDoubleTwistEmbedding.actualRepresentative m)) := by
    unfold canonicalActualTargetGroupEquiv
    exact (MulEquiv.trans_apply (canonicalActualEndpointGroupEquiv m hm)
      (canonicalEndpointTargetGroupEquiv m)
      (complementFramedLongitude (OrientedDoubleTwistEmbedding.actualRepresentative m))).symm
  exact hboundary.trans (htransport.trans hfold)

#eval do
  IO.FS.createDirAll "_tmp_preferred_boundary_closing"
  IO.FS.writeFile "_tmp_preferred_boundary_closing/stage_02.txt" "ELAB_STAGE_CLOSING_02_ACTUAL_TARGET_FRAMED_BOUNDARY\n"
  IO.println "ELAB_STAGE_CLOSING_02_ACTUAL_TARGET_FRAMED_BOUNDARY"
  (← IO.getStdout).flush

/-- The exact original PreferredBoundaryTransportGoal, with its original actual
based equivalence and unchanged source correction integer. -/
theorem preferredBoundaryTransportGoal (m : ℕ) (hm : 2 ≤ m) :
    KnotHolonomy.ProofContracts20261013.Representation.Preferred.PreferredBoundaryTransportGoal m hm := by
  obtain ⟨qL, hcore, hword⟩ := exists_actual_target_framed_boundary m hm
  let n : ℤ := DoubleTwistCanonicalPeripheral.correctionInteger m
  refine ⟨torusMeridianClass ^ n * qL, ?_, ?_⟩
  · have hμ : (torusDeckEquiv (torusMeridianClass ^ n)).toAdd.2 = 0 := by
      rw [map_zpow, torusDeckEquiv_meridian]
      simp
    rw [map_mul]
    change (torusDeckEquiv (torusMeridianClass ^ n)).toAdd.2 +
      (torusDeckEquiv qL).toAdd.2 = 1
    rw [hμ, hcore, zero_add]
  · rw [map_mul, map_zpow]
    change complementMeridian (targetRepresentative m) ^ n *
      boundaryComplementHom (targetRepresentative m) qL = _
    rw [hword]
    change complementMeridian (targetRepresentative m) ^ n *
      canonicalActualTargetGroupEquiv m hm
        (complementFramedLongitude (OrientedDoubleTwistEmbedding.actualRepresentative m)) =
      canonicalActualTargetGroupEquiv m hm
        (KnotHolonomy.Family.KnotFramingCorrection.correctedComplementLongitude
          (OrientedDoubleTwistEmbedding.actualRepresentative m) n)
    rw [KnotHolonomy.Family.KnotFramingCorrection.correctedComplementLongitude_eq,
      map_mul, map_zpow, canonicalActualTargetGroupEquiv_meridian]
    simp only [inv_zpow, zpow_neg, inv_inv]

#eval do
  IO.FS.createDirAll "_tmp_preferred_boundary_closing"
  IO.FS.writeFile "_tmp_preferred_boundary_closing/stage_03.txt" "ELAB_STAGE_CLOSING_03_ORIGINAL_BOUNDARY_TRANSPORT_GOAL\n"
  IO.println "ELAB_STAGE_CLOSING_03_ORIGINAL_BOUNDARY_TRANSPORT_GOAL"
  (← IO.getStdout).flush

#check exists_actual_target_framed_boundary
#check preferredBoundaryTransportGoal
#print axioms exists_actual_target_framed_boundary
#print axioms preferredBoundaryTransportGoal
#print exists_actual_target_framed_boundary
#print preferredBoundaryTransportGoal

end KnotHolonomy.ProofExecution20261018.Task0204.PreferredBoundaryTransport
