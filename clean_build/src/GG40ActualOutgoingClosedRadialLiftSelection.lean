import GG40ActualOutgoingMatchedMetricUniformBand

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedTopology
open SourceCapProjectionMatchingNeighborhood SourceCapFilledHausdorff
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01 KnotHolonomy.Family.KnotComplement

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

/-- The literal old closed radial projection and literal native boundary value
uniquely select CP004B's original endpoint, including all branch and zero points. -/
theorem originalClosedNativeRadialLift_terminal_eq
    (y : originalFullBoundary x d n) (s : OriginalClosedCapTime x d)
    (A : C(unitInterval,CapFilledCarrier x d n))
    (hA0 : A (0:unitInterval) = y.val.1)
    (hAπ : ∀ u : unitInterval,
      capBranchedProjection x d n (A u) = originalClosedCapTrace x d (u,(y.val.2,s))) :
    A (1:unitInterval) = originalClosedNativeCapFamily x d n (y,s) := by
  classical
  by_cases hy : y.val.2 ∉ range d.representative
  · let z : ActualClosedRegularCapBase x d n := (⟨y,hy⟩,s)
    let γ : C(unitInterval,SourceCapComplement x d) :=
      (originalClosedRegularCapTrace x d n).comp
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ z))
    have hγ0 : γ (0:unitInterval) =
        capCyclicCoverProjection x d n (originalClosedRegularInitial x d n z) :=
      originalClosedRegularCapTrace_zero x d n z
    have hπ (u : unitInterval) : capBranchedProjection x d n (A u) = (γ u).val := hAπ u
    have hnot (u : unitInterval) : A u ∉ range (capBranchInclusion x d n) := by
      intro hb
      have hd := (capBranchedProjection_divisor_iff x d n (A u)).mpr hb
      rw [hπ u] at hd
      exact (γ u).property hd
    let U : C(unitInterval,CapCyclicComplementCover x d n) :=
      ⟨fun u => capUnfill x d n (A u) (hnot u),capUnfill_cont x d n _ A.continuous hnot⟩
    have hfill (u : unitInterval) : capCoverInclusion x d n (U u) = A u :=
      capUnfill_read x d n _ _
    have huπ (u : unitInterval) : capCyclicCoverProjection x d n (U u) = γ u := by
      apply Subtype.ext
      change capBranchedProjection x d n (capCoverInclusion x d n (U u)) = (γ u).val
      rw [hfill u,hπ u]
    have hu0 : U (0:unitInterval) = originalClosedRegularInitial x d n z := by
      apply capCoverInclusion_injective x d n
      exact (hfill 0).trans (hA0.trans (originalClosedRegularInitial_is_boundary x d n z).symm)
    let cov := capCyclicCoverProjection_isCovering x d n
    have hU : U = cov.liftPath γ (originalClosedRegularInitial x d n z) hγ0 := by
      apply (cov.eq_liftPath_iff' hγ0).mpr
      exact ⟨funext huπ,hu0⟩
    have hold : originalClosedRegularLiftSlice x d n z =
        cov.liftPath γ (originalClosedRegularInitial x d n z) hγ0 := by
      apply (cov.eq_liftPath_iff' hγ0).mpr
      refine ⟨?_,originalClosedRegularLiftSlice_zero x d n z⟩
      funext u
      exact originalClosedRegularActualLift_proj x d n (u,z)
    have hlast := DFunLike.congr_fun (hU.trans hold.symm) (1:unitInterval)
    unfold originalClosedNativeCapFamily
    rw [dif_pos hy]
    change A (1:unitInterval) = capCoverInclusion x d n (originalClosedRegularEnd x d n z)
    exact (hfill 1).symm.trans (congrArg (capCoverInclusion x d n) hlast)
  · have hyb : y.val.2 ∈ range d.representative := not_not.mp hy
    let q : OriginalClosedNativeBoundaryBand x d n := (y,s)
    obtain ⟨p,hp⟩ := originalClosedNativeProjection_branch x d n q hyb
    have hbase : originalClosedNativeProjection x d n q = capAxisPointInBall x d p :=
      Subtype.ext hp.symm
    have hAt : capBranchedProjection x d n (A (1:unitInterval)) =
        originalClosedNativeProjection x d n q := hAπ 1
    exact (actual_branch_fibre_singleton x d n p _ (hAt.trans hbase)).trans
      (actual_branch_fibre_singleton x d n p _
        ((originalClosedNativeCapFamily_project x d n q).trans hbase)).symm

set_option pp.universes true
#print axioms originalClosedNativeRadialLift_terminal_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
