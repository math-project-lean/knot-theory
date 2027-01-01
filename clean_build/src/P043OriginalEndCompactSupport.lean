import GG39bOriginalProductEnds

/-! Compact support on the actual full cylinders. The source compact set
bounds the original continuous attached clock. Multiplication by the
rotation entry, which vanishes below its original a, then confines support
to a compact native boundary times a finite closed raw-time interval. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 160000
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalEndCompactSupport
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open Geometry.GG41Original
universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem original_clock_bound (K : Set (Completion.Ambient d.disk)) (hK : IsCompact K) :
    ∃M : ℝ,∀q∈K,actualAttachedTime d.disk q≤M := by
  obtain ⟨M,hM⟩ := (hK.image (actualAttachedTime_continuous d.disk)).bddAbove
  exact ⟨M,fun q hq=>hM (mem_image_of_mem _ hq)⟩

def strip (Y : Type v) (a M : ℝ) : Set (Y×ℝ) := univ×ˢIcc a M

theorem strip_compact (Y : Type v) [TopologicalSpace Y] [CompactSpace Y] (a M : ℝ) :
    IsCompact (strip Y a M) := isCompact_univ.prod isCompact_Icc

theorem actual_posting_in_strip {Y : Type v} (pi : Y→UnitS3) (side : Bool)
    (K : Set (Completion.Ambient d.disk)) (M : ℝ)
    (hM : ∀q∈K,actualAttachedTime d.disk q≤M)
    (a : ℝ) (p : Y×Completion.PositiveTime) (ha : a≤p.2.val)
    (hp : openEndMap (d:=d.disk) side (pi p.1,p.2)∈K) :
    (p.1,p.2.val)∈strip Y a M := by
  refine ⟨mem_univ _,ha,?_⟩
  have h := hM _ hp
  rwa [actualAttachedTime_openEnd_all] at h

theorem incoming_compact_control (n : ℕ) (K : Set (Completion.Ambient d.disk))
    (hK : IsCompact K) (a : ℝ) :
    ∃M : ℝ,IsCompact (strip IncomingBoundary a M) ∧
      ∀p : IncomingBoundary×Completion.PositiveTime,a≤p.2.val→
        GG39bOriginalEnds.incomingPosting x d n p∈K→(p.1,p.2.val)∈strip IncomingBoundary a M := by
  obtain ⟨M,hM⟩ := original_clock_bound x d K hK
  refine ⟨M,strip_compact _ a M,?_⟩
  intro p ha hp
  exact actual_posting_in_strip x d _ false K M hM a p ha hp

#print axioms incoming_compact_control
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalEndCompactSupport
