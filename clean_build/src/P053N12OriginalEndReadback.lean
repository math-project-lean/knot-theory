import P053N12OriginalFullBaseWeight
import P053N12OriginalEndRate
import KnotHolonomy.P002I02.OriginalNativeDensity
import GG39bOriginalProductEnds
/-! The original full-axis end scalar law, proved from its original
regular-end admission. Equality is extended only on actual open native
chart subsets by the already proved original off-axis density theorem. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P043OriginalWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCompletionCompactSublevel001
open KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)


variable (side : Bool)

theorem originalBaseWeight_on_actual_end (q : Completion.Ambient d)
    (hq : q∈actualEndOpen S.completion side) (ht : 1<actualAttachedTime d q) :
    (originalBaseWeight S hphi).val q=
      Real.exp (-effectiveRate (reducible:=reducible) (delta:=delta) side * actualAttachedTime d q) := by
  classical
  let A := originalNativeAtlas S
  obtain ⟨i,z,hz,hzq⟩ := A.covers q
  let W : Set (Completion.Ambient d) :=
    (actualEndOpen S.completion side : Set (Completion.Ambient d)) ∩
      {p | 1<actualAttachedTime d p}
  have hW : IsOpen W :=
    (actualEndOpen S.completion side).isOpen.inter
      (isOpen_lt continuous_const (actualAttachedTime_continuous d))
  let U : Set (Model 4) := originalNativeDomain S i ∩ originalNativeProjection S i ⁻¹' W
  have hpi : ContinuousOn (originalNativeProjection S i) (originalNativeDomain S i) :=
    A.projection_continuous i
  have hU : IsOpen U := hpi.isOpen_inter_preimage (originalNativeDomain_open S i) hW
  have hclock : ContinuousOn (fun y => actualAttachedTime d (originalNativeProjection S i y))
      (originalNativeDomain S i) :=
    (actualAttachedTime_continuous d).comp_continuousOn hpi
  have heq : EqOn (fun y => (originalBaseWeight S hphi).val (originalNativeProjection S i y))
      (fun y => Real.exp (-effectiveRate (reducible:=reducible) (delta:=delta) side *
        actualAttachedTime d (originalNativeProjection S i y))) U := by
    apply originalNativeOpenSource_eqOn_of_offAxis S i hU inter_subset_left
    · exact ((originalBaseWeight S hphi).smooth i).continuousOn.mono inter_subset_left
    · exact (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hclock)).mono inter_subset_left
    · intro y hy
      obtain ⟨p,hp⟩ := hy.1.2.1
      have hoff : ASDGeometry.openEndMap (d:=d) side p∉range (Completion.surfaceMap d) := by
        rw [hp]
        exact hy.2.2
      have htime : 1<p.2.val := by
        have hh := hy.1.2.2
        change 1<actualAttachedTime d (originalNativeProjection S i y) at hh
        rw [←hp,actualAttachedTime_openEnd_all] at hh
        exact hh
      have hr := originalBaseWeight_readback S hphi (ASDGeometry.endPoint S.completion side p hoff)
      have htau := hphi.1.2.2.2 side p htime hoff
      change (originalBaseWeight S hphi).val (originalNativeProjection S i y)=
        Real.exp (-effectiveRate (reducible:=reducible) (delta:=delta) side *
          actualAttachedTime d (originalNativeProjection S i y))
      rw [←hp,actualAttachedTime_openEnd_all]
      change (originalBaseWeight S hphi).val (ASDGeometry.endPoint S.completion side p hoff).val=_
      rw [hr,htau]
      by_cases hs : reducible side <;> simp [effectiveRate,hs]
  have hzU : z∈U := ⟨hz,by change A.projection i z∈W; rw [hzq];exact ⟨hq,ht⟩⟩
  have hh := heq hzU
  change (originalBaseWeight S hphi).val (A.projection i z)=
    Real.exp (-effectiveRate (reducible:=reducible) (delta:=delta) side * actualAttachedTime d (A.projection i z)) at hh
  simpa only [hzq] using hh

/-- Every original end point, including the branch axis, has the exact
admitted reducible/irreducible exponential at all t>1. -/
theorem originalBaseWeight_openEnd (p : UnitS3 × Completion.PositiveTime) (ht : 1<p.2.val) :
    (originalBaseWeight S hphi).val (ASDGeometry.openEndMap (d:=d) side p)=
      Real.exp (-effectiveRate (reducible:=reducible) (delta:=delta) side*p.2.val) := by
  have h := originalBaseWeight_on_actual_end S hphi side
    (ASDGeometry.openEndMap (d:=d) side p) ⟨p,rfl⟩
    (by rw [actualAttachedTime_openEnd_all]; exact ht)
  simpa only [actualAttachedTime_openEnd_all] using h

end KnotHolonomy.P043OriginalWeight

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalEnds
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

theorem incoming_original_weight (p : IncomingBoundary × Completion.PositiveTime) (ht : 1<p.2.val) :
    (originalBaseWeight S hphi).val (incomingPosting x d n p)=
      Real.exp (-effectiveRate (reducible:=reducible) (delta:=delta) false*p.2.val) :=
  originalBaseWeight_openEnd S hphi false _ ht

theorem outgoing_original_weight (p : OutgoingBoundary x d n × Completion.PositiveTime) (ht : 1<p.2.val) :
    (originalBaseWeight S hphi).val (outgoingPosting x d n p)=
      Real.exp (-effectiveRate (reducible:=reducible) (delta:=delta) true*p.2.val) :=
  originalBaseWeight_openEnd S hphi true _ ht

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalEnds
