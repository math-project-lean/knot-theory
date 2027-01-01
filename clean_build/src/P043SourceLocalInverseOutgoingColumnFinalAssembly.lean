import P043SourceCapsAssembly
import P043SourceLocalInverseOutgoingColumnAssembly
import P043SourceIncomingCanonicalReadPrefix

/-! Original helper P043RotationOutgoingInverseReadbacks; exact post-import bytes follow. -/
section SourceAssemblyPart6

/-! Literal all-slot normalized reading of the actual outgoing inverse column. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInverse
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open Geometry.GG26CanonicalFibre Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037NativeCapArrows P037OutgoingOriginalCap P043RotationNativeCoordinates
open P037OriginalFlat P037NativeAtlas NativeInvariantSmoothing P037Postings P037Posted
open P026FullBundle P026FullFamilyGroupoid
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "U" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "ICharts" => P043RotationOutgoingInterior.charts x d n hn S
local notation "ICover" => P043RotationOutgoingInterior.charts_cover x d n hn S
local notation "IG" => P043RotationOutgoingInterior.base x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "G" => P037ActualNative.outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "Q" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "post" => outgoingCapPosting x d n hn S anchor B hS

variable (β : ℝ) (D : Family x d n S hn β) {r : ℕ}
  (s : P043RotationFullOrderedSection.Data D r)
  (hD : ∀ {q t : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl q) (.inl t)) z,
    D.E A z=P026FullModelPieces.capAction (S:=S) anchor (A.outgoing.index z))

local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor B hS
local notation "ip" => outgoingParameter x d n hn S
local notation "inner" => P043RotationOutgoingInterior.core x d n hn S hS hAb anchor B β D s hD
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor B
local notation "frame" => initialFrame S hS hAb anchor

p043_full_data_linearity_observe "outgoing_column_042"
def oldSupport : Set N := L '' P043RotationOutgoingInterior.supportSet x d n hn S anchor B

p043_full_data_linearity_observe "outgoing_column_043"
include hS in
theorem oldSupport_compact : IsCompact (oldSupport x d n hn S anchor B) := by
  letI := CS
  exact P043CoreOpenExtension.support_compact K (𝓡 4) (post).symm
    (outgoingCapPosting_source x d n hn S anchor B hS)
    (P043RotationOutgoingInterior.supportSet x d n hn S anchor B)
    (P043RotationOutgoingInterior.supportSet_compact x d n hn S anchor B)

p043_full_data_linearity_observe "outgoing_column_044"
include hD in
theorem oldCore_field_zero (j : letI := CS; (ofDiffeomorphicCover (𝓡 4) C cover).Chart) (z : E4)
    (hz : letI := CS; (C j).symm z∉oldSupport x d n hn S anchor B) : letI := CS;
    (oldCore x d n hn S hS hAb anchor B β D s hD).val j z=0 := by
  letI := CS
  change P043CoreOpenExtension.family x d S hS hAb anchor K (𝓡 4) ICharts ICover C
    (post).symm inner j z=0
  exact P043CoreOpenExtension.family_zero x d S hS hAb anchor K (𝓡 4) ICharts ICover C
    (post).symm inner (P043RotationOutgoingInterior.supportSet x d n hn S anchor B)
    (fun q y hy hp=>P043RotationOutgoingInterior.family_zero x d n hn S hS hAb anchor B β D s q y hy hp)
    j z hz

p043_full_data_linearity_observe "outgoing_column_045"
include hD in
theorem oldCore_tangent_zero (p : N) (hp : p∉range L) (v : Fin r→E4) : letI := CS;
    tangent x d S hS hAb anchor (𝓡 4) C cover
      (oldCore x d n hn S hS hAb anchor B β D s hD) p v=0 := by
  letI := CS
  apply P043CoreOpenExtension.tangent_zero x d S hS hAb anchor K (𝓡 4) ICharts ICover C cover
    (post).symm (outgoingCapPosting_source x d n hn S anchor B hS) inner p _ v
  change p∉(post).target
  rwa [posting_target x d n hn S hS anchor B]

p043_full_data_linearity_observe "outgoing_column_046"
include hD in
theorem oldCore_local_read (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn q).domain) (v : Fin r→E4) : letI := CS;
    P043RotationNativeLocalField.localField x d S hS hAb anchor (𝓡 4) C cover
        (oldCore x d n hn S hS hAb anchor B β D s hD) (param q) z v=
      g ((outgoing809NormalizedChart x d n S hn q).projection z) • frame (s.value (.inl q) z v) := by
  letI := CS
  have hp : ip q z∈(post).source := by rw [outgoingCapPosting_source]; exact mem_univ _
  have hq : z∈(ip q).source := by rwa [outgoingParameter_source]
  have hfun : (param q : E4→N)=(post)∘(ip q) := by
    funext y
    exact P043RotationOutgoingCapParameter.parameter_value x d n hn S anchor B hS q y
  have hd := congrArg (β := E4 →L[ℝ] E4)
    (fun f : E4→N=>mfderiv (𝓡 4) (𝓡 4) f z) hfun
  rw [mfderiv_comp z ((post).mdifferentiableAt (by simp) hp)
    ((ip q).mdifferentiableAt (by simp) hq)] at hd
  change mfderiv (𝓡 4) (𝓡 4) (param q) z=
    (mfderiv K (𝓡 4) (post) (ip q z)).comp (mfderiv (𝓡 4) K (ip q) z) at hd
  change tangent x d S hS hAb anchor (𝓡 4) C cover
      (oldCore x d n hn S hS hAb anchor B β D s hD) (param q z)
      (fun j=>mfderiv (𝓡 4) (𝓡 4) (param q) z (v j))=_
  rw [P043RotationOutgoingCapParameter.parameter_value,hd]
  change tangent x d S hS hAb anchor (𝓡 4) C cover
      (oldCore x d n hn S hS hAb anchor B β D s hD) (post (ip q z))
      (fun j=>mfderiv K (𝓡 4) (post) (ip q z) (mfderiv (𝓡 4) K (ip q) z (v j)))=_
  have ht := P043CoreOpenExtension.tangent_posting_read x d S hS hAb anchor K (𝓡 4)
    ICharts ICover C cover (post).symm (outgoingCapPosting_source x d n hn S anchor B hS)
    inner (ip q z) (fun j=>mfderiv (𝓡 4) K (ip q) z (v j))
  change tangent x d S hS hAb anchor (𝓡 4) C cover
      (oldCore x d n hn S hS hAb anchor B β D s hD) (post (ip q z))
      (fun j=>mfderiv K (𝓡 4) (post) (ip q z) (mfderiv (𝓡 4) K (ip q) z (v j)))=
    tangent x d S hS hAb anchor K ICharts ICover inner (ip q z)
      (fun j=>mfderiv (𝓡 4) K (ip q) z (v j)) at ht
  rw [ht]
  have hc := tangent_chart x d S hS hAb anchor K ICharts ICover inner q z hq v
  change tangent x d S hS hAb anchor K ICharts ICover inner (ip q z)
      (fun j=>mfderiv (𝓡 4) K (ip q) z (v j))=(inner).val q z v at hc
  rw [hc,P043RotationOutgoingInterior.core_read]
  exact P043RotationOutgoingInterior.family_on x d n hn S hS hAb anchor B β D s q z hz v

#print axioms oldCore_local_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInverse

end
end SourceAssemblyPart6

/-! Original helper P043RotationCompactToOutgoingReadbacks; exact post-import bytes follow. -/
section SourceAssemblyPart7

/-! The actual gC→outgoing-cap inverse column on the unchanged same-Q
selected compact core and the original outgoing physical quotient channel. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOutgoing
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative P037OriginalFlat P037ActualNative
open Geometry.GG02.Outgoing809 Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P043RotationNativeCoordinates
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29

local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "Q" => P043OutgoingPhysical.coverData x d n hn S anchor w.B hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "frame" => initialFrame S hS hAb anchor
local notation "data" s => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s
local notation "capLaw" => (fun A z=>(D).D29.ordinary.caps_prescribed.2 A z)

p043_full_data_linearity_observe "outgoing_column_047"
def oldCore_read (s : Core) :=
  letI := CS
  P043RotationRestrictedCore.lift_restrict x d S hS hAb anchor (𝓡 4) C cover G
    zeroLaw addLaw orbitLaw
    (P043RotationOutgoingInverse.oldCore x d n hn S hS hAb anchor w.B w.Q.D7.charts.beta QF
       (data s) capLaw)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOutgoing

end
end SourceAssemblyPart7

