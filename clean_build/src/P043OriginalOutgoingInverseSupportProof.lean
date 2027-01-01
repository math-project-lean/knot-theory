import P043OriginalOutgoingInverseTensor
import P043RotationTensorPostSmooth
import P043OriginalOutgoingAxisTensor
import P043NativeCoreLocalReading
import P043RotationOriginalLocalCore
import P043SourceInverseAssembly02
import P043OriginalOutgoingLocalColour
import P043OriginalOutgoingBandParameter
import P043CoreCapCylinderRefinementOrdered
import P043OutgoingPhysicalSourceLift
import P043RotationIncomingCapSource
import P043RotationCapSources
import P043RotationCanonicalGlue
import P043RotationSelectedCore
import P043SourceCapsBetaTransport
import P043RotationSelectedCoreReadback
import P043RotationSelectedCoreLinearity
import P043RotationCanonicalLinearity
import P043RotationCompactFullData
import P043SourceInversePrefixAssembly01
import P043RotationCompactOriginal
import P043RotationSelectedRoundtrip
import P043RotationCompactToIncoming
import P043OriginalIncomingCylinderRegular
import P043OriginalIncomingClockFrame
import P043OriginalIncomingPhysicalForward
import P043OriginalOutgoingCylinderRegular
import P043RotationOutgoingInteriorAtlas
import P043RotationCanonicalSourceReadbacks
import P043RotationOrderedBetaTransport
import P043RotationCanonicalWeightedReadback
import P043NativeCoreDenseWeight
/-! Preserved helper: P043SourceInverseAssembly03. -/
section P043SourceLocalInverseAssemblyPart1

set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043OriginalOutgoingInverseSupport; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! The outgoing inverse column has compact ambient support, obtained
from the input core's literal compact support by the actual outgoing
physical projection. Clamping only extends that map below the region
where the actual g cutoff can be nonzero. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseSupport
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalOutgoingInverseGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "VT" => BoundaryCoord×ℝ
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable {r : ℕ} (s : OrderedCore x d S hS hAb anchor (OutgoingNativeProductModel) (P043OutgoingCylinderAtlas.oldCharts x d n hn) (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn) r)

def clamped (p : Y×ℝ) : Completion.Ambient d.disk :=
  openEndMap (d:=d.disk) true
    (p.1.val.2,⟨max 2 p.2,lt_of_lt_of_le (show (0 : ℝ)<2 by norm_num) (le_max_left (2 : ℝ) p.2)⟩)

include S in
theorem clamped_continuous : Continuous (clamped x d n) := by
  apply (S.completion.outerOpenEnd_openEmbedding).continuous.comp
  apply Continuous.prodMk
  · exact (GG39bBoundaryDescent.outgoingProjection_continuous x d n).comp continuous_fst
  · exact (continuous_const.max continuous_snd).subtype_mk _

theorem clamped_read (p : deep x d n) (hp : 2≤p.val.2) :
    clamped x d n p.val=(posting x d n S p).val := by
  change clamped x d n p.val=
    (P043OriginalOutgoingCylinderTensor.point x d n S (activePoint x d n p)).val
  rw [P043OriginalOutgoingCylinderTensor.point_eq_source]
  apply congrArg (openEndMap (d:=d.disk) true)
  refine Prod.ext (by rfl) ?_
  apply Subtype.ext
  exact max_eq_right hp

def sourceSupport : Set (Y×ℝ) :=
  (NativeCompactCore.core_compactlySupported s).choose

theorem sourceSupport_compact : IsCompact (sourceSupport x d n S hS hAb anchor hn s) :=
  (NativeCompactCore.core_compactlySupported s).choose_spec.1

theorem sourceSupport_zero (p : Y×ℝ)
    (hp : p∉sourceSupport x d n S hS hAb anchor hn s) :
    tangent x d S hS hAb anchor J C cv s p=0 := by
  letI : T2Space (OutgoingBoundary x d n) := by
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
  exact P043RotationPartialCopy.tangent_zero_outside x d S hS hAb anchor J C cv s
    (sourceSupport x d n S hS hAb anchor hn s)
    (NativeCompactCore.core_compactlySupported s).choose_spec.2 p hp

def supportSet : Set (Completion.Ambient d.disk) :=
  clamped x d n '' sourceSupport x d n S hS hAb anchor hn s

theorem supportSet_compact : IsCompact (supportSet x d n S hS hAb anchor hn s) :=
  (sourceSupport_compact x d n S hS hAb anchor hn s).image (clamped_continuous x d n S)

theorem supportSet_inside (q : Completion.Ambient d.disk)
    (hq : q∈supportSet x d n S hS hAb anchor hn s) :
    ∃(y : Y) (t : Completion.PositiveTime),2≤t.val ∧
      q=openEndMap (d:=d.disk) true (y.val.2,t) := by
  obtain ⟨p,hp,rfl⟩ := hq
  exact ⟨p.1,⟨max 2 p.2,lt_of_lt_of_le (show (0 : ℝ)<2 by norm_num) (le_max_left (2 : ℝ) p.2)⟩,le_max_left _ _,rfl⟩

theorem section_zero (p : deep x d n)
    (hp : (posting x d n S p).val∉supportSet x d n S hS hAb anchor hn s) :
    P043OriginalOutgoingInverseTensor.weightedSection x d n S hS hAb anchor hn B s p=0 := by
  by_cases ht : p.val.2≤2
  · have hlow : p.val.2≤2+B.gamma/3 := by have hg : 0<B.gamma := B.gamma_pos;linarith
    apply ContinuousMultilinearMap.ext
    intro v
    change gOutgoing x d n S hn anchor B p.val •
      (tangent x d S hS hAb anchor J C cv s p.val v)=0
    rw [(outgoing_lower x d n S hn anchor B p.val hlow).2]
    exact zero_smul ℝ _
  · have hnot : p.val∉sourceSupport x d n S hS hAb anchor hn s := by
      intro hk
      exact hp ⟨p.val,hk,clamped_read x d n S p (le_of_lt (lt_of_not_ge ht))⟩
    apply ContinuousMultilinearMap.ext
    intro v
    change gOutgoing x d n S hn anchor B p.val •
      (tangent x d S hS hAb anchor J C cv s p.val v)=0
    have hv : tangent x d S hS hAb anchor J C cv s p.val v=0 :=
      congrArg (fun U : ContinuousMultilinearMap ℝ (fun _ : Fin r=>VT) V0 => U v)
        (sourceSupport_zero x d n S hS hAb anchor hn s p.val hnot)
    rw [hv]
    exact smul_zero _

theorem tensor_zero (q : Complement S.completion)
    (hq : q.val∉supportSet x d n S hS hAb anchor hn s) :
    P043OriginalOutgoingInverseTensor.tensor x d n S hS hAb anchor hn B s q=0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have h := P043SignedCoverPushforward.descend_zero_outside (posting x d n S)
    (derivative x d n hn S hS anchor B) (colour x d n S hS anchor hAb)
    (P043OriginalOutgoingInverseTensor.weightedSection x d n S hS hAb anchor hn B s)
    (Subtype.val ⁻¹' supportSet x d n S hS hAb anchor hn s)
    (section_zero x d n S hS hAb anchor hn B s) q hq
  apply ContinuousMultilinearMap.ext
  intro v
  change actualOriginalFrame S.bundle q
    (P043OriginalOutgoingInverseTensor.modelTensor x d n S hS hAb anchor hn B s q v)=0
  change P043OriginalOutgoingInverseTensor.modelTensor x d n S hS hAb anchor hn B s q=0 at h
  rw [h]
  exact map_zero _

#print axioms supportSet_compact
#print axioms tensor_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseSupport

end
end SourceAssemblyPart3


end P043SourceLocalInverseAssemblyPart1
