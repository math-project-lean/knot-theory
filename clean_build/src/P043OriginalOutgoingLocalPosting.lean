import P043OriginalOutgoingEndPosting
import P043OriginalEndInverseReadback


/-! The inverse of the genuine full-axis native end lift supplies the
literal original pulled end covering on its regular locus. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingLocalPosting
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open Geometry.GG41Product
open Geometry.GG02 Geometry.GG20 Geometry.GG22 Geometry.GG24 Geometry.GG41Original
open KnotHolonomy.P043OriginalEndReferenceTransport
open P043OriginalOutgoingEndPosting
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
variable {p : Completion.Surface d.disk}
variable (L : ReferenceLift S 𝓘(ℝ,BoundaryCoord) (fun y : OutgoingBoundary x d n => y.val.2) true p)
  (U : Set (Model 4)) (hU : U⊆L.chart.target)
  (hreg : U⊆OffAxisSource n (S.atlas.charts p).chart)

def nativeParameter (z : U) : outgoingRegularBoundaryOpen x d n×Completion.PositiveTime :=
  (⟨(L.chart.symm z.val).1,inverse_regular L z.val (hU z.property) (hreg z.property)⟩,
    ⟨(L.chart.symm z.val).2,L.positive _ (L.chart.map_target (hU z.property))⟩)

theorem nativeParameter_continuous : Continuous (nativeParameter x d n S L U hU hreg) := by
  have h : Continuous (fun z : U=>L.chart.symm z.val) :=
    L.chart.symm.toOpenPartialHomeomorph.continuousOn.comp_continuous continuous_subtype_val
      (fun z=>hU z.property)
  exact (h.fst.subtype_mk _).prodMk (h.snd.subtype_mk _)

def posting : C(U,ActualPulledEndCover x d S) :=
  ⟨fun z=>nativePosting x d n S (nativeParameter x d n S L U hU hreg z),
    (nativePosting_continuous x d n S).comp
      (nativeParameter_continuous x d n S L U hU hreg)⟩

theorem posting_read (z : U) :
    (posting x d n S L U hU hreg z).val.2.val.val=
      uniformizingMap S.completion n (S.atlas.charts p).chart z.val := by
  rw [show (posting x d n S L U hU hreg z).val.2.val.val=
      (nativePosting x d n S (nativeParameter x d n S L U hU hreg z)).val.2.val.val from rfl]
  rw [nativePosting_read]
  exact (inverse_physical L z.val (hU z.property)).symm

theorem posting_original (z : U) :
    (posting x d n S L U hU hreg z).val.2.val.val=
      uniformizingMap S.completion n (S.atlas.charts p).chart z.val ∧
      z.val∈OffAxisSource n (S.atlas.charts p).chart :=
  ⟨posting_read x d n S L U hU hreg z,hreg z.property⟩

#print axioms nativeParameter_continuous
#print axioms posting_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingLocalPosting
