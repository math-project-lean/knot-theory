import P043OriginalOutgoingLocalPosting
import P043OriginalParallelFrame
import P043OriginalPuncturedWindow


/-! Construct the original outgoing colour isometry across the branch
axis on an actual original native chart. Its normalization is determined
by the literal pulled end cover; the original GG25 parallel equation
supplies the extension through the whole native box. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingAxisFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG41Product
open Geometry.GG02 Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG25Axis
open Geometry.GG25Canonical Geometry.GG26CanonicalFibre Geometry.GG41Original
open KnotHolonomy.P043OriginalEndReferenceTransport
open P043OriginalPuncturedWindow P043OriginalParallelFrame
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
variable (p : Completion.Surface d.disk)
  (L : ReferenceLift S 𝓘(ℝ,BoundaryCoord) (fun y : (OutgoingBoundary x d n) => y.val.2) true p)
  (a : axisPlane) (ha : a.val∈actualStrictTail S p) (hLa : a.val∈L.chart.target)
local notation "W" => fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ha)
local notation "V0" => V S hS hAb anchor

def radius : ℝ := Classical.choose
  (exists_inside x d S hS hAb p a ha L.chart.target L.chart.open_target hLa)

theorem radius_pos : 0<radius x d n S hS hAb p L a ha hLa :=
  (Classical.choose_spec
    (exists_inside x d S hS hAb p a ha L.chart.target L.chart.open_target hLa)).1

theorem radius_inside :
    ∀q : axisBox a (radius x d n S hS hAb p L a ha hLa),
      boxPost q∈W∩actualStrictTail S p∩L.chart.target :=
  (Classical.choose_spec
    (exists_inside x d S hS hAb p a ha L.chart.target L.chart.open_target hLa)).2

def sheet : Set (Model 4) := punctured a (radius x d n S hS hAb p L a ha hLa)

theorem sheet_target : sheet x d n S hS hAb p L a ha hLa⊆L.chart.target :=
  punctured_subset _ _ _ (fun q=>(radius_inside x d n S hS hAb p L a ha hLa q).2)

theorem sheet_strict : sheet x d n S hS hAb p L a ha hLa⊆actualStrictTail S p :=
  punctured_subset _ _ _ (fun q=>(radius_inside x d n S hS hAb p L a ha hLa q).1.2)

theorem sheet_flat : sheet x d n S hS hAb p L a ha hLa⊆W :=
  punctured_subset _ _ _ (fun q=>(radius_inside x d n S hS hAb p L a ha hLa q).1.1)

theorem sheet_regular : sheet x d n S hS hAb p L a ha hLa⊆
    OffAxisSource n (S.atlas.charts p).chart :=
  punctured_regular x d S p a _
    (fun q=>(radius_inside x d n S hS hAb p L a ha hLa q).1.2)

def sheetPosting := P043OriginalOutgoingLocalPosting.posting x d n S L
  (sheet x d n S hS hAb p L a ha hLa)
  (sheet_target x d n S hS hAb p L a ha hLa)
  (sheet_regular x d n S hS hAb p L a ha hLa)

def sheetPosting_read := P043OriginalOutgoingLocalPosting.posting_original x d n S L
  (sheet x d n S hS hAb p L a ha hLa)
  (sheet_target x d n S hS hAb p L a ha hLa)
  (sheet_regular x d n S hS hAb p L a ha hLa)

def sheetPoint : sheet x d n S hS hAb p L a ha hLa := by
  let h := punctured_nonempty a _ (radius_pos x d n S hS hAb p L a ha hLa)
  exact ⟨h.choose,h.choose_spec⟩

include hPositive anchor in
theorem normalization_exists :
    ∃E : V0≃ₗᵢ[ℝ]AdjointModel,
      ∀z : sheet x d n S hS hAb p L a ha hLa,∀v : V0,
        actualLocalColourField S hS p a.val z.val (E v)=
          postedFrame x d S hS hAb anchor p
            (sheet x d n S hS hAb p L a ha hLa)
            (sheetPosting x d n S hS hAb p L a ha hLa)
            (sheetPosting_read x d n S hS hAb p L a ha hLa) z v := by
  exact outgoing_normalized x d S hS hAb anchor p a.val ha hPositive
    (sheet x d n S hS hAb p L a ha hLa)
    (punctured_open _ _)
    (punctured_preconnected _ _ (radius_pos x d n S hS hAb p L a ha hLa))
    (sheet_flat x d n S hS hAb p L a ha hLa)
    (sheetPoint x d n S hS hAb p L a ha hLa)
    (sheetPosting x d n S hS hAb p L a ha hLa)
    (sheetPosting_read x d n S hS hAb p L a ha hLa)
    (fun z hz=>(sheet_strict x d n S hS hAb p L a ha hLa hz).2)

#print axioms radius_inside
#print axioms normalization_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingAxisFrame
