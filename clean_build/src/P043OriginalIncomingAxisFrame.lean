import P043OriginalIncomingLocalParallel
import P043OriginalPuncturedWindow

/-! Construct the original incoming colour isometry across the branch
axis on an actual original native chart. Its normalization is determined
by the literal pulled end cover; the original P012 parallel equation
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingAxisFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG02 Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG25Axis
open Geometry.GG25Canonical Geometry.GG26CanonicalFibre Geometry.GG41Original
open KnotHolonomy.P043OriginalEndReferenceTransport
open P043OriginalPuncturedWindow P043OriginalParallelFrame
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001
open SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
variable (p : Completion.Surface d.disk)
  (L : ReferenceLift S (𝓡 3) (incomingNativeSphereMap n) false p)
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

def sheetPoint : sheet x d n S hS hAb p L a ha hLa := by
  let h := punctured_nonempty a _ (radius_pos x d n S hS hAb p L a ha hLa)
  exact ⟨h.choose,h.choose_spec⟩

def sheetOpen : TopologicalSpace.Opens (Model 4) :=
  ⟨sheet x d n S hS hAb p L a ha hLa,punctured_open _ _⟩

variable (tau : capAttachmentTimeOpen x d)
local notation "U" => sheetOpen x d n S hS hAb p L a ha hLa
local notation "hU" => sheet_target x d n S hS hAb p L a ha hLa
local notation "hr" => sheet_regular x d n S hS hAb p L a ha hLa
local notation "z0" => sheetPoint x d n S hS hAb p L a ha hLa

include anchor hR in
theorem normalization_exists :
    ∃E : V0≃ₗᵢ[ℝ]AdjointModel,
      ∀z : U,∀v : V0,
        actualLocalColourField S hS p a.val z.val (E v)=
          P043OriginalIncomingLocalParallel.regularFrame x d n S hS hAb anchor hR p L
            U hU hr tau z0 z v := by
  apply normalize_columns x d S hS hAb anchor p a.val ha U (U).isOpen
    (punctured_preconnected _ _ (radius_pos x d n S hS hAb p L a ha hLa))
    (sheet_flat x d n S hS hAb p L a ha hLa) z0
  intro v
  refine ⟨P043OriginalIncomingLocalParallel.column x d n S hS hAb anchor hR p L U hU hr tau z0 v,
    P043OriginalIncomingLocalParallel.column_smooth x d n S hS hAb anchor hR p L U hU hr tau z0 v,
    ?_,?_⟩
  · intro z
    exact P043OriginalIncomingLocalParallel.column_read x d n S hS hAb anchor hR p L
      U hU hr tau z0 v z
  · intro z hz w
    exact P043OriginalIncomingLocalParallel.column_parallel x d n S hS hAb anchor hR p L
      U hU hr tau z0
      (fun y hy=>(sheet_strict x d n S hS hAb p L a ha hLa hy).2) v z hz w

#print axioms radius_inside
#print axioms normalization_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingAxisFrame
