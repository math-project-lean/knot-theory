import CT01OriginalCT08SelectedClockReceiver
import CT01LiteralRetainedW
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Manifold DifferentialGeometry.Topology
open scoped unitInterval ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09RetainedCappingBoundary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031053
open CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01LiteralRetainedW CT01CurrentAmbientRetainedOpenSDR
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "R" => originalSurfacePortion x d G
local notation "W" => GlobalBlowup d.disk
local notation "T" => capAttachmentTimeOpen x d
local notation "B" => unitInterval × Circle
local notation "J" => AmbientBoundary d.disk

/-- This is the restriction of the already adopted CT01 collapse, not a
separately selected model for W. -/
def actualCT09RetainedToW : C(R,W) := by
  let := G.surfaceCharts
  let := G.ambientCharts
  let := actualAmbientTopology x d G
  let E := ct01CurrentRetainedOpenChart x d G
  let S : C(R,capAttachmentOriginalPiece x d G) :=
    ⟨originalSurfacePointInPiece x d G,
      (G.surfaceEmbedding.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact (actual_CT01_retained_W_collapse x d G).comp ((⟨E,E.continuous⟩ : C(_, _)).comp S)

theorem actual_CT09_retained_capping_clocks_hit_W_boundary (t : T) (p : B) :
    actualCT09RetainedToW x d G (exactCT08IncomingClock x d G t p) =
        (boundarySurfaceMap d.disk (innerSourceBoundary d.disk p.2)).val ∧
    actualCT09RetainedToW x d G (outgoingOriginalCylinder x d G t p) =
        (boundarySurfaceMap d.disk (outerSourceBoundary d.disk p.2)).val := by
  let := actualAmbientTopology x d G
  let u : EndTime := ⟨p.1.val*(2+t.val),
    mul_nonneg p.1.property.1 (capAttachmentShift x d t).property.le⟩
  constructor
  · let a := originalSurfacePointInPiece x d G (exactCT08IncomingClock x d G t p)
    let b := boundarySurfaceMap d.disk (innerSourceBoundary d.disk p.2)
    have eq : a.val = ambientEnd d.disk (b,u) := surfaceMap_end d.disk _
    have he := actual_CT01_retained_W_end_model x d G b u (eq ▸ a.property)
    change actual_CT01_retained_W_collapse x d G (ct01CurrentRetainedOpenChart x d G a) = _
    exact (congrArg (fun z => actual_CT01_retained_W_collapse x d G
      (ct01CurrentRetainedOpenChart x d G z)) (Subtype.ext eq)).trans he
  · let a := originalSurfacePointInPiece x d G (outgoingOriginalCylinder x d G t p)
    let b := boundarySurfaceMap d.disk (outerSourceBoundary d.disk p.2)
    have eq : a.val = ambientEnd d.disk (b,u) := surfaceMap_end d.disk _
    have he := actual_CT01_retained_W_end_model x d G b u (eq ▸ a.property)
    change actual_CT01_retained_W_collapse x d G (ct01CurrentRetainedOpenChart x d G a) = _
    exact (congrArg (fun z => actual_CT01_retained_W_collapse x d G
      (ct01CurrentRetainedOpenChart x d G z)) (Subtype.ext eq)).trans he

open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure

/-- The correction uses the SAME retained chains (not new cylinder chains).
Their projection through actual W collapse has one boundary-supported sum. -/
theorem actual_CT09_retained_prisms_collapse_supported (t : T)
    (pi po : (chains R).X 2)
    (hi : SupportedIn 2 (range (exactCT08IncomingClock x d G t)) pi)
    (ho : SupportedIn 2 (range (outgoingOriginalCylinder x d G t)) po) :
    SupportedIn 2 (J : Set W) ((push (actualCT09RetainedToW x d G)).f 2 (pi+po)) := by
  let C := actualCT09RetainedToW x d G
  have lift (F : C(B,R)) (hF : ∀ b, C (F b) ∈ (J : Set W))
      (z : (chains R).X 2) (hz : SupportedIn 2 (range F) z) :
      SupportedIn 2 (J : Set W) ((push C).f 2 z) := by
    have hK (p : ↥(range F)) : C p.val ∈ (J : Set W) := by
      obtain ⟨q,hq⟩ := p.property
      rw [← hq]
      exact hF q
    let k : C(↥(range F),J) := ⟨fun p => ⟨C p.val,hK p⟩,
      (C.continuous.comp continuous_subtype_val).subtype_mk hK⟩
    obtain ⟨v,hv⟩ := hz
    change (push (singularSubspaceInclusion (range F))).f 2 v = z at hv
    refine ⟨(push k).f 2 v,?_⟩
    change ((push k).f 2 ≫ (push (singularSubspaceInclusion (J : Set W))).f 2) v = _
    rw [← HomologicalComplex.comp_f,← integralSingularChainMap_comp]
    have eq : (singularSubspaceInclusion (J : Set W)).comp k =
        C.comp (singularSubspaceInclusion (range F)) := rfl
    rw [eq,integralSingularChainMap_comp,HomologicalComplex.comp_f]
    change (push C).f 2 ((push (singularSubspaceInclusion (range F))).f 2 v) = _
    rw [hv]
  rw [map_add]
  apply Submodule.add_mem
  · apply lift (exactCT08IncomingClock x d G t) _ pi hi
    intro b
    rw [(actual_CT09_retained_capping_clocks_hit_W_boundary x d G t b).1]
    exact (boundarySurfaceMap d.disk (innerSourceBoundary d.disk b.2)).property
  · apply lift (outgoingOriginalCylinder x d G t) _ po ho
    intro b
    rw [(actual_CT09_retained_capping_clocks_hit_W_boundary x d G t b).2]
    exact (boundarySurfaceMap d.disk (outerSourceBoundary d.disk b.2)).property

#print axioms actual_CT09_retained_capping_clocks_hit_W_boundary
#print axioms actual_CT09_retained_prisms_collapse_supported
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09RetainedCappingBoundary
