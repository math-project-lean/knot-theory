import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02OriginalQuotientAtlas
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SourceActualTwoCapGluing001 SourceTruncatedCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open _root_.Topology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def originalClosedTruncation (L : ℝ) : Set (Completion.Ambient d.disk) :=
  {p | actualAttachedTime d.disk p ≤ L}

def originalClosedEndStrip (L : ℝ)
    (p : Completion.AmbientBoundary d.disk × Icc (0 : ℝ) L) : Completion.Ambient d.disk :=
  Completion.ambientEnd d.disk (p.1,⟨p.2.val,p.2.property.1⟩)

theorem originalClosedEndStrip_continuous (L : ℝ) :
    letI := actualAmbientTopology x d G
    Continuous (originalClosedEndStrip x d L) := by
  letI := actualAmbientTopology x d G
  exact (Completion.endMap_continuous _).comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk (fun p : Completion.AmbientBoundary d.disk × Icc (0 : ℝ) L => p.2.property.1)))

theorem originalClosedTruncation_exact (L : ℝ) (hL : 0 ≤ L) :
    originalClosedTruncation x d L =
      range (Completion.ambientCore d.disk) ∪ range (originalClosedEndStrip x d L) := by
  ext p
  refine Quotient.inductionOn p ?_
  rintro (p | ⟨a,t⟩)
  · constructor
    · intro _
      exact Or.inl ⟨p,rfl⟩
    · intro _
      exact hL
  · constructor
    · intro hp
      exact Or.inr ⟨(a,⟨t.val,t.property,hp⟩),rfl⟩
    · rintro (⟨p,hp⟩ | ⟨p,hp⟩)
      · rw [←hp]
        exact hL
      · rw [←hp]
        exact p.2.property.2

/-- The closed time truncation of the original completion itself is the
compact image of the original compact blowup core and its closed cylinder strip. -/
theorem originalClosedTruncation_compact (L : ℝ) (hL : 0 ≤ L) :
    letI := actualAmbientTopology x d G
    IsCompact (originalClosedTruncation x d L) := by
  letI := actualAmbientTopology x d G
  letI := globalBlowup_compactSpace d.disk
  have hB : IsClosed (Completion.AmbientBoundary d.disk) :=
    (𝓡∂ 4).isClosed_boundary (n := ∞) (M := GlobalBlowup d.disk) (by simp)
  letI : CompactSpace (Completion.AmbientBoundary d.disk) :=
    isCompact_iff_compactSpace.mp hB.isCompact
  rw [originalClosedTruncation_exact x d L hL]
  exact (isCompact_range (Completion.core_continuous _)).union
    (isCompact_range (originalClosedEndStrip_continuous x d G L))

#print axioms originalClosedTruncation_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02
