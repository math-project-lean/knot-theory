import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOriginalCoreSeed
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

/-- Off the actual intrinsic boundary, the full completion retraction has
precisely the true original core as preimage. In particular no point from
either attached cylinder contributes to this local chart. -/
theorem ct08_original_core_interior_preimage
    (U : Set (PuncturedSource d.disk))
    (hU : ∀ p ∈ U, (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    (ct08OriginalCoreLift x d G) '' U =
      actual_CT08_retained_source_retraction x d G ⁻¹' U := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    change actual_CT08_retained_source_retraction x d G (ct08OriginalCoreLift x d G p) ∈ U
    have h := actual_CT08_retained_retraction_core x d G p
    exact h.symm ▸ hp
  · intro h
    obtain ⟨q,hq⟩ := q
    refine Quotient.inductionOn q (fun j hj h' => ?_) hq h
    rcases j with p|⟨p,t⟩
    · exact ⟨p,h',Subtype.ext rfl⟩
    · have ht : p.val ∈ U := h'
      exact False.elim (((modelWithCornersEuclideanHalfSpace 2).isInteriorPoint_iff_not_isBoundaryPoint p.val).mp
        (hU p.val ht) p.property)

/-- Every open interior subset of the actual original source maps to an
open subset of the same physical capped Σ. -/
theorem ct08_original_core_interior_image_open
    (U : Set (PuncturedSource d.disk)) (o : IsOpen U)
    (hU : ∀ p ∈ U, (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    IsOpen ((actual_CT08_whole_original_source_to_Sigma x d G) '' U) := by
  have e : (actual_CT08_whole_original_source_to_Sigma x d G) '' U =
      (sigmaCT08RetainedMap x d G) '' ((ct08OriginalCoreLift x d G) '' U) := by
    rw [image_image]
    rfl
  rw [e,ct08_original_core_interior_preimage x d G U hU]
  exact (retainedInDivisor_open x d G).isOpenMap _ (o.preimage
    (actual_CT08_retained_source_retraction x d G).continuous)

#print axioms ct08_original_core_interior_preimage
#print axioms ct08_original_core_interior_image_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
