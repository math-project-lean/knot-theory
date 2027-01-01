import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOriginalChainTwoSeams
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP02
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus NativeActualSourceInteriorAnnulus
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

theorem ct08_original_core_lift_injective :
    Function.Injective (ct08OriginalCoreLift x d G) := by
  intro p q h
  exact (actual_CT08_retained_retraction_core x d G p).symm.trans
    ((congrArg (actual_CT08_retained_source_retraction x d G) h).trans
      (actual_CT08_retained_retraction_core x d G q))

private theorem ct08_source_endpoint_not_interior (side : Bool) (θ : Circle)
    (p : PuncturedSource d.disk) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    p ≠ (actual_CT08_source_end_circle x d side θ).val := by
  intro e
  have h : p ∈ (modelWithCornersEuclideanHalfSpace 2).boundary (PuncturedSource d.disk) :=
    e ▸ (actual_CT08_source_end_circle x d side θ).property
  exact ((modelWithCornersEuclideanHalfSpace 2).isInteriorPoint_iff_not_isBoundaryPoint p).mp hp h

/-- The true original interior seed misses both entire native clock
prism images, not only their endpoints or a rational class. -/
theorem ct08_original_seed_misses_literal_clock_images (side : Bool) (t : capAttachmentTimeOpen x d)
    (p : PuncturedSource d.disk) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    actual_CT08_whole_original_source_to_Sigma x d G p ∉ range
      ((sigmaCT08RetainedMap x d G).comp (actual_CT08_retained_clock_homotopy x d G side t)) := by
  rintro ⟨⟨u,θ⟩,eq⟩
  have e : (actual_CT08_retained_clock_homotopy x d G side t) (u,θ) = ct08OriginalCoreLift x d G p :=
    (retainedInDivisor_open x d G).injective eq
  have g := congrArg (actual_CT08_retained_source_retraction x d G) e
  rw [actual_CT08_retained_retraction_clock] at g
  have e' : actual_CT08_retained_source_retraction x d G (ct08OriginalCoreLift x d G p) = p :=
    actual_CT08_retained_retraction_core x d G p
  exact ct08_source_endpoint_not_interior x d side θ p hp (g.trans e').symm

/-- The same actual original interior seed lies in neither physical cap
range. A putative overlap would be a literal positive-clock seam point. -/
theorem ct08_original_seed_misses_physical_cap_ranges
    (p : PuncturedSource d.disk) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    actual_CT08_whole_original_source_to_Sigma x d G p ∉ ct01ActualIncoming x d G ∧
    actual_CT08_whole_original_source_to_Sigma x d G p ∉ ct01ActualOutgoing x d G := by
  let z := actual_CT08_whole_original_source_to_Sigma x d G p
  have ret : z ∈ ct01ActualRetained x d G := ⟨ct08OriginalCoreLift x d G p,rfl⟩
  constructor
  · intro cap
    let E := actual_CT01_incoming_sigma_intersection x d G
    let q := E.symm ⟨z,cap,ret⟩
    have e : sigmaCT08IncomingMap x d G (((actual_CT01_incoming_source_collar x d G) q).val) = z :=
      congrArg Subtype.val (E.apply_symm_apply ⟨z,cap,ret⟩)
    have g := actual_CT08_retained_clock_incoming_attachment x d G q.1 q.2
    exact ct08_original_seed_misses_literal_clock_images x d G false q.2 p hp
      ⟨(1,q.1),g.trans e⟩
  · intro cap
    let E := actual_CT01_outgoing_sigma_intersection x d G
    let q := E.symm ⟨z,cap,ret⟩
    have e : sigmaCT08OutgoingMap x d G (((actual_CT01_outgoing_source_collar x d G) q).val) = z :=
      congrArg Subtype.val (E.apply_symm_apply ⟨z,cap,ret⟩)
    have g := actual_CT08_retained_clock_outgoing_attachment x d G q.1 q.2
    exact ct08_original_seed_misses_literal_clock_images x d G true q.2 p hp
      ⟨(1,q.1),g.trans e⟩

/-- A witness in the literal compact original annulus interior, and hence
a true retained seed in the same Σ away from both actual caps. -/
theorem ct08_exists_original_interior_seed :
    ∃ p : PuncturedSource d.disk,
      (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p ∧
      actual_CT08_whole_original_source_to_Sigma x d G p ∉ ct01ActualIncoming x d G ∧
      actual_CT08_whole_original_source_to_Sigma x d G p ∉ ct01ActualOutgoing x d G := by
  let u : ClosedAnnulusTime := ⟨1/2,by constructor <;> norm_num⟩
  let p := actualSourceAnnulusParametrization d.disk (1,u)
  have h : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p := by
    apply ((modelWithCornersEuclideanHalfSpace 2).isInteriorPoint_iff_not_isBoundaryPoint p).mpr
    intro hb
    rcases (originalAnnulusParametrization_boundary_iff d.disk 1 u).mp hb with e|e
    · have q := congrArg Subtype.val e
      change (1:ℝ)/2 = 0 at q
      norm_num at q
    · have q := congrArg Subtype.val e
      change (1:ℝ)/2 = 1 at q
      norm_num at q
  exact ⟨p,h,ct08_original_seed_misses_physical_cap_ranges x d G p h⟩

#print axioms ct08_original_core_lift_injective
#print axioms ct08_original_seed_misses_literal_clock_images
#print axioms ct08_original_seed_misses_physical_cap_ranges
#print axioms ct08_exists_original_interior_seed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
