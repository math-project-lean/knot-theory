import CT01OriginalSourceIntegralAnnulusComparison
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Topology
open scoped unitInterval Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceIntegralAnnulusEnds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open CT01OriginalSourceIntegralAnnulusStrip CT01OriginalSourceIntegralAnnulusComparison

variable {K : Representative} (d : ImmersedDisk K)

theorem original_integral_annulus_outer_actual (θ : Circle) :
    sourceAnnulusSlice d 1 θ = (outerSourceBoundary d θ).val := by
  apply Subtype.ext
  change actualSourceAnnulusPoint d θ 1 = circlePoint θ
  simp [actualSourceAnnulusPoint,actualSourceAnnulusRadius]

theorem original_integral_annulus_inner_actual (θ : Circle) :
    sourceAnnulusSlice d 0 θ = (innerSourceBoundary d θ).val := by
  apply Subtype.ext
  change actualSourceAnnulusPoint d θ 0 =
    innerSource (punctureGeometry d).center (punctureGeometry d).radius θ
  simp [actualSourceAnnulusPoint,actualSourceAnnulusRadius,innerSource]

/-- No interior point in native annular coordinates is hit by the inner
retraction error chain. -/
theorem original_integral_inner_error_maps_to_complement
    (p : PuncturedSource d) (hp : (actualSourceAnnulusHomeomorph d p).2 ≠ 0) :
    MapsTo (sourceAnnulusSlice d 0) univ ({p}ᶜ) := by
  intro θ _ h
  apply hp
  have h' := congrArg (fun a => (actualSourceAnnulusHomeomorph d a).2) h
  change ((actualSourceAnnulusHomeomorph d) ((actualSourceAnnulusHomeomorph d).symm (θ,0))).2 =
    (actualSourceAnnulusHomeomorph d p).2 at h'
  rw [Homeomorph.apply_symm_apply] at h'
  exact h'.symm

#print axioms original_integral_annulus_outer_actual
#print axioms original_integral_annulus_inner_actual
#print axioms original_integral_inner_error_maps_to_complement
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceIntegralAnnulusEnds
