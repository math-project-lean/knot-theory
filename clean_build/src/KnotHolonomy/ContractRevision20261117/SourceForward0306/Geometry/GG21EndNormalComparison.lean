import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveAxisPoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry ASDNormalConventions
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveAxisPoint
open KnotHolonomy.Family.KnotTubeMap
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (anchor : Circle)

/-- Only a fixed angle is chosen. No globally continuous arg is asserted. -/
def positiveEndCoordinates : Model 2 := WithLp.toLp 2 ![(anchor : ℂ).arg,2]

theorem positiveEndCoordinates_surface :
    surfaceEndPoint (d := d) true (positiveEndCoordinates anchor) =
      positiveAxisSurface (d := d) anchor := by
  simp [surfaceEndPoint,positiveEndCoordinates,positiveAxisSurface,Circle.exp_arg]

theorem originalPositiveEndTube_zero :
    originalEndTube (d := d) true (positiveEndCoordinates anchor) 0 =
      Completion.surfaceMap d (positiveAxisSurface (d := d) anchor) := by
  simp [originalEndTube,positiveEndCoordinates,positiveAxisSurface,
    Completion.surfaceMap_outerEnd,tubeMap_zero,Circle.exp_arg]

theorem originalPositiveEndTube_zero_target :
    originalEndTube (d := d) true (positiveEndCoordinates anchor) 0 ∈
      (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.target := by
  rw [originalPositiveEndTube_zero]
  exact positiveAxisSurface_target S anchor

/-- Literal original raw knot tube in the actual native chart inverse. -/
def originalNormalSliceCoordinates (v : Model 2) : Model 4 :=
  (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.symm
    (originalEndTube (d := d) true (positiveEndCoordinates anchor) v)

theorem originalNormalSliceCoordinates_zero :
    originalNormalSliceCoordinates S anchor 0 = positiveAxisPoint S anchor := by
  unfold originalNormalSliceCoordinates
  rw [originalPositiveEndTube_zero]
  rfl

/-- The actual normal derivative block, not arbitrary invertible matrix data. -/
def originalNormalDerivativeBlock : Model 2 →L[ℝ] Model 2 :=
  endNormalTransitionInFrame S.completion
    (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart
    (originalEndTube (d := d)) true (positiveEndCoordinates anchor)

theorem originalNormalDerivativeBlock_readback :
    originalNormalDerivativeBlock S anchor =
      normalProjection.comp (fderiv ℝ (originalNormalSliceCoordinates S anchor) 0) := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison.originalPositiveEndTube_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison.originalPositiveEndTube_zero_target
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison.originalNormalSliceCoordinates_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison.originalNormalDerivativeBlock_readback
