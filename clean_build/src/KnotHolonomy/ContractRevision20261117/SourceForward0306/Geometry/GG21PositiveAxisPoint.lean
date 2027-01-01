import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13StrictEndLocation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PositivePath
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveAxisPoint
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (anchor : Circle)

def positiveAxisSurface : Completion.Surface d :=
  Completion.outerSurfaceEnd d (anchor,⟨2,by norm_num⟩)

def positiveAxisPoint : Model 4 :=
  (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.symm
    (Completion.surfaceMap d (positiveAxisSurface (d := d) anchor))

theorem positiveAxisSurface_target :
    Completion.surfaceMap d (positiveAxisSurface (d := d) anchor) ∈
      (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.target :=
  S.atlas.covers_surface _

theorem positiveAxisPoint_source : positiveAxisPoint S anchor ∈
    (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.source :=
  (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.map_target
    (positiveAxisSurface_target S anchor)

theorem positiveAxisPoint_readback :
    (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart (positiveAxisPoint S anchor) =
      Completion.surfaceMap d (positiveAxisSurface (d := d) anchor) :=
  (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.right_inv
    (positiveAxisSurface_target S anchor)

theorem positiveAxisPoint_last_coordinates :
    positiveAxisPoint S anchor 2=0 ∧ positiveAxisPoint S anchor 3=0 := by
  apply ((S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.surface_iff
    (positiveAxisPoint S anchor) (positiveAxisPoint_source S anchor)).mp
  exact ⟨positiveAxisSurface (d := d) anchor,(positiveAxisPoint_readback S anchor).symm⟩

theorem positiveAxisPoint_normal_zero : normalProjection (positiveAxisPoint S anchor)=0 := by
  obtain ⟨h2,h3⟩ := positiveAxisPoint_last_coordinates S anchor
  ext i
  fin_cases i <;> simp [normalProjection,EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply,h2,h3]

theorem positiveAxisPoint_uniformizing_fixed (n : ℕ) :
    normalUniformizingCoordinates n (positiveAxisPoint S anchor)=positiveAxisPoint S anchor := by
  have hn : KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n
      (normalProjection (positiveAxisPoint S anchor))=0 := by
    rw [positiveAxisPoint_normal_zero]
    simp [KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap]
  rw [normalUniformizingCoordinates,hn,map_zero,add_zero]
  obtain ⟨h2,h3⟩ := positiveAxisPoint_last_coordinates S anchor
  ext i
  fin_cases i <;> simp [tangentialProjection,EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply,h2,h3]

theorem positiveAxisPoint_uniformizing_source : positiveAxisPoint S anchor ∈
    uniformizingSource S.completion nu (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart := by
  change normalUniformizingCoordinates nu (positiveAxisPoint S anchor) ∈
    (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.source
  rw [positiveAxisPoint_uniformizing_fixed]
  exact positiveAxisPoint_source S anchor

theorem positiveAxisPoint_uniformizing_readback :
    uniformizingMap S.completion nu (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart
      (positiveAxisPoint S anchor) = Completion.surfaceMap d (positiveAxisSurface (d := d) anchor) := by
  change (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart
    (normalUniformizingCoordinates nu (positiveAxisPoint S anchor)) = _
  rw [positiveAxisPoint_uniformizing_fixed]
  exact positiveAxisPoint_readback S anchor

theorem positiveAxisSurface_time :
    actualAttachedTime d (Completion.surfaceMap d (positiveAxisSurface (d := d) anchor))=2 := by
  rw [positiveAxisSurface,Completion.surfaceMap_outerEnd]
  rfl

theorem positiveAxisPoint_strictTail : positiveAxisPoint S anchor ∈
    actualStrictTail S (positiveAxisSurface (d := d) anchor) := by
  refine ⟨positiveAxisPoint_uniformizing_source S anchor,?_⟩
  rw [positiveAxisPoint_uniformizing_readback,positiveAxisSurface_time]
  norm_num

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveAxisPoint
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveAxisPoint.positiveAxisPoint_normal_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveAxisPoint.positiveAxisPoint_uniformizing_fixed
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveAxisPoint.positiveAxisSurface_time
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveAxisPoint.positiveAxisPoint_strictTail
