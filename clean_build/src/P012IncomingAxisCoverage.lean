import P012OutgoingFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG13 Geometry.GG17
open Geometry.GG25Axis Geometry.GG14 Geometry.GG16 Geometry.GG24Overlap
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient
open Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)



open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
/-- Every branch point of the original incoming collar has an original atlas
axis centre. This does not shrink the collar or replace its native root. -/
theorem p012_incoming_branch_has_original_axis_chart
    (z : IncomingNativeFilledSeam x d n) (axis : z.val.2=0) :
    ∃ (p : Completion.Surface d.disk) (a : axisPlane),
      a.val∈(S.atlas.charts p).chart.chart.source ∧
      (S.atlas.charts p).chart.chart a.val=
        originalCollarAmbient x d S.completion false z.val.1 := by
  let y := (actualTwoCapOriginalPoint x d S.completion (.inr z.val.1)).val
  obtain ⟨p,hp⟩ := (incomingNativeSeam_original_axis x d S.completion n z).mp axis
  let C := (S.atlas.charts p).chart
  have hpy : Completion.surfaceMap d.disk p=y := hp
  have hy : y∈C.chart.target := hpy ▸ S.atlas.covers_surface p
  let v := C.chart.symm y
  have vs : v∈C.chart.source := C.chart.map_target hy
  have vy : C.chart v=y := C.chart.right_inv hy
  have zero : normalProjection v=0 :=
    (normalProjection_eq_zero_iff v).mpr
      ((C.surface_iff v vs).mp (vy ▸ ⟨p,hpy⟩))
  exact ⟨p,⟨v,zero⟩,vs,vy⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
