import P026MixedIncomingParallel

/-! Convert a genuine original end-gauge column to its original normal
chart. The original connection equation is used at the actual arbitrary
clock t>1; there is no upper retained-band restriction. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalNativeGaugeParallel
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature
open NativeProductEndAdjointFrame PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG13 Geometry.GG13CoverNative
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot}
  {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
  (p : Completion.Surface d) (side : Bool) (anchor : physicalEndOpen S.completion side)

theorem end_to_normal (K : Model 4→AdjointModel) (z : Model 4)
    (hz : z∈OffAxisSource n (S.atlas.charts p).chart)
    (hend : (coverPoint n (S.atlas.charts p).chart ⟨z,hz⟩).val∈actualEndOpen S.completion side)
    (ht : 1<actualAttachedTime d (coverPoint n (S.atlas.charts p).chart ⟨z,hz⟩).val)
    (hK : ContDiffAt ℝ ∞ K z) (v : Model 4)
    (hpar : fderiv ℝ K z v+originalEndTangentCoefficient S p side anchor ⟨z,hz⟩ v (K z)=0) :
    fderiv ℝ (fun y=>actualEndToOriginalModelField S.bundle (S.atlas.charts p) side y (K y)) z v+
      actualReferenceCoverCoefficients S hS p z v
        (actualEndToOriginalModelField S.bundle (S.atlas.charts p) side z (K z))=0 := by
  let H := actualEndToOriginalModelField S.bundle (S.atlas.charts p) side
  have hH := (actualEndToOriginalModelField_contDiffAt S.bundle (S.atlas.charts p)
    side ⟨z,hz⟩ hend).differentiableAt (by simp)
  have hprod := hH.hasFDerivAt.clm_apply (hK.differentiableAt (by simp)).hasFDerivAt
  have hd : fderiv ℝ (fun y=>H y (K y)) z v=
      H z (fderiv ℝ K z v)+fderiv ℝ H z v (K z) :=
    congrArg (fun L : Model 4→L[ℝ]AdjointModel=>L v) hprod.fderiv
  have hc := actualEndToOriginalModelField_referencePDE S hS p side anchor
    ⟨z,hz⟩ hend ht v (K z)
  change fderiv ℝ (fun y=>H y (K y)) z v+
    referenceCoverCoefficients S hS p z v (H z (K z))=0
  rw [hd,add_assoc,hc,←(H z).map_add,hpar,(H z).map_zero]

#print axioms end_to_normal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalNativeGaugeParallel
