import Posted906LocalSmooth
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG01 GG13CoverNative GP01 GG13
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.Development.ImmersedCobordism Completion
universe u
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n x.omega)
set_option quotPrecheck false
local notation "chart(" p ")" => (S.atlas.charts p).chart

/-- Pointwise TRUE chart off-axis membership suffices. It is not necessary to
place every point of a total extension in the punctured chart. -/
theorem posted906_native_parameter_punctured (p:Completion.Surface d.disk) (side:Bool)
    (z:Model 4) (hz:z∈OffAxisSource (G:=S.completion) n (chart(p)))
    (k:Model 4→UnitS3 × capAttachmentTimeOpen x d)
    (same: (originalCollarAmbient x d S.completion side) ∘ k =ᶠ[𝓝 z]
        uniformizingMap S.completion n (chart(p))) :
    ContMDiffAt 𝓘(ℝ,Model 4) ambientEndModel ∞ k z := by
  apply posted906_original_parameter_smooth_germ x d S p side z id k
  · exact (S.atlas.charts p).offAxis_open.mem_nhds hz
  · exact same
  · exact contDiffAt_id
#print axioms posted906_native_parameter_punctured
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
