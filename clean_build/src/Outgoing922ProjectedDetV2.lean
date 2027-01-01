import Outgoing922Gate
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

open GG06 GC03
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral

theorem native922_standard_physical_basis (i:Fin 4) :
 incoming909PhysicalBasis i = EuclideanSpace.basisFun (Fin 4) ℝ i := by
  ext j
  simp [incoming909PhysicalBasis,original891TargetFrame,EuclideanSpace.basisFun_apply]

theorem outgoing922_original_projected_det (p:Completion.Surface d.disk)
 (z:Model 4) (src:z∈uniformizingSource S.completion n (chart(p))) (off:normalProjection z≠0)
 (hz:z∈OffAxisSource (G:=S.completion) n (chart(p)))
 (k:Model 4→UnitS3 × capAttachmentTimeOpen x d)
 (same:(originalCollarAmbient x d S.completion true) ∘ k =ᶠ[𝓝 z] uniformizingMap S.completion n (chart(p)))
 (f:E4→E4) (physical:f =ᶠ[𝓝 z] (physicalAttachmentPoint x d true) ∘ k) :
 ∃c:ℝ, 0<c ∧ -(fderiv ℝ f z).det=
 c*((n:ℝ)*normalAmbientOrientationCoefficient S.completion (chart(p)) (normalUniformizingCoordinates n z)) :=by
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 obtain ⟨c,hc,h⟩:=actual905_posted_projection_positive_ratio x d S p true z hz k same f physical
 refine ⟨c,hc,?_⟩
 specialize h incoming909PhysicalBasis
 have ordered:=pullback910_original_uniformizing_ordered S.completion n (chart(p)) z src off
 rw [show (fun i=>mfderiv 𝓘(ℝ,E4) (𝓡 4) (uniformizingMap S.completion n (chart(p))) z (incoming909PhysicalBasis i)) =
       (fun i=>mfderiv 𝓘(ℝ,E4) (𝓡 4) (uniformizingMap S.completion n (chart(p))) z
       ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) by
         funext i; rw [native922_standard_physical_basis];rfl, ordered] at h
 change (-1:ℝ)*physicalFourVolume (fun i=>mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f z (incoming909PhysicalBasis i))=_ at h
 rw [mfderiv_eq_fderiv] at h
 change -1*physicalFourVolume (fun i=>fderiv ℝ f z (incoming909PhysicalBasis i))=_ at h
 simpa only [incoming909_frame_jacobian,neg_one_mul] using h
#print axioms outgoing922_original_projected_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
