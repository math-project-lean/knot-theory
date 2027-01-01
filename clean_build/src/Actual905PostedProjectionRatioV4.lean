import Actual905NativePositiveRatio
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

theorem actual905_posted_projection_positive_ratio (p:Completion.Surface d.disk) (side:Bool)
    (z:Model 4) (hz:z∈OffAxisSource (G:=S.completion) n (chart(p)))
    (k:Model 4→UnitS3 × capAttachmentTimeOpen x d)
    (same: (originalCollarAmbient x d S.completion side) ∘ k =ᶠ[𝓝 z]
        uniformizingMap S.completion n (chart(p)))
    (f:E4→E4) (physical:f =ᶠ[𝓝 z] (physicalAttachmentPoint x d side) ∘ k) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 4 → E4,
      physicalCalibratedVolume side (fun i => mvfderiv 𝓘(ℝ,E4) f z (w i)) =
      c * S.completion.ambientOrientation.topForm
        (uniformizingMap S.completion n (chart(p)) z)
        (fun i => mfderiv 𝓘(ℝ,E4) (𝓡 4)
          (uniformizingMap S.completion n (chart(p))) z (w i)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨c,hc,h⟩ := actual905_native_parameter_positive_ratio x d S p side z hz k same
  refine ⟨c,hc,?_⟩
  have hpoint : (actualOriginalSidePoint x d S.completion side (k z)).val =
      uniformizingMap S.completion n (chart(p)) z := same.self_of_nhds
  have hd : mfderiv 𝓘(ℝ,E4) (𝓡 4)
      ((fun q => (actualOriginalSidePoint x d S.completion side q).val) ∘ k) z =
      mfderiv 𝓘(ℝ,E4) (𝓡 4) (uniformizingMap S.completion n (chart(p))) z :=
    same.mfderiv_eq (I := 𝓘(ℝ,E4)) (I' := 𝓡 4)
  have hf : mvfderiv 𝓘(ℝ,E4) f z =
      mvfderiv 𝓘(ℝ,E4) ((physicalAttachmentPoint x d side) ∘ k) z :=
    physical.mfderiv_eq (I := 𝓘(ℝ,E4)) (I' := 𝓘(ℝ,E4))
  intro w
  rw [hf, ←hpoint, ←hd]
  exact h w
#print axioms actual905_posted_projection_positive_ratio
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
