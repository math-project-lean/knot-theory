import KnotHolonomy.ContractRevision20261029.ActualTangentialNormalCover
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Actual constant chart vector fields for tangential limits at the original
normal axis. Their local smoothness is proved from the original smooth
adapted chart; no smoothness or vanishing of the singular normal map at its
axis is asserted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044Tangential
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261029 ActualTangentialNormalCover
open KnotHolonomy.ContractRevision20261020 NativeAxisCurvatureUniqueness

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def adaptedConstantField (C : AdaptedNormalChart G) (v : Model 4) :
    letI := G.ambientCharts
    (q : Completion.Ambient d) → TangentSpace (𝓡 4) q := by
  letI := G.ambientCharts
  intro q
  exact mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart (C.chart.symm q)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm q)).symm v)

theorem adaptedConstantField_contMDiffAt (C : AdaptedNormalChart G)
    (q : Completion.Ambient d) (hq : q ∈ C.chart.target) (v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (T% (adaptedConstantField G C v)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let z := C.chart.symm q
  let lift : Completion.Ambient d → TangentBundle 𝓘(ℝ, Model 4) (Model 4) :=
    fun y => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Model 4)).symm (C.chart.symm y,v)
  have hInv : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ C.chart.symm q :=
    C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hq)
  have hlift : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4).tangent ∞ lift q :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm.contMDiffAt.comp q
      (hInv.prodMk_space contMDiffAt_const)
  have htm := C.smooth.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    C.chart.open_source.uniqueMDiffOn
  have htmAt : ContMDiffAt 𝓘(ℝ, Model 4).tangent (𝓡 4).tangent ∞
      (tangentMapWithin 𝓘(ℝ, Model 4) (𝓡 4) C.chart C.chart.source) (lift q) :=
    htm.contMDiffAt ((C.chart.open_source.preimage (FiberBundle.continuous_proj (Model 4) (TangentSpace 𝓘(ℝ, Model 4)))).mem_nhds
      (C.chart.map_target hq))
  apply (htmAt.comp q hlift).congr_of_eventuallyEq
  filter_upwards [C.chart.open_target.mem_nhds hq] with y hy
  change (⟨y, mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart (C.chart.symm y)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm y)).symm v)⟩ :
      TangentBundle (𝓡 4) (Completion.Ambient d)) =
    ⟨C.chart (C.chart.symm y),
      mfderivWithin 𝓘(ℝ, Model 4) (𝓡 4) C.chart C.chart.source (C.chart.symm y)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm y)).symm v)⟩
  rw [mfderivWithin_of_isOpen C.chart.open_source (C.chart.map_target hy)]
  apply TotalSpace.ext
  · exact (C.chart.right_inv hy).symm
  · exact HEq.rfl

theorem adaptedConstantField_cover (nu : ℕ) (C : AdaptedNormalChart G)
    (z : OffAxisSource (G := G) nu C) (v : Model 4)
    (hv : normalProjection v = 0) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv (𝓡 4) (𝓡 4) (Subtype.val : G.complementOpen → Completion.Ambient d)
      (coverPoint nu C z) (coverTangent nu C z v) =
        adaptedConstantField G C v (uniformizingMap G nu C z.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [originalCover_inclusion_tangent G nu C z v hv]
  unfold adaptedConstantField uniformizingMap
  simp only [Function.comp_apply]
  rw [C.chart.left_inv z.property.1]

theorem uniformizingMap_continuousAt (nu : ℕ) (C : AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ uniformizingSource G nu C) :
    ContinuousAt (uniformizingMap G nu C) z :=
  (C.chart.continuousOn.continuousAt (C.chart.open_source.mem_nhds hz)).comp
    (normalUniformizingCoordinates_continuous nu).continuousAt

theorem adaptedConstantField_surface (C : AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.surfaceCharts
    ∀ (v : TangentSpace (𝓡 2) p),
      adaptedConstantField G C
        (mfderiv (𝓡 2) 𝓘(ℝ, Model 4)
          (fun r => C.chart.symm (Completion.surfaceMap d r)) p v)
        (Completion.surfaceMap d p) =
      mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p v := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  intro v
  exact surface_normal_coordinates_pushforward G C p hp v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044Tangential
