import P026TruthAuditBundleRecovery
import P012WholeOriginal

/-! Smoothness is recovered in the SAME original adjoint geometry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace P026TruthAudit
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

theorem originalAdjoint_section_contMDiffAt_of_end
    (T : ASDAdjoint.Section E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model →L[ℝ] SU2Model)) ∞
      (fun p => (⟨p, (AdjointFiber.toEnd _ (T p)).restrictScalars ℝ⟩ :
        TotalSpace (SU2Model →L[ℝ] SU2Model) (fun p => E.Fiber p →L[ℝ] E.Fiber p))) q →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, AdjointModel)) ∞
      (fun p => (⟨p, T p⟩ : TotalSpace AdjointModel (ASDAdjoint.Fiber E))) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hT
  apply contMDiffAt_section_of_injective_bundle_map
    (fun p => AdjointFiber.realEndInclusion (E.Fiber p)) J.inclusion_smooth T q hT
  intro a b hab
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L : E.Fiber q →L[ℝ] E.Fiber q => L v) hab

theorem originalAdjoint_section_smooth_of_end
    (T : ASDAdjoint.Section E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model →L[ℝ] SU2Model)) ∞
      (fun p => (⟨p, (AdjointFiber.toEnd _ (T p)).restrictScalars ℝ⟩ :
        TotalSpace (SU2Model →L[ℝ] SU2Model) (fun p => E.Fiber p →L[ℝ] E.Fiber p))) →
    ASDAdjoint.SmoothSection E J T := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hT q
  exact originalAdjoint_section_contMDiffAt_of_end E J T q hT.contMDiffAt

end P026TruthAudit
