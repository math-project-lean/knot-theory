import P026IncomingGlobalParallel

/-! The original end connection only reads the actual boundary point and
the differential of that boundary projection. Thus a true change of end
time preserves its coefficient along a map. The incoming application uses
the literal P012 boundary gauge at one retained reference time. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalEndBoundaryCompare
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open NativeProductEndAdjointFrame
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapEndFrame
open KnotHolonomy.Dots.Development.ImmersedCobordism
open P026Ordinary

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (boundary : ASDReference.BoundaryConnections (K:=K)) (side : Bool)
  (anchor : physicalEndOpen G side)

theorem coefficient_along_eq (P Q : Model 4→Complement G) (z : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    MDifferentiableAt (𝓡 4) (𝓡 4) P z →
    MDifferentiableAt (𝓡 4) (𝓡 4) Q z →
    MDifferentiableAt (𝓡 4) (𝓡 3) (endBoundary G side anchor) (P z) →
    MDifferentiableAt (𝓡 4) (𝓡 3) (endBoundary G side anchor) (Q z) →
    (endBoundary G side anchor ∘ P =ᶠ[𝓝 z] endBoundary G side anchor ∘ Q) →
    ∀v : Model 4,
      actualEndBoundaryCoefficient (G:=G) boundary side anchor (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z v)=
      actualEndBoundaryCoefficient (G:=G) boundary side anchor (Q z)
        (mfderiv (𝓡 4) (𝓡 4) Q z v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hP hQ hBP hBQ he v
  have hval : endBoundary G side anchor (P z)=endBoundary G side anchor (Q z) :=
    he.self_of_nhds
  have hdp := (hBP.hasMFDerivAt.comp z hP.hasMFDerivAt).mfderiv
  have hdq := (hBQ.hasMFDerivAt.comp z hQ.hasMFDerivAt).mfderiv
  have hd := he.mfderiv_eq (I:=𝓡 4) (I':=𝓡 3)
  have hpush :
      mfderiv (𝓡 4) (𝓡 3) (endBoundary G side anchor) (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z v)=
      mfderiv (𝓡 4) (𝓡 3) (endBoundary G side anchor) (Q z)
        (mfderiv (𝓡 4) (𝓡 4) Q z v) :=
    congrArg (fun L : Model 4→L[ℝ]Model 3=>L v) (hdp.symm.trans (hd.trans hdq))
  unfold actualEndBoundaryCoefficient
  congr 1
  apply Subtype.ext
  change (boundary side).val (endBoundary G side anchor (P z))
    (mfderiv (𝓡 4) (𝓡 3) (endBoundary G side anchor) (P z)
      (mfderiv (𝓡 4) (𝓡 4) P z v))=
    (boundary side).val (endBoundary G side anchor (Q z))
    (mfderiv (𝓡 4) (𝓡 3) (endBoundary G side anchor) (Q z)
      (mfderiv (𝓡 4) (𝓡 4) Q z v))
  rw [hval]
  exact congrArg (fun w : Model 3=>(boundary side).val (endBoundary G side anchor (Q z)) w) hpush

#print axioms coefficient_along_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalEndBoundaryCompare
