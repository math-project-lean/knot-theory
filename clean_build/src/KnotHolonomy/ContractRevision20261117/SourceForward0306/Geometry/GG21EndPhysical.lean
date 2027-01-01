import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndAlong
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndPhysical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeEndFrameRegularity NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeCovariantCalculus NativeCurvatureUniqueness PositiveWeightSupply
open GG13EndFrameTests GG13AdjointCartan GG21EndAdjoint GG21EndAlong
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Same original native adjoint connection along the actual end curve:
the original coefficient derivative plus its actual boundary commutator. -/
theorem originalEndAdjoint_along_curve (hS : S.GeometryConditions) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (gamma : ℝ → ASDGeometry.Complement S.completion) (t : ℝ)
    (hq : (gamma t).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (gamma t).val) (v : SU2Model) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma t →
    let X := mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1
    let Bx := (S.boundary side).val (endBoundary S.completion side anchor (gamma t))
      (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) (gamma t) X)
    nativeEndAdjointValue S.bundle side (gamma t) (S.nativeAdjoint.val T (gamma t) X) v =
      deriv (fun s => nativeEndAdjointColumn S.bundle side T v (gamma s)) t +
        WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          Bx i j * nativeEndAdjointValue S.bundle side (gamma t) (T (gamma t)) v j) -
        nativeEndAdjointValue S.bundle side (gamma t) (T (gamma t))
          (WithLp.toLp 2 (fun i => ∑ j : Fin 2, Bx i j * v j)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hg
  dsimp only
  rw [originalEndColumn_curve_deriv S side T hT v gamma t hq hg]
  exact originalEndAdjointConnection_column S hS side anchor T hT (gamma t) hq ht _ v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndPhysical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndPhysical.originalEndAdjoint_along_curve
