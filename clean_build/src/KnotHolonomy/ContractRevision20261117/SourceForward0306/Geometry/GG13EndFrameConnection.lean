import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndFrameTests
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndFrameConnection
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndFrameRegularity NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeCurvatureUniqueness PositiveWeightSupply
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReference
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndFrameTests
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- A section with actual constant original end coefficient has the exact
original pulled boundary covariant derivative. No parallel frame is assumed. -/
theorem original_end_constantGerm_connection
    (hS : S.GeometryConditions) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s)
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1<actualAttachedTime d q.val) (v : SU2Model)
    (hgerm : ∀ᶠ x in 𝓝 q, ASDReference.endCoefficient S.bundle side x (s x)=v) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := originalSmoothBundle S.bundle
    ∀ X : TangentSpace (𝓡 4) q,
      ASDReference.endCoefficient S.bundle side q (S.reference.val.val s q X)=
        WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          (actualEndBoundaryLie S side anchor q X).val i j * v j) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := originalSmoothBundle S.bundle
  intro X
  have hv : ASDReference.endCoefficient S.bundle side q (s q)=v := hgerm.self_of_nhds
  have hd : mvfderiv (𝓡 4)
      (fun x => ASDReference.endCoefficient S.bundle side x (s x)) q X=0 := by
    have he : mvfderiv (𝓡 4)
        (fun x => ASDReference.endCoefficient S.bundle side x (s x)) q=
        mvfderiv (𝓡 4) (fun _ : ASDGeometry.Complement S.completion => v) q := by
      have heq : (fun x => ASDReference.endCoefficient S.bundle side x (s x)) =ᶠ[𝓝 q]
          (fun _ => v) := hgerm
      unfold mvfderiv
      rw [heq.mfderiv_eq,heq.eq_of_nhds]
      ext w
      rfl
    rw [he,mvfderiv_const]
    rfl
  have h := originalEndReference_physical S.bundle S.boundary S.reference hS.ends
    side anchor s hs q hq ht X
  rw [hd,zero_add,hv] at h
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndFrameConnection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndFrameConnection.original_end_constantGerm_connection
