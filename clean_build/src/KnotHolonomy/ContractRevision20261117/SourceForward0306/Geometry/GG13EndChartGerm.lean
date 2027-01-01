import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChartConnection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChartGerm
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry NativeCurvatureUniqueness PositiveWeightSupply NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeEndChart
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FixedChartDifferential
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChartConnection
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalCalculus
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixCurvature
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem nativeEndCoefficient_at_center (side : Bool)
    (q : ASDGeometry.Complement S.completion) (s : OriginalSection S.bundle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    nativeEndCoefficient S side q s ((extChartAt (𝓡 4) q) q) =
      ASDReference.endCoefficient S.bundle side q (s q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  change ASDReference.endCoefficient S.bundle side
      ((extChartAt (𝓡 4) q).symm ((extChartAt (𝓡 4) q) q))
      (s ((extChartAt (𝓡 4) q).symm ((extChartAt (𝓡 4) q) q))) = _
  rw [(extChartAt (𝓡 4) q).left_inv (mem_extChartAt_source q)]

/-- This neighborhood equality is the actual native covariant derivative,
not a pointwise equation that has silently been differentiated. -/
theorem original_native_end_field_germ (hS : S.GeometryConditions) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) (ht : 1 < actualAttachedTime d q.val)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s)
    (X : Fin 4 → ASDConfiguration.VectorField (G := S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (hGerm : ∀ᶠ x in 𝓝 q, ∀ i, X i x = nativeFixedChartField q i x) (i : Fin 4),
      nativeEndCoefficient S side q (fun x => S.reference.val.val s x (X i x)) =ᶠ[
        𝓝 ((extChartAt (𝓡 4) q) q)]
        actualFundamentalDirection (representedForm (nativeEndForm S side anchor q))
          (nativeEndCoefficient S side q s) ((EuclideanSpace.basisFun (Fin 4) ℝ) i) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hGerm i
  let z0 := (extChartAt (𝓡 4) q) q
  have hz0 : z0 ∈ (extChartAt (𝓡 4) q).target :=
    (extChartAt (𝓡 4) q).map_source (mem_extChartAt_source q)
  have hInv : (extChartAt (𝓡 4) q).symm z0 = q :=
    (extChartAt (𝓡 4) q).left_inv (mem_extChartAt_source q)
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) q z0 hz0).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz0)
  have hlim : Tendsto (extChartAt (𝓡 4) q).symm (𝓝 z0) (𝓝 q) := by
    simpa only [hInv] using hi.continuousAt.tendsto
  have hU : z0 ∈ nativeEndChartDomain S side q := by
    refine ⟨hz0, ?_⟩
    change (extChartAt (𝓡 4) q).symm z0 ∈ physicalEndOpen S.completion side
    rw [hInv]
    exact hq
  have htime : ∀ᶠ x : ASDGeometry.Complement S.completion in 𝓝 q,
      1 < actualAttachedTime d x.val :=
    ((actualAttachedTime_continuous d).continuousAt.comp
      continuous_subtype_val.continuousAt).eventually (Ioi_mem_nhds ht)
  filter_upwards [(nativeEndChartDomain_open S side q).mem_nhds hU,
    hlim.eventually hGerm,hlim.eventually htime] with z hz hX hzt
  change ASDReference.endCoefficient S.bundle side ((extChartAt (𝓡 4) q).symm z)
      (S.reference.val.val s ((extChartAt (𝓡 4) q).symm z)
        (X i ((extChartAt (𝓡 4) q).symm z))) = _
  rw [hX i]
  exact original_native_end_fixed_action S hS side anchor q s hs z hz hzt i

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChartGerm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChartGerm.nativeEndCoefficient_at_center
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChartGerm.original_native_end_field_germ
