import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNativeCartan
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- An internal consumer: actual fundamental Cartan vanishing is supplied by
 the original physical end proof, not asserted as a new SOURCE hypothesis. -/
theorem actualAdjointCartan_zero_of_fundamental
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (X Y : ASDConfiguration.VectorField (G := S.completion))
    (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
    (q : ASDGeometry.Complement S.completion)
    (hzero : ∀ s : OriginalSection S.bundle, SmoothOriginalSection S.bundle s →
      actualFundamentalCartan S X Y s q = 0) :
    actualAdjointCartan S X Y T q = 0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨s,hs,hsv⟩ :=
    KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness.smoothOriginalSection_value_exists S.bundle q v
  have hc := actualAdjointCartan_commutator S T hT X Y hX hY s hs q
  rw [hzero _ (actualAdjoint_action_smooth S T hT s hs),hzero s hs,map_zero,sub_zero,hsv] at hc
  exact hc

/-- Produces genuine smooth global adjoint sections with prescribed cover value. -/
theorem actual_localLift_value_exists (p : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) (A : AdjointModel) :
    ∃ T : Section S.bundle, SmoothSection S.bundle S.adjoint T ∧
      localLift S.bundle (S.atlas.charts p) T z.val = A := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨T,hT,hval⟩ :=
    KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness.smoothSection_value_exists
      (𝓡 4) AdjointModel (Fiber S.bundle) (coverPoint nu (S.atlas.charts p).chart z)
      (((S.atlas.charts p).fiberIsometry z).symm A)
  refine ⟨T,hT,?_⟩
  simp only [localLift,dif_pos z.property,hval,LinearIsometryEquiv.apply_symm_apply]

/-- Exact fixed-chart consumer for the forthcoming original physical flatness
 supplier. The only remaining input here is that supplier, not geometry credit. -/
theorem actual_cover_operator_zero_of_fundamental
    (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (X : Fin 4 → ASDConfiguration.VectorField (G := S.completion))
    (hX : ∀ i, ASDConfiguration.SmoothVectorField (X i))
    (hGerm : by
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      exact ∀ᶠ q in 𝓝 (coverPoint nu (S.atlas.charts p).chart z), ∀ i,
        X i q = nativeFixedChartField (coverPoint nu (S.atlas.charts p).chart z) i q)
    (hzero : ∀ i j (s : OriginalSection S.bundle), SmoothOriginalSection S.bundle s →
      actualFundamentalCartan S (X i) (X j) s (coverPoint nu (S.atlas.charts p).chart z) = 0)
    (v w : Model 4) :
    actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) z.val v w = 0 := by
  apply ContinuousLinearMap.ext
  intro A
  obtain ⟨T,hT,hval⟩ := actual_localLift_value_exists S p z A
  have hc := actual_cover_curvature_native_Cartan S hS p T hT z X hX hGerm v w
  rw [hval] at hc
  have hz (i j : Fin 4) : actualAdjointCartan S (X i) (X j) T
      (coverPoint nu (S.atlas.charts p).chart z) = 0 :=
    actualAdjointCartan_zero_of_fundamental S T hT (X i) (X j) (hX i) (hX j) _ (hzero i j)
  simpa only [hz,map_zero,smul_zero,Finset.sum_const_zero,ContinuousLinearMap.zero_apply] using hc

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.actualAdjointCartan_zero_of_fundamental
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.actual_localLift_value_exists
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.actual_cover_operator_zero_of_fundamental
