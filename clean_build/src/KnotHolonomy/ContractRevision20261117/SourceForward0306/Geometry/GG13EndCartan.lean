import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChartGerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointAlgebra
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeFundamentalFlatness
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndCartan
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry NativeCurvatureUniqueness NativeEndFrameRegularity PositiveWeightSupply NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeEndChart
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FixedChartDifferential
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChartConnection
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChartGerm
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalCalculus
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixCurvature
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeFundamentalFlatness
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem original_native_end_second_action (hS : S.GeometryConditions) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) (ht : 1 < actualAttachedTime d q.val)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s)
    (X : Fin 4 → ASDConfiguration.VectorField (G := S.completion))
    (hX : ∀ i, ASDConfiguration.SmoothVectorField (X i)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (hGerm : ∀ᶠ x in 𝓝 q, ∀ i, X i x = nativeFixedChartField q i x) (i j : Fin 4),
      ASDReference.endCoefficient S.bundle side q
        (S.reference.val.val (fun x => S.reference.val.val s x (X j x)) q (X i q)) =
      actualFundamentalDirection (representedForm (nativeEndForm S side anchor q))
        (actualFundamentalDirection (representedForm (nativeEndForm S side anchor q))
          (nativeEndCoefficient S side q s) ((EuclideanSpace.basisFun (Fin 4) ℝ) j))
        ((EuclideanSpace.basisFun (Fin 4) ℝ) i) ((extChartAt (𝓡 4) q) q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hGerm i j
  let Asj : OriginalSection S.bundle := fun x => S.reference.val.val s x (X j x)
  have hAsj : SmoothOriginalSection S.bundle Asj :=
    actualOriginal_contraction_smooth S s hs (X j) (hX j)
  have ho := (original_native_end_field_germ S hS side anchor q hq ht Asj hAsj X hGerm i).self_of_nhds
  rw [nativeEndCoefficient_at_center S side q _] at ho
  have hi := original_native_end_field_germ S hS side anchor q hq ht s hs X hGerm j
  change ASDReference.endCoefficient S.bundle side q
      (S.reference.val.val Asj q (X i q)) =
    fderiv ℝ (nativeEndCoefficient S side q Asj) ((extChartAt (𝓡 4) q) q)
      ((EuclideanSpace.basisFun (Fin 4) ℝ) i) +
    (representedForm (nativeEndForm S side anchor q) ((extChartAt (𝓡 4) q) q)
      ((EuclideanSpace.basisFun (Fin 4) ℝ) i))
      (nativeEndCoefficient S side q Asj ((extChartAt (𝓡 4) q) q)) at ho
  rw [hi.fderiv_eq, hi.self_of_nhds] at ho
  exact ho

#check KnotHolonomy.ContractRevision20261020.NativeEndFrameRegularity.endCoefficientLinear
#check KnotHolonomy.ContractRevision20261020.NativeEndFrameRegularity.endCoefficient_injective

/-- Original hS.ends and original hAb produce actual native fundamental
Cartan zero. No flatness, chosen frame or curvature identity is a premise. -/
theorem original_native_end_Cartan_zero (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) (ht : 1 < actualAttachedTime d q.val)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s)
    (X : Fin 4 → ASDConfiguration.VectorField (G := S.completion))
    (hX : ∀ i, ASDConfiguration.SmoothVectorField (X i)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (hGerm : ∀ᶠ x in 𝓝 q, ∀ i, X i x = nativeFixedChartField q i x) (i j : Fin 4),
      actualFundamentalCartan S (X i) (X j) s q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hGerm i j
  have hb := NativeGlobalChartFields.globalFixedChartFields_bracket_zero q X hGerm i j
  have hz0 : (extChartAt (𝓡 4) q) q ∈ nativeEndChartDomain S side q := by
    refine ⟨(extChartAt (𝓡 4) q).map_source (mem_extChartAt_source q), ?_⟩
    change (extChartAt (𝓡 4) q).symm ((extChartAt (𝓡 4) q) q) ∈ physicalEndOpen S.completion side
    rw [(extChartAt (𝓡 4) q).left_inv (mem_extChartAt_source q)]
    exact hq
  apply endCoefficient_injective S.bundle side q hq
  rw [← endCoefficientLinear_apply S.bundle side q (hq := hq),
    ← endCoefficientLinear_apply S.bundle side q (hq := hq)]
  unfold actualFundamentalCartan
  rw [map_sub, map_sub, map_zero]
  have hb0 : S.reference.val.val s q
      (_root_.VectorField.mlieBracket (𝓡 4) (X i) (X j) q) = 0 := by
    rw [hb, map_zero]
  rw [hb0, map_zero, sub_zero]
  rw [endCoefficientLinear_apply S.bundle side q (hq := hq),
    endCoefficientLinear_apply S.bundle side q (hq := hq)]
  rw [original_native_end_second_action S hS side anchor q hq ht s hs X hX hGerm i j,
    original_native_end_second_action S hS side anchor q hq ht s hs X hX hGerm j i]
  exact original_native_fundamental_commutator_zero S hAb side anchor q
    (nativeEndCoefficient S side q s) (nativeEndCoefficient_smooth S side q s hs)
    ((extChartAt (𝓡 4) q) q) hz0
    ((EuclideanSpace.basisFun (Fin 4) ℝ) i) ((EuclideanSpace.basisFun (Fin 4) ℝ) j)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndCartan
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndCartan.original_native_end_second_action
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndCartan.original_native_end_Cartan_zero
