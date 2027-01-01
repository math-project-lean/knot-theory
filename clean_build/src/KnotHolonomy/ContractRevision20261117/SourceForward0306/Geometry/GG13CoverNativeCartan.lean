import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNativeGerm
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

/-- Exact selected-cover/native-Cartan identification on the original off-axis
chart. Every regularity and coordinate-gradient ingredient is produced above;
no flatness, completed frame, or curvature equality is a new input. -/
theorem actual_cover_curvature_native_Cartan (hS : S.GeometryConditions)
    (p : Completion.Surface d) (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (X : Fin 4 → ASDConfiguration.VectorField (G := S.completion))
    (hX : ∀ i, ASDConfiguration.SmoothVectorField (X i))
    (hGerm : by
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      exact ∀ᶠ q in 𝓝 (coverPoint nu (S.atlas.charts p).chart z), ∀ i,
        X i q = nativeFixedChartField (coverPoint nu (S.atlas.charts p).chart z) i q)
    (v w : Model 4) :
    actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) z.val v w
      (localLift S.bundle (S.atlas.charts p) T z.val) =
      ∑ k : Fin 4, ∑ i : Fin 4,
        (gradientCoefficient (coverCoordinates S p (coverPoint nu (S.atlas.charts p).chart z)) v k z.val *
         gradientCoefficient (coverCoordinates S p (coverPoint nu (S.atlas.charts p).chart z)) w i z.val) •
        (S.atlas.charts p).fiberIsometry z
          (actualAdjointCartan S (X k) (X i) T (coverPoint nu (S.atlas.charts p).chart z)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let C := S.atlas.charts p
  let q := coverPoint nu C.chart z
  let B := actualReferenceCoverCoefficients S hS p
  let Ti (i : Fin 4) : Section S.bundle := fun r => S.nativeAdjoint.val T r (X i r)
  have hTi (i : Fin 4) : SmoothSection S.bundle S.adjoint (Ti i) :=
    actualAdjoint_contraction_smooth S T hT (X i) (hX i)
  let f := localLift S.bundle C T
  let g (i : Fin 4) := localLift S.bundle C (Ti i)
  let y := coverCoordinates S p q
  let U := coverCoordinateDomain S p q
  let a (i : Fin 4) := gradientCoefficient y v i z.val
  let b (i : Fin 4) := gradientCoefficient y w i z.val
  let Z (k i : Fin 4) := localLift S.bundle C
    (fun r => S.nativeAdjoint.val (Ti i) r (X k r)) z.val
  have hg (i : Fin 4) : DifferentiableAt ℝ (g i) z.val :=
    (actual_localLift_smoothAt S p (Ti i) (hTi i) z).differentiableAt (by simp)
  have hgrad := actualCoverCurvature_of_gradient_relation B f g y U
    (coverCoordinateDomain_open S p q)
    (actualCoverCoefficients_contDiffOn_coordinates S hS p q)
    (actualLocalLift_contDiffOn_coordinates S p q T hT)
    (coverCoordinates_contDiffOn S p q) z.val (coverCoordinateDomain_center S p z) hg
    (fun ξ => actual_cover_gradient_germ S hS p T hT z X hGerm ξ) v w
  have hXq : ∀ i, X i q = nativeFixedChartField q i q := hGerm.self_of_nhds
  have hD (i : Fin 4) (ξ : Model 4) : actualCoverDirection B (g i) ξ z.val =
      ∑ k : Fin 4, gradientCoefficient y ξ k z.val • Z k i :=
    actual_cover_coordinate_sum S hS p (Ti i) (hTi i) q X z
      (mem_extChartAt_source q) hXq ξ
  have hlocal (T0 : Section S.bundle) : localLift S.bundle C T0 z.val = C.fiberIsometry z (T0 q) := by
    simp only [C,q,localLift,dif_pos z.property]
  have hZ (k i : Fin 4) : Z k i-Z i k =
      C.fiberIsometry z (actualAdjointCartan S (X k) (X i) T q) := by
    have hb := globalFixedChartFields_bracket_zero q X hGerm k i
    simp only [Z,hlocal,actualAdjointCartan,hb,map_zero,sub_zero,map_sub,Ti]
  calc
    actualCoverCurvatureOperator B z.val v w (f z.val) =
        ∑ i : Fin 4, (b i • (∑ k : Fin 4, a k • Z k i) -
          a i • (∑ k : Fin 4, b k • Z k i)) := by
      rw [hgrad]
      apply Finset.sum_congr rfl
      intro i _
      rw [hD i v,hD i w]
    _ = ∑ k : Fin 4, ∑ i : Fin 4, (a k*b i) • (Z k i-Z i k) :=
      KnotHolonomy.ContractRevision20261020.NativeTwoSlotAlgebra.sum_antisymmetric_reindex
        (W := AdjointModel) a b Z
    _ = _ := by simp only [hZ,a,b,y,C,q]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.actual_cover_curvature_native_Cartan
