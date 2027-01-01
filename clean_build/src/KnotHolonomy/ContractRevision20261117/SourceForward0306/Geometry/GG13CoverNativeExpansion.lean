import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNativeBase
import KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields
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
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The literal original chart differential provides every coefficient in the
fixed chart frame. The same chart is held fixed as the base point varies. -/
theorem fixedChart_tangent_expansion (q x : ASDGeometry.Complement S.completion)
    (hx : by
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      exact x ∈ (extChartAt (𝓡 4) q).source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ v : TangentSpace (𝓡 4) x,
      v = ∑ i : Fin 4, (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 4) q x)
        (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) q) x v)) i •
        nativeFixedChartField q i x := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro v
  let L := mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) q) x
  let E := NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 4) q x)
  have hi : L.IsInvertible := isInvertible_mfderiv_extChartAt hx
  have hb (i : Fin 4) : E (L (nativeFixedChartField q i x)) =
      (EuclideanSpace.basisFun (Fin 4) ℝ) i := by
    have h := nativeFixedChartField_coordinates q (extChartAt (𝓡 4) q x)
      ((extChartAt (𝓡 4) q).map_source hx) i
    have he : (extChartAt (𝓡 4) q).symm (extChartAt (𝓡 4) q x) = x :=
      (extChartAt (𝓡 4) q).left_inv hx
    change NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (extChartAt (𝓡 4) q ((extChartAt (𝓡 4) q).symm (extChartAt (𝓡 4) q x)))
      (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) q)
        ((extChartAt (𝓡 4) q).symm (extChartAt (𝓡 4) q x))
        (nativeFixedChartField q i ((extChartAt (𝓡 4) q).symm (extChartAt (𝓡 4) q x)))) = _ at h
    rw [he] at h
    exact h
  apply hi.bijective.1
  apply E.injective
  simp only [map_sum,map_smul,hb]
  exact ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr (E (L v))).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.fixedChart_tangent_expansion
