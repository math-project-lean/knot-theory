import Retained981Regular
noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry981
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG06 GG13
open GG06.Reentry981
/-- The original codimension-two normal axis has dense complement. -/
theorem retained950_normal_complement_dense : Dense {z : Model 4 | normalProjection z ≠ 0} := by
  let L : Submodule ℝ (Model 4) := LinearMap.ker normalProjection.toLinearMap
  have hproper : L ≠ ⊤ := by
    intro htop
    have he : normalProjection (EuclideanSpace.basisFun (Fin 4) ℝ 2) = 0 := by
      change EuclideanSpace.basisFun (Fin 4) ℝ 2 ∈ L
      rw [htop]
      trivial
    have h0 := congrArg (fun v : Model 2 => v 0) he
    norm_num [normalProjection_coordinates, EuclideanSpace.basisFun_apply] at h0
  have hinterior : interior (L : Set (Model 4)) = ∅ := by
    let : NeBot (𝓝[{x : ℝ | IsUnit x}] 0) := by
      have hset : {x : ℝ | IsUnit x} = ({0} : Set ℝ)ᶜ := by
        ext x
        simp
      rw [hset]
      exact (inferInstance : NeBot (𝓝[≠] (0 : ℝ)))
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hproper (L.eq_top_of_nonempty_interior' ⟨z,hz⟩)
  exact (interior_eq_empty_iff_dense_compl.mp hinterior)

#print axioms retained950_normal_complement_dense
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry981
