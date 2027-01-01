import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19SphereVanishing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open DifferentialGeometry.Topology

def actualTubeHomologyEquiv (K : Representative) (anchor : Circle) (D : GG18Data K anchor) (n : ℕ) :
    integralSingularHomology n (TubeOpen K) ≃ₗ[ℤ] integralSingularHomology n Circle := by
  let p := integralSingularHomologyMap n (tubeProjection K)
  let i := integralSingularHomologyMap n (tubeCore K)
  have hpi : p.comp i = LinearMap.id := by
    rw [← integralSingularHomologyMap_comp]
    have he : (tubeProjection K).comp (tubeCore K) = ContinuousMap.id Circle := by
      apply ContinuousMap.ext
      intro s
      exact D.tube_projection_section s
    rw [he,integralSingularHomologyMap_id]
  have hip : i.comp p = LinearMap.id := by
    have hh := integralSingularHomologyMap_homotopic n ⟨D.tube_homotopy⟩
    rw [integralSingularHomologyMap_id,integralSingularHomologyMap_comp] at hh
    exact hh.symm
  exact { toLinearMap := p
          invFun := i
          left_inv := fun x => congrArg (fun L => L x) hip
          right_inv := fun x => congrArg (fun L => L x) hpi }

theorem actualTube_H2_subsingleton (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    Subsingleton (integralSingularHomology 2 (TubeOpen K)) := by
  letI := originalCircle_H2_subsingleton
  exact ⟨fun x y => (actualTubeHomologyEquiv K anchor D 2).injective (Subsingleton.elim _ _)⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actualTubeHomologyEquiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actualTube_H2_subsingleton
