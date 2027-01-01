import P031CT03IntegralPieceGeometry
import P031CT03DoubleHomology

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GP031045V2 CT01CurrentActualAmbientOpenCover
namespace P031CT03Pieces

/-- The original integral augmentation gives one generator in degree zero. -/
def connectedZH0Equiv (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    integralSingularHomology 0 X ≃ₗ[ℤ] ℤ :=
  integralSingularHomologyZeroEquiv

private def ballH0Equiv :
    integralSingularHomology 0 (Metric.ball (0 : E4) 1) ≃ₗ[ℤ] ℤ := by
  letI : ContractibleSpace (Metric.ball (0 : E4) 1) :=
    Metric.contractibleSpace_ball (show (0 : ℝ) < 1 by norm_num)
  exact connectedZH0Equiv _

private theorem sphereConnected : PathConnectedSpace UnitS3 := by
  exact unitSphere_pathConnected_of_finrank (E := E4) (by simp [E4])

private def sphereH0Equiv : integralSingularHomology 0 UnitS3 ≃ₗ[ℤ] ℤ := by
  letI := sphereConnected
  exact connectedZH0Equiv _

private def sphereH3Equiv : integralSingularHomology 3 UnitS3 ≃ₗ[ℤ] ℤ :=
  integralSphereTopHomologyEquiv 2 E4 (by simp [E4])

/-- The sphere calculation is the fixed original integral sphere theorem. -/
theorem sphereZHfinite (m : ℕ) : Module.Finite ℤ (integralSingularHomology m UnitS3) := by
  by_cases h0 : m = 0
  · subst m
    exact Module.Finite.of_surjective sphereH0Equiv.symm.toLinearMap sphereH0Equiv.symm.surjective
  by_cases h3 : m = 3
  · subst m
    exact Module.Finite.of_surjective sphereH3Equiv.symm.toLinearMap sphereH3Equiv.symm.surjective
  letI : Subsingleton (integralSingularHomology m UnitS3) :=
    integralSphereHomology_subsingleton 3 m E4 (by simp [E4]) h0 h3
  infer_instance

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

/-- Integral H0 basis of the actual two cap-open components. -/
def capsZH0basis :
    letI := actualAmbientTopology x d G
    Module.Basis Bool ℤ (integralSingularHomology 0 (ambientCapsOpen x d G)) := by
  letI := actualAmbientTopology x d G
  exact (doubleZHbasis _ 0 ballH0Equiv).map (capsZHiso x d G 0).symm.toLinearEquiv

/-- Integral H0 basis of the original two seam components. -/
def overlapZH0basis :
    letI := actualAmbientTopology x d G
    Module.Basis Bool ℤ (integralSingularHomology 0
      ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G)) := by
  letI := actualAmbientTopology x d G
  exact (doubleZHbasis _ 0 sphereH0Equiv).map (overlapZHiso x d G 0).toLinearEquiv

/-- Integral H3 basis of the original two seam spheres. -/
def overlapZH3basis :
    letI := actualAmbientTopology x d G
    Module.Basis Bool ℤ (integralSingularHomology 3
      ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G)) := by
  letI := actualAmbientTopology x d G
  exact (doubleZHbasis _ 3 sphereH3Equiv).map (overlapZHiso x d G 3).toLinearEquiv

theorem capsZHfinite (m : ℕ) :
    letI := actualAmbientTopology x d G
    Module.Finite ℤ (integralSingularHomology m (ambientCapsOpen x d G)) := by
  letI := actualAmbientTopology x d G
  by_cases h : m = 0
  · subst m
    exact Module.Finite.of_basis (capsZH0basis x d G)
  letI : Subsingleton (integralSingularHomology m (ambientCapsOpen x d G)) :=
    ModuleCat.subsingleton_of_isZero
      (CT01ActualIntegralWToClosedH2.actual_CT01_ambient_caps_positive_integral_zero x d G m
        (Nat.pos_of_ne_zero h))
  infer_instance

theorem overlapZHfinite (m : ℕ) :
    letI := actualAmbientTopology x d G
    Module.Finite ℤ (integralSingularHomology m
      ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G)) := by
  letI := actualAmbientTopology x d G
  letI := sphereZHfinite m
  letI := doubleZHfinite UnitS3 m
  let e := (overlapZHiso x d G m).toLinearEquiv
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

#print axioms capsZH0basis
#print axioms overlapZH3basis
#print axioms overlapZHfinite
end P031CT03Pieces
end KnotHolonomy.ContractRevision20261117.SourceForward0306
