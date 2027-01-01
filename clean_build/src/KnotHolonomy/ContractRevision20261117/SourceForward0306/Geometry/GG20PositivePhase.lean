import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20PrimitiveKernel
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open DifferentialGeometry.Topology

def positiveCirclePhase (a : Circle) : C(Circle,Circle) := ⟨fun z => a*z,continuous_const.mul continuous_id⟩

def positiveCirclePhaseHomotopy (a : Circle) :
    (ContinuousMap.id Circle).Homotopy (positiveCirclePhase a) := by
  let p : Path (1:Circle) a := (PathConnectedSpace.joined 1 a).somePath
  exact {
    toFun := fun tz => p tz.1 * tz.2
    continuous_toFun := (p.continuous.comp continuous_fst).mul continuous_snd
    map_zero_left := fun z => by simp
    map_one_left := fun z => by simp [positiveCirclePhase] }

theorem positiveCirclePhase_homology (a : Circle) :
    integralSingularHomologyMap 1 (positiveCirclePhase a) = LinearMap.id := by
  have h := integralSingularHomologyMap_homotopic 1 ⟨positiveCirclePhaseHomotopy a⟩
  rw [integralSingularHomologyMap_id] at h
  exact h.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.positiveCirclePhase_homology
