import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLiftFrames
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
abbrev FrameIndex := Fin (Module.finrank ℝ SU2Model)
def frameBasis := (stdOrthonormalBasis ℝ SU2Model).toBasis

def frameColumnsLinear (c : FrameIndex → SU2Model) : SU2Model →ₗ[ℝ] SU2Model where
  toFun v := ∑ i, frameBasis.repr v i • c i
  map_add' v w := by simp [map_add,add_smul,Finset.sum_add_distrib]
  map_smul' a v := by simp [map_smul,smul_smul,Finset.smul_sum]

def frameColumns (c : FrameIndex → SU2Model) : SU2Model →L[ℝ] SU2Model :=
  (frameColumnsLinear c).toContinuousLinearMap

def frameColumnsMap : (FrameIndex → SU2Model) →L[ℝ] (SU2Model →L[ℝ] SU2Model) :=
  LinearMap.toContinuousLinearMap {
    toFun := frameColumns
    map_add' := by
      intro c d
      apply ContinuousLinearMap.ext
      intro v
      change (∑ i, frameBasis.repr v i • (c i+d i)) =
        (∑ i, frameBasis.repr v i • c i)+(∑ i, frameBasis.repr v i • d i)
      simp [smul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro a c
      apply ContinuousLinearMap.ext
      intro v
      change (∑ i, frameBasis.repr v i • (a • c i)) = a • (∑ i, frameBasis.repr v i • c i)
      simp [Finset.smul_sum,smul_smul,mul_comm] }

theorem frameColumns_apply (c : FrameIndex → SU2Model) (v : SU2Model) :
    frameColumns c v = ∑ i, frameBasis.repr v i • c i := rfl

theorem frameColumns_basis : frameColumns (fun i => frameBasis i) = ContinuousLinearMap.id ℝ SU2Model := by
  apply ContinuousLinearMap.ext
  intro v
  exact frameBasis.sum_repr v

theorem frameColumns_map (A : SU2Model →L[ℝ] SU2Model) (c : FrameIndex → SU2Model) :
    A.comp (frameColumns c) = frameColumns (fun i => A (c i)) := by
  apply ContinuousLinearMap.ext
  intro v
  simp [frameColumns_apply,map_sum,map_smul]

theorem frameColumns_smoothAt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (c : P → FrameIndex → SU2Model) (x : P)
    (hc : ∀ i, ContDiffAt ℝ ∞ (fun y => c y i) x) :
    ContDiffAt ℝ ∞ (fun y => frameColumns (c y)) x := by
  exact frameColumnsMap.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr hc)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift.frameColumns_basis
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift.frameColumns_map
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift.frameColumns_smoothAt
