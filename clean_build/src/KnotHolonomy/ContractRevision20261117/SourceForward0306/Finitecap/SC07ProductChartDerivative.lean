import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07NativeRawPrism
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeLocalD
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open SC01
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)
local notation "Rt" => 𝓘(ℝ,ℝ)
local notation "Re" => 𝓘(ℝ,E)

theorem timeChart_target (p : M) :
    (extChartAt (I.prod Rt) (p,(0 : ℝ))).target =
      (extChartAt I p).target ×ˢ (univ : Set ℝ) := by
  rw [extChartAt_prod]
  have he : (extChartAt Rt (0:ℝ)).target = univ := by simp [extChartAt]
  change (extChartAt I p).target ×ˢ (extChartAt Rt (0:ℝ)).target = _
  rw [he]

theorem timeChart_inv_value (p : M) (z : E × ℝ) :
    (extChartAt (I.prod Rt) (p,(0 : ℝ))).symm z = ((extChartAt I p).symm z.1,z.2) := by
  rw [extChartAt_prod]
  rfl

theorem timeChart_inv_derivative [IsManifold I 1 M] (p : M) (z : E) (t : ℝ)
    (hz : z ∈ (extChartAt I p).target) :
    (mfderivWithin 𝓘(ℝ,E × ℝ) (I.prod Rt)
      (extChartAt (I.prod Rt) (p,(0:ℝ))).symm (range (I.prod Rt)) (z,t) :
      E × ℝ →L[ℝ] E × ℝ) =
    (mfderivWithin Re I (extChartAt I p).symm (range I) z).prodMap
      (ContinuousLinearMap.id ℝ ℝ) := by
  let e := extChartAt I p
  have hbase : MDifferentiableWithinAt Re I e.symm (range I) z :=
    mdifferentiableWithinAt_extChartAt_symm hz
  have hreal : MDifferentiableWithinAt Rt Rt (id : ℝ → ℝ) univ t :=
    (mdifferentiableAt_id (I := Rt)).mdifferentiableWithinAt
  have hu : UniqueMDiffWithinAt Re (range I) z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (I.uniqueDiffOn z (extChartAt_target_subset_range p hz))
  have hv : UniqueMDiffWithinAt Rt (univ : Set ℝ) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr uniqueDiffWithinAt_univ
  have hh := mfderivWithin_prodMap (p := (z,t)) hbase hreal hu hv
  rw [mfderivWithin_univ,mfderiv_id] at hh
  nth_rw 1 [← modelWithCornersSelf_prod] at hh
  rw [chartedSpaceSelf_prod] at hh
  rw [ModelWithCorners.range_prod, (Rt).range_eq_univ]
  have hval : ((extChartAt (I.prod Rt) (p,(0:ℝ))).symm : E × ℝ → M × ℝ) =
      Prod.map (e.symm : E → M) id := funext (timeChart_inv_value I p)
  rw [hval]
  exact hh

#print axioms timeChart_target
#print axioms timeChart_inv_value
#print axioms timeChart_inv_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
