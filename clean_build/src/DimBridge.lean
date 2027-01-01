import Mathlib.Topology.MetricSpace.HausdorffDimension
import Physical701HistoricalR013
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
abbrev TrueNormalPlane := EuclideanSpace ℝ (Fin 2)
theorem finiteNormalImage_dim (m : ℕ) (c : Fin m → ℝ → TrueNormalPlane)
    (hc : ∀ i,DifferentiableOn ℝ (c i) (Icc 0 1)) :
    dimH (⋃ i,c i '' Icc 0 1) ≤ 1 := by
  rw [dimH_iUnion]
  apply iSup_le
  intro i
  have one : dimH (Icc (0:ℝ) 1) ≤ 1 := by
    simpa only [Real.dimH_univ] using (dimH_mono (subset_univ (Icc (0:ℝ) 1)))
  exact (hc i).dimH_image_le.trans one
theorem arbitraryC1NormalPaths_commonAvoidance (m : ℕ) (c : Fin m → ℝ → TrueNormalPlane)
    (hc : ∀ i,DifferentiableOn ℝ (c i) (Icc 0 1)) (eps : ℝ) (he : 0<eps) :
    ∃ w : TrueNormalPlane, ‖w‖<eps ∧ ∀ i,∀ t∈Icc (0:ℝ) 1,c i t+w ≠ 0 := by
  have dim := finiteNormalImage_dim m c hc
  have hd : dimH (⋃ i,c i '' Icc 0 1)<(Module.finrank ℝ TrueNormalPlane : ENNReal) := by
    have two : Module.finrank ℝ TrueNormalPlane = 2 := by simp [TrueNormalPlane]
    rw [two]
    exact dim.trans_lt (by norm_num)
  have dense := dense_compl_of_dimH_lt_finrank hd
  obtain ⟨z,hcpl,hz⟩ := dense.exists_mem_open Metric.isOpen_ball (Metric.nonempty_ball.mpr he : (Metric.ball (0:TrueNormalPlane) eps).Nonempty)
  refine ⟨-z,by simpa only [norm_neg,Metric.mem_ball,dist_zero_right] using hz,?_⟩
  intro i t ht hzero
  have eq : c i t=z := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hzero)
  exact hcpl (mem_iUnion.mpr ⟨i,⟨t,ht,eq⟩⟩)
#print axioms arbitraryC1NormalPaths_commonAvoidance
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
