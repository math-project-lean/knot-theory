import SC25CanonicalCollar

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Manifold
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

 theorem canonicalInteriorCalibration_eq (p : SC01.Filled x d n)
    (hp : p ∉ GC01.actualBoundary x d n hn) :
    letI := capFilledChartedSpace x d n hn
    GC01.actualDoubleGeneratorCalibration x d n hn (Sum.inl (true,p))
      (canonicalDoubleGenerators x d n hn (Sum.inl (true,p))
        (GC01.inclusion (GC01.actualBoundary x d n hn) true p)) =
      SC09.filledSign x d n p (extChartAt (𝓡∂4) p p) := by
  letI := capFilledChartedSpace x d n hn
  rw [canonicalDoubleGenerators_interior,
    GC01.actualDoubleInteriorChart_forward x d n hn true p p ⟨mem_chart_source _ p,hp⟩]
  simp only [GC01.actualDoubleGeneratorCalibration,Sum.elim_inl,
    GC01.actualDoubleRawInteriorCalibration,
    ContinuousLinearEquiv.symm_apply_apply,ite_true,one_mul,SC09.filledSign]

 theorem signInteger_real (s : ℝ) (hs : s ^ 2 = 1) : (PD06.signInteger s : ℝ) = s := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num [PD06.signInteger]

 theorem signInteger_complex (s : ℝ) (hs : s ^ 2 = 1) :
    (PD06.signInteger s : ℂ) = (s : ℂ) := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num [PD06.signInteger]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
