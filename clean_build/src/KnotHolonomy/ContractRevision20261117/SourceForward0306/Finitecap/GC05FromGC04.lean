import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC05LocalLog
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03 GC04
theorem smooth_local_log_from_GC04 {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)}
    (D : GC03Data g K I O) (A : GC04Data D) (hio : I ⊆ O)
    (p : Coord m) (hp : p ∈ K) (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : (g p).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Phase m) (Phase m), (e : Phase m → Phase m) = endpointPair D ∧
      (p,0) ∈ e.source ∧ (p,p) ∈ e.target ∧ e.symm (p,p) = (p,0) ∧
      ContDiffAt ℝ ∞ (e.symm : Phase m → Phase m) (p,p) ∧
      HasFDerivAt (e.symm : Phase m → Phase m) (diagonalLinear m).symm.toContinuousLinearMap (p,p) := by
  let z : Phase m := (p,0)
  let b := D.time/2
  have ht : b ∈ Ioo (-D.time) D.time := ⟨by dsimp [b]; linarith [D.time_pos],half_lt_self D.time_pos⟩
  let P := fun u : Phase m => ((u.1,b⁻¹ • u.2),b)
  have hc : ContDiffAt ℝ ∞ P z := by dsimp [P]; fun_prop
  have hz : P z ∈ Metric.thickening D.radius (phaseZero K) ×ˢ Ioo (-D.time) D.time :=
    ⟨by simpa [P,z] using (in_tube (v := (0 : Coord m)) hp (by simpa using D.radius_pos)),ht⟩
  have h0 := (A.joint_smooth (P z) hz).contDiffAt ((Metric.isOpen_thickening.prod isOpen_Ioo).mem_nhds hz)
  have C : ContDiffAt ℝ ∞ (endpointPair D) z := contDiffAt_fst.prodMk ((h0.comp z hc).fst)
  have H : HasFDerivAt (endpointPair D) (diagonalLinear m).toContinuousLinearMap z :=
    (hasFDerivAt_fst (𝕜 := ℝ)).prodMk (joint_zero_derivative D hio p hp hs hn b (half_pos D.time_pos) ht.2)
  have strict : HasStrictFDerivAt (endpointPair D) (diagonalLinear m).toContinuousLinearMap z := by
    rw [← H.fderiv]; exact C.hasStrictFDerivAt (by simp)
  let e := strict.toOpenPartialHomeomorph (endpointPair D)
  have ef : (e : Phase m → Phase m) = endpointPair D := strict.toOpenPartialHomeomorph_coe
  have src : z ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  have base : e z = (p,p) := by rw [ef]; exact Prod.ext rfl (A.zero p hp)
  have tgt : (p,p) ∈ e.target := base ▸ e.map_source src
  have inv : e.symm (p,p) = z := base ▸ e.left_inv src
  refine ⟨e,ef,src,tgt,inv,?_,?_⟩
  · apply e.contDiffAt_symm (f₀' := diagonalLinear m) tgt
    · simpa only [inv,ef] using H
    · simpa only [inv,ef] using C
  · apply e.hasFDerivAt_symm tgt
    simpa only [inv,ef] using H
#print axioms smooth_local_log_from_GC04
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
