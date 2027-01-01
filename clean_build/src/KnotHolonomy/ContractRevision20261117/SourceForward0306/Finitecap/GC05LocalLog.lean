import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC05EndpointRegularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03 GC04
/-- A local logarithm for the same time-normalized chart exponential, with
its actual inverse derivative (a,b) ↦ (a,b−a). No distance theorem used. -/
theorem local_log {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hi : IsOpen inner) (hio : inner ⊆ outer)
    (hs : ∀ p ∈ inner, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ inner, (g p).det ≠ 0) (p : Coord m) (hp : p ∈ K) :
    ∃ e : OpenPartialHomeomorph (Phase m) (Phase m), (e : Phase m → Phase m) = endpointPair D ∧
      (p,0) ∈ e.source ∧ (p,p) ∈ e.target ∧ e.symm (p,p) = (p,0) ∧
      ContDiffAt ℝ 1 (e.symm : Phase m → Phase m) (p,p) ∧
      HasFDerivAt (e.symm : Phase m → Phase m) (diagonalLinear m).symm.toContinuousLinearMap (p,p) := by
  let z : Phase m := (p,0)
  have hz : z ∈ Metric.thickening D.radius (phaseZero K) := in_tube hp (by simpa using D.radius_pos)
  have pin : p ∈ inner := by simpa [z,D.initial _ hz] using D.chart_bound z hz 0 ⟨(neg_lt_zero.mpr D.time_pos).le,D.time_pos.le⟩
  let b := D.time/2
  have hb : 0 < b := half_pos D.time_pos
  have hbD : b < D.time := half_lt_self D.time_pos
  have G := joint_zero_derivative D hio p hp (hs _ pin) (hn _ pin) b hb hbD
  have H : HasFDerivAt (endpointPair D) (diagonalLinear m).toContinuousLinearMap z :=
    (hasFDerivAt_fst (𝕜 := ℝ)).prodMk G
  have C := endpointPair_regular D hi hio hs hn p hp
  have strict : HasStrictFDerivAt (endpointPair D) (diagonalLinear m).toContinuousLinearMap z := by
    rw [← H.fderiv]; exact C.hasStrictFDerivAt one_ne_zero
  let e := strict.toOpenPartialHomeomorph (endpointPair D)
  have ef : (e : Phase m → Phase m) = endpointPair D := strict.toOpenPartialHomeomorph_coe
  have hsrc : z ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  have base : e z = (p,p) := by
    have sc := flow_scale D hio p (0 : Coord m) 0 (by norm_num) hz (by simpa [z] using hz) b
      ⟨(neg_lt_zero.mpr D.time_pos).trans hb,hbD⟩
    rw [ef]
    exact Prod.ext rfl (by simpa [endpointPair,normalizedExp,reparam,z,D.initial _ hz,b] using congrArg Prod.fst sc)
  have ht : (p,p) ∈ e.target := base ▸ e.map_source hsrc
  have inv : e.symm (p,p) = z := base ▸ e.left_inv hsrc
  refine ⟨e,ef,hsrc,ht,inv,?_,?_⟩
  · apply e.contDiffAt_symm (f₀' := diagonalLinear m) ht
    · simpa only [inv,ef] using H
    · simpa only [inv,ef] using C
  · apply e.hasFDerivAt_symm ht
    simpa only [inv,ef] using H
#print axioms local_log
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
