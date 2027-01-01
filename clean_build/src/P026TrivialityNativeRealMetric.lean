import P026TruthAuditPartialUnitaryColumn
import P026TrivialityFixedBlock

/-! The real part of the original Hermitian metric, retaining the original
real scalar action and norm. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option debug.skipKernelTC false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDSectors

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
universe u
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]

abbrev nativeRealInner (B : NativeSU2Bundle.{u} M) (q : M) :
    InnerProductSpace ℝ (B.Fiber q) :=
  { B.realNormedFiber q, Inner.rclikeToReal ℂ (B.Fiber q) with
    norm_sq_eq_re_inner := fun v => norm_sq_eq_re_inner (𝕜 := ℂ) v
    conj_inner_symm := by
      intro x y
      change (inner ℂ y x).re = (inner ℂ x y).re
      exact inner_re_symm (𝕜 := ℂ) y x
    add_left := by
      intro x y z
      change (inner ℂ (x + y) z).re = (inner ℂ x z).re + (inner ℂ y z).re
      rw [inner_add_left, Complex.add_re]
    smul_left := by
      intro x y r
      change (inner ℂ (r • x) y).re = r * (inner ℂ x y).re
      rw [inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul] }

@[simp] theorem nativeRealInner_toNormedSpace (B : NativeSU2Bundle.{u} M) (q : M) :
    (nativeRealInner B q).toNormedSpace = B.realNormedFiber q := rfl

#print axioms nativeRealInner
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
