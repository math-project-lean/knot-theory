import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12CoreDifferences
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets

/-- The actual finite L2 coefficient target. It is not asserted to equal a
native weak Sobolev carrier. Each slot has precisely its actual tensor rank. -/
abbrev MatrixJetTarget (d s m : ℕ) :=
  (n : Fin (m+1)) → Lp (TensorCoefficientHilbert d s n.val) 2
    (volume : Measure (NativeE d))

instance matrixJetTarget_complete (d s m : ℕ) : CompleteSpace (MatrixJetTarget d s m) :=
  inferInstance

def matrixProductCoefficient (d r s n : ℕ)
    (P : NativeE d → NativeE r →L[ℝ] NativeE s) (f : NativeE d → NativeE r)
    (x : NativeE d) : TensorCoefficientHilbert d s n :=
  tensorCoefficientCLM d s n (iteratedFDeriv ℝ n (fun y => P y (f y)) x)

theorem matrixProductCoefficient_memLp (d r s m : ℕ) (K : Set (NativeE d))
    (hK : IsCompact K) (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ m f) (n : Fin (m+1)) :
    MemLp (matrixProductCoefficient d r s n.val P f) 2 volume := by
  exact (tensorCoefficientCLM d s n.val).comp_memLp'
    (matrixProduct_jet_memLp d r s m K hK P hPK hP f hf n.val
      (Nat.le_of_lt_succ n.isLt))

/-- Production multiplication into the complete finite coefficient target,
constructed from actual derivatives, not a supplied desired target map. -/
def matrixProductJetTarget (d r s m : ℕ) (K : Set (NativeE d))
    (hK : IsCompact K) (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ m f) : MatrixJetTarget d s m :=
  fun n => (matrixProductCoefficient_memLp d r s m K hK P hPK hP f hf n).toLp
    (matrixProductCoefficient d r s n.val P f)

theorem matrixProductJetTarget_ae (d r s m : ℕ) (K : Set (NativeE d))
    (hK : IsCompact K) (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ m f) (n : Fin (m+1)) :
    (fun x => matrixProductJetTarget d r s m K hK P hPK hP f hf n x) =ᵐ[volume]
      matrixProductCoefficient d r s n.val P f :=
  (matrixProductCoefficient_memLp d r s m K hK P hPK hP f hf n).coeFn_toLp

end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.matrixProductCoefficient_memLp
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.matrixProductJetTarget_ae
