import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12FiniteL2
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets

/-- All product jets use the actual compact support of the coefficient
matrix. The field being multiplied need not be compactly supported. -/
theorem matrixProduct_jet_support (d r s : ℕ) (K : Set (NativeE d))
    (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (f : NativeE d → NativeE r) (n : ℕ) :
    tsupport (iteratedFDeriv ℝ n (fun x => P x (f x))) ⊆ K := by
  have hs : Function.support (fun x => P x (f x)) ⊆ Function.support P := by
    intro x hx
    by_contra hz
    have hPzero : P x = 0 := by simpa only [Function.mem_support, not_not] using hz
    exact hx (by change P x (f x) = 0; rw [hPzero]; rfl)
  have ht : tsupport (fun x => P x (f x)) ⊆ tsupport P := closure_mono hs
  exact (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) n).trans (ht.trans hPK)

theorem matrixProduct_jet_zero_outside (d r s : ℕ) (K : Set (NativeE d))
    (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (f : NativeE d → NativeE r) (n : ℕ)
    (x : NativeE d) (hx : x ∉ K) :
    iteratedFDeriv ℝ n (fun y => P y (f y)) x = 0 := by
  by_contra h
  exact hx (matrixProduct_jet_support d r s K P hPK f n (subset_closure h))

theorem matrixProduct_jet_memLp (d r s m : ℕ) (K : Set (NativeE d))
    (hK : IsCompact K) (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ m f)
    (n : ℕ) (hn : n ≤ m) :
    MemLp (iteratedFDeriv ℝ n (fun x => P x (f x))) 2 volume := by
  have hp : ContDiff ℝ m (fun x => P x (f x)) := hP.clm_apply hf
  have hc : Continuous (iteratedFDeriv ℝ n (fun x => P x (f x))) :=
    hp.continuous_iteratedFDeriv (by exact_mod_cast hn)
  have hs : HasCompactSupport (iteratedFDeriv ℝ n (fun x => P x (f x))) :=
    hK.of_isClosed_subset isClosed_closure (matrixProduct_jet_support d r s K P hPK f n)
  exact hc.memLp_of_hasCompactSupport hs

end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.matrixProduct_jet_support
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.matrixProduct_jet_zero_outside
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.matrixProduct_jet_memLp
