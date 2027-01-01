import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12LocalL2
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets

theorem finiteLocalJetSize_ne_top (d r m : ℕ) (U K : Set (NativeE d))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : NativeE d → NativeE r) (hf : ContDiffOn ℝ m f U)
    (n : ℕ) (hn : n ≤ m) :
    finiteLocalJetSize d r U K n f ≠ ⊤ := by
  letI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using (hK.measure_lt_top (μ := volume))⟩
  have hc : ContinuousOn (fun x => ‖iteratedFDerivWithin ℝ n f U x‖) K :=
    ((hf.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast hn) hU.uniqueDiffOn).norm).mono hKU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  have hmem : MemLp (fun x => ‖iteratedFDerivWithin ℝ n f U x‖)
      2 (volume.restrict K) := by
    apply MemLp.of_bound (hc.aestronglyMeasurable hK.measurableSet) C
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC x hx
  exact hmem.eLpNorm_ne_top

/-- All actual jet sizes are finite before passing to real values. The
constant is produced from finite matrix coefficients on the same K. -/
theorem finiteMatrixRealL2Bound (d r s m : ℕ) (U K : Set (NativeE d))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hP : ContDiffOn ℝ m P U) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ m,
      ∀ f : NativeE d → NativeE r, ContDiffOn ℝ m f U →
      finiteLocalJetSize d s U K n (fun x => P x (f x)) ≠ ⊤ ∧
      (finiteLocalJetSize d s U K n (fun x => P x (f x))).toReal ≤
        C * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          (finiteLocalJetSize d r U K (n - j) f).toReal := by
  obtain ⟨C, hC, hbound⟩ := finiteMatrixLocalL2Bound d r s m U K hU hK hKU P hP
  refine ⟨C, hC, ?_⟩
  intro n hn f hf
  have hterms : ∀ j ∈ Finset.range (n + 1),
      ENNReal.ofReal (n.choose j : ℝ) * finiteLocalJetSize d r U K (n - j) f ≠ ⊤ := by
    intro j hj
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (finiteLocalJetSize_ne_top d r m U K hU hK hKU f hf (n-j)
        ((Nat.sub_le n j).trans hn))
  have hsum := ENNReal.sum_ne_top.mpr hterms
  have hright : ENNReal.ofReal C * (∑ j ∈ Finset.range (n + 1),
      ENNReal.ofReal (n.choose j : ℝ) * finiteLocalJetSize d r U K (n-j) f) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum
  have hraw := hbound n hn f hf
  refine ⟨finiteLocalJetSize_ne_top d s m U K hU hK hKU _ (hP.clm_apply hf) n hn, ?_⟩
  have hreal := ENNReal.toReal_mono hright hraw
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
    ENNReal.toReal_sum hterms] at hreal
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)] using hreal

end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.finiteLocalJetSize_ne_top
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.finiteMatrixRealL2Bound
