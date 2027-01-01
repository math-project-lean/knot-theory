import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets

/-- Local coordinate operator-norm jet size; not a renamed physical metric. -/
def finiteLocalJetSize (d r : ℕ) (U K : Set (NativeE d)) (n : ℕ)
    (f : NativeE d → NativeE r) : ℝ≥0∞ :=
  eLpNorm (fun x => ‖iteratedFDerivWithin ℝ n f U x‖) 2 (volume.restrict K)

theorem finiteMatrixLocalL2Bound (d r s m : ℕ) (U K : Set (NativeE d))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hP : ContDiffOn ℝ m P U) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ m,
      ∀ f : NativeE d → NativeE r, ContDiffOn ℝ m f U →
      finiteLocalJetSize d s U K n (fun x => P x (f x)) ≤
        ENNReal.ofReal C * ∑ j ∈ Finset.range (n + 1),
          ENNReal.ofReal (n.choose j : ℝ) * finiteLocalJetSize d r U K (n - j) f := by
  obtain ⟨C, hC, hbound⟩ := finiteMatrixLeibnizBound d r s m U K hU hK hKU P hP
  refine ⟨C, hC, ?_⟩
  intro n hn f hf
  let μ : Measure (NativeE d) := volume.restrict K
  let F : ℕ → NativeE d → ℝ := fun j x => ‖iteratedFDerivWithin ℝ (n - j) f U x‖
  have hFm : ∀ j, AEStronglyMeasurable (F j) μ := by
    intro j
    have hj : n - j ≤ m := (Nat.sub_le n j).trans hn
    exact (((hf.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast hj) hU.uniqueDiffOn).norm).mono hKU).aestronglyMeasurable
        hK.measurableSet
  have hPm : AEStronglyMeasurable (fun x => ‖iteratedFDerivWithin ℝ n
      (fun y => P y (f y)) U x‖) μ := by
    have hp : ContDiffOn ℝ m (fun y => P y (f y)) U := hP.clm_apply hf
    exact (((hp.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast hn) hU.uniqueDiffOn).norm).mono hKU).aestronglyMeasurable
        hK.measurableSet
  let G : ℕ → NativeE d → ℝ := fun j x => (n.choose j : ℝ) * F j x
  have hGm : ∀ j, AEStronglyMeasurable (G j) μ := fun j => (hFm j).const_mul _
  have hGnonneg : ∀ j x, 0 ≤ G j x :=
    fun j x => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hpoint : ∀ᵐ x ∂μ,
      ‖‖iteratedFDerivWithin ℝ n (fun y => P y (f y)) U x‖‖ ≤
        C * ‖(∑ j ∈ Finset.range (n + 1), G j) x‖ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [norm_norm]
    have hs : 0 ≤ (∑ j ∈ Finset.range (n + 1), G j) x := by
      simpa only [Finset.sum_apply] using
        Finset.sum_nonneg (s := Finset.range (n + 1)) (fun j _ => hGnonneg j x)
    rw [Real.norm_of_nonneg hs]
    simpa only [Finset.sum_apply, G, F] using hbound n hn x hx f hf
  have hfirst := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hPm hpoint 2
  have hterm : ∀ j, eLpNorm (G j) 2 μ ≤
      ENNReal.ofReal (n.choose j : ℝ) * eLpNorm (F j) 2 μ := by
    intro j
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hGm j)
    exact Filter.Eventually.of_forall (fun x => by simp [G, norm_mul])
  change eLpNorm _ 2 μ ≤ _
  apply hfirst.trans
  have hs := (eLpNorm_sum_le (f := G) (s := Finset.range (n + 1)) (μ := μ)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (Finset.sum_le_sum (fun j _ => hterm j))
  gcongr
  exact hs

end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.finiteMatrixLocalL2Bound
