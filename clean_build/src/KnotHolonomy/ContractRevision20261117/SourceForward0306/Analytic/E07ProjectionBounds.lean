import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07CompactJets
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (H : NativeHodgeTwoData A V)

/-- The SAME genuine P+ as an actual variable continuous linear multiplier.
This does not replace the previously calibrated exterior target metric. -/
def nativeSelfDualProjectionCLM (i : A.Chart) (x : A.Model) :
    NativeAlternating A.dimension 2 (V i) →L[ℝ] NativeAlternating A.dimension 2 (V i) :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ _ + H.star i x)

theorem nativeSelfDualProjectionCLM_apply (i : A.Chart) (x : A.Model)
    (T : NativeAlternating A.dimension 2 (V i)) :
    nativeSelfDualProjectionCLM A V H i x T = nativeSelfDualProjection A V H i x T := rfl

theorem nativeSelfDualProjectionCLM_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (nativeSelfDualProjectionCLM A V H i) (A.domain i) := by
  have hc : ContDiffOn ℝ ∞ (fun _ : A.Model => (1/2 : ℝ)) (A.domain i) := contDiffOn_const
  have hid : ContDiffOn ℝ ∞ (fun _ : A.Model => ContinuousLinearMap.id ℝ (NativeAlternating A.dimension 2 (V i))) (A.domain i) := contDiffOn_const
  exact ContDiffOn.const_smul (1/2 : ℝ) (hid.add (H.smooth i))

theorem nativeSelfDualProjection_requestedJetBound (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ N, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ n (nativeSelfDualProjectionCLM A V H i) (A.domain i) x‖ ≤ C :=
  compactRequestedJetBound (A.domain i) K (A.domain_open i) hK hKU _
    (nativeSelfDualProjectionCLM_smooth A V H i) N

theorem nativeSelfDualProjection_compact_difference_bound (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ T U : NativeAlternating A.dimension 2 (V i),
      ‖nativeSelfDualProjection A V H i x T - nativeSelfDualProjection A V H i x U‖ ≤ C*‖T-U‖ := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := nativeSelfDualProjectionCLM A V H i)
    ((nativeSelfDualProjectionCLM_smooth A V H i).continuousOn.mono hKU)
  refine ⟨|C|+1,by positivity,?_⟩
  intro x hx T U
  change ‖nativeSelfDualProjectionCLM A V H i x T - nativeSelfDualProjectionCLM A V H i x U‖ ≤ _
  rw [← map_sub]
  apply le_trans ((nativeSelfDualProjectionCLM A V H i x).le_opNorm (T-U))
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hc := hC x hx
  have ha := le_abs_self C
  linarith

end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.nativeSelfDualProjection_requestedJetBound
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.nativeSelfDualProjection_compact_difference_bound
