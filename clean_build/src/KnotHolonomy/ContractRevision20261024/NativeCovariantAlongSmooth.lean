import KnotHolonomy.ContractRevision20261024.NativeCPDualEvaluation

/-! A smooth native covariant derivative along a smooth vector field is
a smooth section of the SAME bundle. This is used on both actual dual and
native reduced-line connections in the Cartan comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeCovariantAlongSmooth

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

theorem covariantAlong_smooth (b : CovariantDerivative I F V)
    [b.ContMDiffCovariantDerivative ∞] {s : ∀ p, V p}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% s))
    {X : ∀ p, TangentSpace I p}
    (hX : ContMDiff I I.tangent ∞ (T% X)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (fun p => b s p (X p))) := by
  letI : ContMDiffCovariantDerivativeOn F ∞ (↑b) Set.univ :=
    CovariantDerivative.ContMDiffCovariantDerivative.contMDiff
  have hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun p => (⟨p, b s p⟩ : TotalSpace (E →L[ℝ] F)
        (fun q => TangentSpace I q →L[ℝ] V q))) := by
    apply contMDiffOn_univ.mp
    apply ContMDiffCovariantDerivativeOn.contMDiff
    simpa only [show (∞ : ℕ∞ω) + 1 = ∞ from by simp] using hs.contMDiffOn
  exact hb.clm_bundle_apply hX

end KnotHolonomy.ContractRevision20261024.NativeCovariantAlongSmooth
