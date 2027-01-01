import KnotHolonomy.ContractRevision20261024.NativeComplexDualEvaluation

/-!
The actual evaluation identity holds on arbitrary open smooth germs.
Both sections are genuinely globalized by bumps and both existing native
connection locality laws are used. No local compatibility or evaluation
identity is added as an assumption.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexDualLocalEvaluation
open NativeCovariantLocalization NativeComplexConnectionLocality
open NativeComplexDualConnection NativeComplexDualEvaluation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] [∀ p, NormedSpace ℝ (V p)]
  [∀ p, IsScalarTower ℝ ℂ (V p)]
  [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V I]

theorem dualConnection_evaluation_on_open (b : CovariantDerivative I ℂ V)
    (hC : GlobalComplexLeibniz I b) {U : Set M} (hU : IsOpen U)
    {f : ∀ p, V p →L[ℂ] ℂ} {s : ∀ p, V p}
    (hf : ContMDiffOn I (I.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
      (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun r => V r →L[ℂ] ℂ))) U)
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% s) U)
    {p : M} (hp : p ∈ U) (v : TangentSpace I p) :
    mvfderiv I (fun q => f q (s q)) p v =
      dualConnection I b f p v (s p) + f p (b s p v) := by
  let : VectorBundle ℝ (ℂ →L[ℂ] ℂ) (fun q => V q →L[ℂ] ℂ) :=
    NativeComplexBundleRealStructure.realVectorBundle
  obtain ⟨g, hg, hgf⟩ := exists_smooth_section_germ_on_open I hU hf hp
  obtain ⟨t, ht, hts⟩ := exists_smooth_section_germ_on_open I hU hs hp
  have hD : dualConnection I b f p = dualConnection I b g p :=
    (dualConnection I b).isCovariantDerivativeOn.congr_of_eventuallyEq
      ((hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hg p).mdifferentiableAt (by simp)) (s := Set.univ) (by simp)
      (hgf.mono fun q hq => hq.symm)
  have hB : b s p = b t p :=
    b.isCovariantDerivativeOn.congr_of_eventuallyEq
      ((hs.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
      ((ht p).mdifferentiableAt (by simp)) (s := Set.univ) (by simp)
      (hts.mono fun q hq => hq.symm)
  have he : (fun q => f q (s q)) =ᶠ[𝓝 p] (fun q => g q (t q)) := by
    filter_upwards [hgf, hts] with q hq hq'
    rw [hq, hq']
  have hd : mvfderiv I (fun q => f q (s q)) p =
      mvfderiv I (fun q => g q (t q)) p :=
    he.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℂ))
  rw [hd, dualConnection_evaluation I b hC g t hg ht, ← hD,
    hts.self_of_nhds, hgf.self_of_nhds, ← hB]

end KnotHolonomy.ContractRevision20261024.NativeComplexDualLocalEvaluation
