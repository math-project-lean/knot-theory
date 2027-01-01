import TauCeti.Geometry.Manifold.IntegralCurve.Flow

/-!
A same-source qualified ODE supplier for the actual full-cover application.
A globally Lipschitz smooth normed vector field has a globally smooth flow:
the actual globalSolution proves completeness, and equality with its
maximal manifold integral curve transfers the proved smooth flow theorem.
The local supplier then constructs a compact smooth cut-off internally.
No complete flow or smooth dependence is left as an input condition.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Manifold Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261109.SourceNormedSmoothFlow
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The literal proved global ODE solution, with joint smoothness at
all times supplied by the actual maximal-flow comparison. -/
theorem globalSolution_contDiff (v : E → E) {K : NNReal}
    (hvK : LipschitzWith K v) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p : E × ℝ => ODE.globalSolution v hvK p.1 p.2) := by
  let V : (x : E) → TangentSpace 𝓘(ℝ,E) x := fun x => v x
  have hV : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hV1 := hV.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hcurve (x : E) : IsMIntegralCurve (ODE.globalSolution v hvK x) V := by
    intro t
    exact (ODE.hasDerivAt_globalSolution v hvK x t).hasFDerivAt.hasMFDerivAt
  have hfull (x : E) : maximalIntegralCurveInterval V x = univ := by
    apply (maximalIntegralCurveInterval_eq_univ_iff hV1).mpr
    exact ⟨ODE.globalSolution v hvK x,ODE.globalSolution_zero v hvK x,hcurve x⟩
  have heq (x : E) : ODE.globalSolution v hvK x = maximalIntegralCurve V x := by
    have hm : IsMIntegralCurve (maximalIntegralCurve V x) V := by
      rw [isMIntegralCurve_iff_isMIntegralCurveOn,← hfull x]
      exact isMIntegralCurveOn_maximalIntegralCurve hV1
    apply isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hV1 (hcurve x) hm (t₀ := 0)
    rw [ODE.globalSolution_zero,maximalIntegralCurve_zero (by rw [hfull]; trivial)]
  have hs := TauCeti.contMDiffOn_maximalIntegralCurve (v := V) (n := (⊤ : ℕ∞)) (by simp) hV
  have hdom : TauCeti.maximalIntegralCurveFlowDomain V = univ := by
    ext p
    simp only [TauCeti.maximalIntegralCurveFlowDomain,hfull,mem_ofPred_eq,mem_univ]
  rw [hdom] at hs
  have hglobal := contMDiffOn_univ.mp hs
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hglobal
  simpa only [heq] using hglobal.contDiff

/-- A smooth full-domain germ produces one smooth cut-off flow, an
actual inverse and the original ODE on a neighborhood of `(a,0)`.
The original equation is not asserted outside that neighborhood. -/
theorem exists_smooth_localFlow (v : E → E) {U : Set E} {a : E}
    (hv : ContDiffOn ℝ ∞ v U) (hU : U ∈ 𝓝 a) :
    ∃ Phi : E → ℝ → E,
      ContDiff ℝ ∞ (fun p : E × ℝ => Phi p.1 p.2) ∧
      (∀ x, Phi x 0 = x) ∧
      (∀ x t r, Phi x (t+r) = Phi (Phi x t) r) ∧
      ∀ᶠ p : E × ℝ in 𝓝 (a,0), HasDerivAt (Phi p.1) (v (Phi p.1 p.2)) p.2 := by
  obtain ⟨g,hg,hcompact,hgv⟩ :=
    ContDiffOn.exists_contDiff_eventuallyEq_of_finiteDimensional (n := (⊤ : ℕ∞)) hv hU
  obtain ⟨K,hgK⟩ := hg.lipschitzWith_of_hasCompactSupport hcompact (by simp)
  have hs := globalSolution_contDiff g hgK hg
  refine ⟨ODE.globalSolution g hgK,hs,ODE.globalSolution_zero g hgK,
    ODE.globalSolution_add g hgK,?_⟩
  have htends : Tendsto (fun p : E × ℝ => ODE.globalSolution g hgK p.1 p.2)
      (𝓝 (a,0)) (𝓝 a) := by
    have hc : ContinuousAt (fun p : E × ℝ => ODE.globalSolution g hgK p.1 p.2)
        (a,0) := hs.continuous.continuousAt
    change Tendsto _ _ (𝓝 (ODE.globalSolution g hgK a 0)) at hc
    simpa only [ODE.globalSolution_zero] using hc
  filter_upwards [htends.eventually hgv] with p hp
  exact hp ▸ ODE.hasDerivAt_globalSolution g hgK p.1 p.2

#print axioms globalSolution_contDiff
#print axioms exists_smooth_localFlow
end KnotHolonomy.ContractRevision20261109.SourceNormedSmoothFlow
end
