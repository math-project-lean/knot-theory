import Incoming715CompactDualBound
import Physical701HistoricalGG02AmbientCompactEscape
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M]
theorem locallyCompactManifoldActualEscape
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (p : M) (U : Set M) (op : IsOpen U) (hp : p∈U) :
    ∃ V : Set M, IsOpen V ∧ p∈V ∧ V⊆U ∧ ∃ eps : ℝ,0<eps ∧
      ∀ a∈V,∀ b l, ambientPathLength I G univ a b l → l<eps → ambientPathLength I G U a b l := by
  classical
  obtain ⟨C,hC,pc,cu⟩ := exists_compact_subset op hp
  obtain ⟨F,zero,one,_⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n:=1)
    (s:={p}) (t:=(interior C)ᶜ) isClosed_singleton isOpen_interior.isClosed_compl (by simpa using pc)
  have cl : Continuous (fun z : TangentBundle I M=>mfderiv I 𝓘(ℝ,ℝ) F z.proj z.2) :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).continuous).comp (F.contMDiff.continuous_tangentMap (by simp))
  have outside : ∀ q∉C, mfderiv I 𝓘(ℝ,ℝ) F q=0 := by
    intro q hq
    have eqc : (F : M→ℝ) =ᶠ[𝓝 q] (fun _=>1) := by
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hq] with z hz
      exact one (fun hc=>hz (interior_subset hc))
    simpa only [mfderiv_const, ContinuousLinearMap.comp_zero] using eqc.mfderiv_eq (I:=I) (I':=𝓘(ℝ,ℝ))
  obtain ⟨K,hk,bd⟩ := compactSupportedPhysicalDualBound I G pos cg (mfderiv I 𝓘(ℝ,ℝ) F) cl C hC outside
  let V := {q | F q < 1/2}
  have oV : IsOpen V := isOpen_lt F.contMDiff.continuous continuous_const
  have fp : F p=0 := zero (mem_singleton _)
  have cp : p∈V := by change F p<_; rw [fp]; norm_num
  have out (q : M) (h : q∉U) : F q=1 := one (fun hc=>h (cu (interior_subset hc)))
  have su : V⊆U := by intro q h; by_contra bad; change F q<1/2 at h; rw [out q bad] at h; norm_num at h
  refine ⟨V,oV,cp,su,1/(2*K),by positivity,?_⟩
  intro a ha b l h short
  have q := (lt_div_iff₀ (show 0<2*K by positivity)).mp short
  apply (ambientPath_scalar_budget I cg F F.contMDiff K hk.le bd U out h).2
  change F a<1/2 at ha
  nlinarith only [q,ha]

#print axioms locallyCompactManifoldActualEscape
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
