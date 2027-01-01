import Dense719RelativeShortPath
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M]
theorem dense720_fixed_regular_cut
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (A : Set M) (dense : Dense A) (U : Set M) (op : IsOpen U)
    (q : M) (hq : q∈U) (ε : ℝ) (he : 0<ε) :
    ∃ y∈U, y∈A ∧ (q∈A → y=q) ∧ ∃ l : ℝ,0≤l ∧ l<ε ∧
      ambientPathLength I G U q y l ∧ ambientPathLength I G U y q l := by
  classical
  by_cases h : q∈A
  · have z : ambientPathLength I G U q q 0 := by
      have hh := ambientPathLength.leg (I:=I) (G:=G) (U:=U) (fun _ : ℝ=>q)
        (fun _ _=>contMDiffAt_const) (fun _ _=>hq)
      have speed : ambientSpeed I G (fun _ : ℝ=>q) = fun _=>0 := by
        funext t
        change Real.sqrt (G q (mfderiv 𝓘(ℝ,ℝ) I (fun _ : ℝ=>q) t 1)
          (mfderiv 𝓘(ℝ,ℝ) I (fun _ : ℝ=>q) t 1))=0
        rw [mfderiv_const]
        change Real.sqrt (G q 0 0)=0
        rw [map_zero,Real.sqrt_zero]
      simpa only [speed,intervalIntegral.integral_zero] using hh
    exact ⟨q,hq,h,fun _=>rfl,0,le_rfl,he,z,z⟩
  · obtain ⟨y,yu,ya,l,hl,ls,go,back⟩ := dense719_relative_shortPath I G pos cg A dense U op q hq ε he
    exact ⟨y,yu,ya,fun ha=>(h ha).elim,l,hl,ls,go,back⟩
#print axioms dense720_fixed_regular_cut
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
