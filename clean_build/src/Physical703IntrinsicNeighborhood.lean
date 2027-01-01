import Physical703IntrinsicSeparation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem ambientIntrinsic_self
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (U : Set M) (p : M) (hp : p∈U) : ambientIntrinsic I G U p p=0 := by
  have h : ambientPathLength I G U p p 0 := by
    convert ambientPathLength.leg (I:=I) (G:=G) (U:=U) (fun _ : ℝ=>p)
      (fun _ _=>contMDiffAt_const) (fun _ _=>hp) using 1
    change 0 = ∫ t in (0:ℝ)..1, Real.sqrt (G p (mfderiv 𝓘(ℝ,ℝ) I (fun _ : ℝ=>p) t 1) (mfderiv 𝓘(ℝ,ℝ) I (fun _ : ℝ=>p) t 1))
    simp [mfderiv_const]
  apply le_antisymm _ (zero_le)
  calc
    ambientIntrinsic I G U p p ≤ ENNReal.ofReal (0:ℝ) := by
      unfold ambientIntrinsic
      exact iInf_le (fun l : {j : ℝ // ambientPathLength I G U p p j}=>ENNReal.ofReal l.val) ⟨0,h⟩
    _ = 0 := by simp

variable [CompactSpace M] [T2Space M]
theorem compactPhysicalIntrinsic_eq_zero_iff
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (a b : M) : ambientIntrinsic I G univ a b=0 ↔ a=b := by
  constructor
  · intro h
    by_contra ne
    have hp := compactPhysicalIntrinsic_pos I G pos cg ne
    rw [h] at hp
    exact (lt_irrefl _ hp)
  · rintro rfl
    exact ambientIntrinsic_self I G univ a (mem_univ _)

theorem compactPhysicalIntrinsic_small_ball
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (p : M) (U : Set M) (op : IsOpen U) (hp : p∈U) :
    ∃ eps : ℝ, 0<eps ∧ ∀ b,ambientIntrinsic I G univ p b<ENNReal.ofReal eps → b∈U := by
  obtain ⟨V,ov,pv,vu,eps,he,h⟩ := compactPhysicalIntrinsic_separation I G pos cg p U op hp
  refine ⟨eps,he,?_⟩
  intro b small
  by_contra bad
  exact (not_lt_of_ge (h p pv b bad)) small

#print axioms ambientIntrinsic_self
#print axioms compactPhysicalIntrinsic_eq_zero_iff
#print axioms compactPhysicalIntrinsic_small_ball
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
