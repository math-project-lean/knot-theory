import Curve708PhysicalSpeed
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem chart_chord_length_comparison
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : OpenPartialHomeomorph M E)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (C : Set (E×E)) (hc : IsCompact C) (sub : C⊆e.target ×ˢ univ)
    {ε : ℝ} (he : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ (f v : ℝ → E) (a b : ℝ),a≤b →
      ContinuousOn f (Icc a b) → ContinuousOn v (Icc a b) →
      (∀ t∈Icc a b,(f t,v t)∈C) →
      (∀ t∈Icc a b,(timedChord f a b t,chordVelocity f a b)∈C) →
      (∀ t∈Icc a b,dist (timedChord f a b t,chordVelocity f a b) (f t,v t)<δ) →
      (∫ t in a..b,chartPhysicalSpeed I G e (timedChord f a b t,chordVelocity f a b)) ≤
        (∫ t in a..b,chartPhysicalSpeed I G e (f t,v t)) + ε*(b-a) := by
  obtain ⟨δ,hδ,hmod⟩ := chartPhysicalSpeed_uniformOnCompact I G cg e hi C hc sub he
  refine ⟨δ,hδ,?_⟩
  intro f v a b hab cf cv hm hp hclose
  let s := chartPhysicalSpeed I G e
  have cs : ContinuousOn s C := (chartPhysicalSpeed_continuousOn I G cg e hi).mono sub
  have c1 : ContinuousOn (fun t=>s (f t,v t)) (Icc a b) := cs.comp (cf.prodMk cv) hm
  have cp : ContinuousOn (timedChord f a b) (Icc a b) :=
    fun t _=>(timedChord_hasDerivAt f t).continuousAt.continuousWithinAt
  have c2 : ContinuousOn (fun t=>s (timedChord f a b t,chordVelocity f a b)) (Icc a b) :=
    cs.comp (cp.prodMk continuousOn_const) hp
  have int1 := (c1.mono (by rw [uIcc_of_le hab])).intervalIntegrable (μ:=volume)
  have int2 := (c2.mono (by rw [uIcc_of_le hab])).intervalIntegrable (μ:=volume)
  have h := intervalIntegral.integral_mono_on hab int2 (int1.add intervalIntegrable_const)
    (show ∀ t∈Icc a b,s (timedChord f a b t,chordVelocity f a b)≤s (f t,v t)+ε from by
      intro t ht
      have mod := (abs_lt.mp (hmod _ (hp t ht) _ (hm t ht) (hclose t ht))).2
      dsimp [s] at *
      linarith)
  simpa [intervalIntegral.integral_add int1 intervalIntegrable_const,mul_comm] using h
#print axioms chart_chord_length_comparison
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
