import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FlowInward
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- The actual ODE moves strictly toward positive normal coordinate for
positive times in one genuine starting-point/time box. -/
theorem finiteGlobalFlow_normal_strictMono
    (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {K : NNReal} (hK : LipschitzWith K v) (hv : ContDiff ℝ 1 v)
    (q : EuclideanSpace ℝ (Fin 4)) (hq : 0 < (v q).ofLp 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : EuclideanSpace ℝ (Fin 4), dist y q < δ →
      StrictMonoOn (fun t => (ODE.globalSolution v hK y t).ofLp 0) (Set.Ioo (-δ) δ) := by
  let U : Set (EuclideanSpace ℝ (Fin 4)) := {z | 0 < (v z).ofLp 0}
  have hU : IsOpen U := isOpen_lt continuous_const
    ((EuclideanSpace.proj (0 : Fin 4)).continuous.comp hv.continuous)
  obtain ⟨δ,hδ,hstay⟩ := finiteGlobalFlow_local_box v hK hv hU hq
  refine ⟨δ,hδ,?_⟩
  intro y hy
  let π : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
  let φ : ℝ → ℝ := (π : EuclideanSpace ℝ (Fin 4) → ℝ) ∘ ODE.globalSolution v hK y
  have hd (s : ℝ) : HasDerivAt φ (π (v (ODE.globalSolution v hK y s))) s := by
    have hlin : HasFDerivAt (π : EuclideanSpace ℝ (Fin 4) → ℝ) π
        (ODE.globalSolution v hK y s) := π.hasFDerivAt
    exact hlin.comp_hasDerivAt s (ODE.hasDerivAt_globalSolution v hK y s)
  have hc : Continuous φ := continuous_iff_continuousAt.mpr (fun s => (hd s).continuousAt)
  have hm : StrictMonoOn φ (Set.Ioo (-δ) δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ) hc.continuousOn
    intro s hs
    rw [isOpen_Ioo.interior_eq] at hs
    rw [(hd s).deriv]
    exact hstay y hy s (abs_lt.mpr hs)
  exact hm

/-- Actual two-sided normal sign readback for boundary initial data. This is
what permits restricting the ambient local inverse to the native halfspace. -/
theorem finiteGlobalFlow_normal_sign
    (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {K : NNReal} (hK : LipschitzWith K v) (hv : ContDiff ℝ 1 v)
    (q : EuclideanSpace ℝ (Fin 4)) (hq : 0 < (v q).ofLp 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : EuclideanSpace ℝ (Fin 4), dist y q < δ →
      y.ofLp 0 = 0 → ∀ t : ℝ, |t| < δ →
        (0 ≤ (ODE.globalSolution v hK y t).ofLp 0 ↔ 0 ≤ t) ∧
        ((ODE.globalSolution v hK y t).ofLp 0 = 0 ↔ t = 0) := by
  obtain ⟨δ,hδ,hm⟩ := finiteGlobalFlow_normal_strictMono v hK hv q hq
  refine ⟨δ,hδ,?_⟩
  intro y hy hy0 t ht
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith,hδ⟩
  have ht' : t ∈ Set.Ioo (-δ) δ := abs_lt.mp ht
  have hz : (ODE.globalSolution v hK y 0).ofLp 0 = 0 := by rw [ODE.globalSolution_zero,hy0]
  rcases lt_trichotomy t 0 with hneg | hzero | hpos
  · have hn := hm y hy ht' h0 hneg
    change (ODE.globalSolution v hK y t).ofLp 0 < (ODE.globalSolution v hK y 0).ofLp 0 at hn
    rw [hz] at hn
    constructor
    · exact iff_of_false (not_le_of_gt hn) (not_le_of_gt hneg)
    · exact iff_of_false (ne_of_lt hn) (ne_of_lt hneg)
  · subst t
    simp [hy0]
  · have hp := hm y hy h0 ht' hpos
    change (ODE.globalSolution v hK y 0).ofLp 0 < (ODE.globalSolution v hK y t).ofLp 0 at hp
    rw [hz] at hp
    constructor
    · exact iff_of_true hp.le hpos.le
    · exact iff_of_false (ne_of_gt hp) (ne_of_gt hpos)

#print axioms finiteGlobalFlow_normal_strictMono
#print axioms finiteGlobalFlow_normal_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
