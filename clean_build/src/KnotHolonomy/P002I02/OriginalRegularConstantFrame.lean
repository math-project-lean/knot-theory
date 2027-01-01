import KnotHolonomy.P002I02.OriginalRegularCoefficientTools

/-! The coefficient's value on each fixed model-fiber vector is the actual
derivative of that vector's constant local section in the given frame. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]

def regularFrameConstantSection (w : F) : ∀ y, V y := fun y => e.symmL ℝ y w

theorem regularFrameConstantSection_readout (w : F) {q : M} (hq : q ∈ e.baseSet) :
    regularFrameReadout e (regularFrameConstantSection e w) q = w :=
  e.continuousLinearMapAt_symmL hq w

theorem regularFrameConstantSection_smoothOn {n : ℕ∞ω} [ContMDiffVectorBundle n F V I]
    (w : F) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨y, regularFrameConstantSection e w y⟩ : TotalSpace F V)) e.baseSet := by
  rw [e.contMDiffOn_section_baseSet_iff]
  apply (contMDiffOn_const (c := w)).congr
  intro q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℝ hq _).symm.trans
    (e.continuousLinearMapAt_symmL hq w)

theorem regularFrameConstantSection_derivative_zero (w : F) {q : M} (hq : q ∈ e.baseSet) :
    mvfderiv I (regularFrameReadout e (regularFrameConstantSection e w)) q = 0 := by
  have heq : regularFrameReadout e (regularFrameConstantSection e w) =ᶠ[𝓝 q]
      (fun _ => w) := by
    filter_upwards [e.open_baseSet.mem_nhds hq] with y hy
    exact regularFrameConstantSection_readout e w hy
  unfold mvfderiv
  rw [heq.mfderiv_eq]
  simp

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle 1 F V I] [FiniteDimensional ℝ F]
  (cov : CovariantDerivative I F V)

theorem regularFrameCoefficient_eq_constantSection (w : F) {q : M}
    (hq : q ∈ e.baseSet) (v : TangentSpace I q) :
    regularFrameCoefficient I cov e q w v =
      e.continuousLinearMapAt ℝ q (cov (regularFrameConstantSection e w) q v) := by
  have hσ := ((regularFrameConstantSection_smoothOn I e (n := 1) w).contMDiffAt
    (e.open_baseSet.mem_nhds hq)).mdifferentiableAt (by simp)
  have hr := regularFrameCoefficient_readback I cov e hq hσ v
  rw [regularFrameConstantSection_readout e w hq,
    regularFrameConstantSection_derivative_zero I e w hq, zero_apply, zero_add] at hr
  exact hr

#print axioms regularFrameConstantSection
#print axioms regularFrameConstantSection_readout
#print axioms regularFrameConstantSection_smoothOn
#print axioms regularFrameConstantSection_derivative_zero
#print axioms regularFrameCoefficient_eq_constantSection

end KnotHolonomy.P002I02
