import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-! Coefficient extraction in a fixed genuine bundle trivialization. The
coefficient is constructed from the given covariant derivative by proving
that its defect from coordinate differentiation is tensorial. -/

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
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  (cov : CovariantDerivative I F V)
  (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]

def regularFrameReadout (σ : ∀ y, V y) (y : M) : F :=
  e.continuousLinearMapAt ℝ y (σ y)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
theorem regularFrameReadout_add (σ τ : ∀ y, V y) :
    regularFrameReadout e (σ + τ) = regularFrameReadout e σ + regularFrameReadout e τ := by
  funext y
  exact map_add (e.continuousLinearMapAt ℝ y) (σ y) (τ y)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
theorem regularFrameReadout_smul (f : M → ℝ) (σ : ∀ y, V y) :
    regularFrameReadout e (f • σ) = f • regularFrameReadout e σ := by
  funext y
  exact map_smul (e.continuousLinearMapAt ℝ y) (f y) (σ y)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
theorem regularFrameReadout_mdifferentiableAt
    {σ : ∀ y, V y} {q : M} (hq : q ∈ e.baseSet)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) q) :
    MDifferentiableAt I 𝓘(ℝ, F) (regularFrameReadout e σ) q := by
  apply ((e.mdifferentiableAt_section_iff I σ hq).mp hσ).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy (σ y)

def regularFrameDerivativeDefect (σ : ∀ y, V y) (q : M) : TangentSpace I q →L[ℝ] F :=
  (e.continuousLinearMapAt ℝ q).comp (cov σ q) -
    mvfderiv I (regularFrameReadout e σ) q

theorem regularFrameDerivativeDefect_tensorial {q : M} (hq : q ∈ e.baseSet) :
    TensorialAt I F (fun σ => regularFrameDerivativeDefect I cov e σ q) q := by
  constructor
  · intro f σ hf hσ
    unfold regularFrameDerivativeDefect
    rw [cov.isCovariantDerivativeOnUniv.leibniz hσ hf, regularFrameReadout_smul,
      mvfderiv_smul hf (regularFrameReadout_mdifferentiableAt I e hq hσ)]
    ext v
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, regularFrameReadout]
    module
  · intro σ τ hσ hτ
    unfold regularFrameDerivativeDefect
    rw [cov.isCovariantDerivativeOnUniv.add hσ hτ, regularFrameReadout_add,
      mvfderiv_add (regularFrameReadout_mdifferentiableAt I e hq hσ)
        (regularFrameReadout_mdifferentiableAt I e hq hτ)]
    ext v
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, map_add]
    abel

variable [FiniteDimensional ℝ F]

/-- The actual fixed-frame coefficient. The value outside the frame's
domain is zero, and every asserted readback is on that original domain. -/
def regularFrameCoefficient (q : M) : F →L[ℝ] TangentSpace I q →L[ℝ] F := by
  classical
  exact if hq : q ∈ e.baseSet then
    (TensorialAt.mkHom (fun σ => regularFrameDerivativeDefect I cov e σ q) q
      (regularFrameDerivativeDefect_tensorial I cov e hq)).comp (e.symmL ℝ q)
  else 0

theorem regularFrameCoefficient_readback
    {σ : ∀ y, V y} {q : M} (hq : q ∈ e.baseSet)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) q) (v : TangentSpace I q) :
    mvfderiv I (regularFrameReadout e σ) q v +
      regularFrameCoefficient I cov e q (regularFrameReadout e σ q) v =
      e.continuousLinearMapAt ℝ q (cov σ q v) := by
  classical
  unfold regularFrameCoefficient
  rw [dite_eq_left hq]
  change mvfderiv I (regularFrameReadout e σ) q v +
    TensorialAt.mkHom (fun τ => regularFrameDerivativeDefect I cov e τ q) q
      (regularFrameDerivativeDefect_tensorial I cov e hq)
      (e.symmL ℝ q (e.continuousLinearMapAt ℝ q (σ q))) v = _
  rw [e.symmL_continuousLinearMapAt hq, TensorialAt.mkHom_apply _ hσ]
  simp only [regularFrameDerivativeDefect, sub_apply, ContinuousLinearMap.comp_apply]
  abel

#print axioms regularFrameReadout
#print axioms regularFrameReadout_add
#print axioms regularFrameReadout_smul
#print axioms regularFrameReadout_mdifferentiableAt
#print axioms regularFrameDerivativeDefect
#print axioms regularFrameDerivativeDefect_tensorial
#print axioms regularFrameCoefficient
#print axioms regularFrameCoefficient_readback

end KnotHolonomy.P002I02
