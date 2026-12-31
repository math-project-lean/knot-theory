import KnotHolonomy.Dots.Development.GaugeGeometry.NativeExterior

/-!
# Linearity of the genuine native covariant exterior derivative

All terms are the existing literal tangent-form families and native derivative.
Every required tangent-evaluation differentiability proof is explicit. These
identities make no claim about linearity on arbitrary totalized sections.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set NormedSpace FiberBundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.GaugeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
  [∀ p, TopologicalSpace (V p)] [∀ p, IsTopologicalAddGroup (V p)]
  [∀ p, ContinuousSMul ℝ (V p)] [FiberBundle F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [IsManifold I 2 M] [CompleteSpace E]

variable [FiniteDimensional ℝ E]

/-- Addition of actual differentiable tangent forms is respected by the
native exterior derivative, retaining the genuine sum's regularity proof. -/
theorem nativeCovariantExteriorDerivative_add
    (cov : CovariantDerivative I F V)
    (α β : (p : M) → TangentSpace I p →L[ℝ] V p)
    (hα : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, α z.proj z.2⟩ : TotalSpace F V)))
    (hβ : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, β z.proj z.2⟩ : TotalSpace F V)))
    (hadd : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, (α + β) z.proj z.2⟩ : TotalSpace F V))) :
    nativeCovariantExteriorDerivative cov (α + β) hadd =
      nativeCovariantExteriorDerivative cov α hα + nativeCovariantExteriorDerivative cov β hβ := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  have hu : cov (fun q => α q (extend E u q) + β q (extend E u q)) p =
      cov (fun q => α q (extend E u q)) p + cov (fun q => β q (extend E u q)) p :=
    cov.isCovariantDerivativeOnUniv.add
      (nativeOneForm_apply_mdifferentiableAt α hα (mdifferentiableAt_extend I E u))
      (nativeOneForm_apply_mdifferentiableAt β hβ (mdifferentiableAt_extend I E u))
  have hw : cov (fun q => α q (extend E w q) + β q (extend E w q)) p =
      cov (fun q => α q (extend E w q)) p + cov (fun q => β q (extend E w q)) p :=
    cov.isCovariantDerivativeOnUniv.add
      (nativeOneForm_apply_mdifferentiableAt α hα (mdifferentiableAt_extend I E w))
      (nativeOneForm_apply_mdifferentiableAt β hβ (mdifferentiableAt_extend I E w))
  simp only [nativeCovariantExteriorDerivative_apply_extend, Pi.add_apply, add_apply]
  rw [hu, hw]
  simp only [add_apply]
  abel

/-- Real constant scaling respects the actual native exterior derivative.
The native Leibniz rule is applied only to genuinely differentiable contractions. -/
theorem nativeCovariantExteriorDerivative_const_smul
    (cov : CovariantDerivative I F V) (r : ℝ)
    (α : (p : M) → TangentSpace I p →L[ℝ] V p)
    (hα : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, α z.proj z.2⟩ : TotalSpace F V)))
    (hsmul : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, (r • α) z.proj z.2⟩ : TotalSpace F V))) :
    nativeCovariantExteriorDerivative cov (r • α) hsmul =
      r • nativeCovariantExteriorDerivative cov α hα := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  have hu : cov (fun q => r • α q (extend E u q)) p =
      r • cov (fun q => α q (extend E u q)) p := by
    have h := cov.isCovariantDerivativeOnUniv.leibniz
      (nativeOneForm_apply_mdifferentiableAt α hα (mdifferentiableAt_extend I E u))
      (mdifferentiableAt_const (c := r))
    simp only [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at h
    convert h using 1 <;> rfl
  have hw : cov (fun q => r • α q (extend E w q)) p =
      r • cov (fun q => α q (extend E w q)) p := by
    have h := cov.isCovariantDerivativeOnUniv.leibniz
      (nativeOneForm_apply_mdifferentiableAt α hα (mdifferentiableAt_extend I E w))
      (mdifferentiableAt_const (c := r))
    simp only [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at h
    convert h using 1 <;> rfl
  simp only [nativeCovariantExteriorDerivative_apply_extend, Pi.smul_apply, smul_apply]
  rw [hu, hw]
  simp only [smul_apply]
  module

end KnotHolonomy.Dots.Development.GaugeGeometry
