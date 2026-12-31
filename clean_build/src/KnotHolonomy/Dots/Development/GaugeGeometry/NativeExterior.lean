import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# The genuine native covariant exterior derivative of a bundle-valued one-form

The input is the literal existing tangent-linear family on an existing vector
bundle. Tensoriality follows from the native connection Leibniz rule and the
actual manifold Lie bracket. Differentiability of tangent evaluation is an
explicit input; no differentiability of arbitrary totalized sections is inferred.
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

/-- Genuine tangent-evaluation differentiability gives differentiability of
contraction with an actual differentiable vector field. -/
theorem nativeOneForm_apply_mdifferentiableAt
    (α : (p : M) → TangentSpace I p →L[ℝ] V p)
    (hα : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, α z.proj z.2⟩ : TotalSpace F V)))
    {X : (p : M) → TangentSpace I p} {p : M}
    (hX : MDifferentiableAt I I.tangent (fun q => (X q : TangentBundle I M)) p) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun q => (⟨q, α q (X q)⟩ : TotalSpace F V)) p := by
  exact (hα (X p : TangentBundle I M)).comp p hX

private def nativeExteriorAux (cov : CovariantDerivative I F V)
    (α : (p : M) → TangentSpace I p →L[ℝ] V p)
    (X Y : (p : M) → TangentSpace I p) (p : M) : V p :=
  cov (fun q => α q (Y q)) p (X p) - cov (fun q => α q (X q)) p (Y p) -
    α p (VectorField.mlieBracket I X Y p)

private theorem nativeExteriorAux_tensorial_left
    (cov : CovariantDerivative I F V)
    (α : (p : M) → TangentSpace I p →L[ℝ] V p)
    (hα : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, α z.proj z.2⟩ : TotalSpace F V)))
    (p : M) (Y : (q : M) → TangentSpace I q) :
    TensorialAt I E (fun X => nativeExteriorAux cov α X Y p) p where
  smul hf hX := by
    rename_i f X
    have h := nativeOneForm_apply_mdifferentiableAt α hα hX
    have he : (fun q => α q ((f • X) q)) = f • (fun q => α q (X q)) := by
      funext q
      exact (α q).map_smul (f q) (X q)
    unfold nativeExteriorAux
    rw [he, cov.isCovariantDerivativeOnUniv.leibniz h hf]
    simp [VectorField.mlieBracket_smul_left hf hX]
    module
  add hX hX' := by
    rename_i X X'
    have h := nativeOneForm_apply_mdifferentiableAt α hα hX
    have h' := nativeOneForm_apply_mdifferentiableAt α hα hX'
    have he : (fun q => α q ((X + X') q)) = (fun q => α q (X q)) + (fun q => α q (X' q)) := by
      funext q
      exact (α q).map_add (X q) (X' q)
    unfold nativeExteriorAux
    rw [he, cov.isCovariantDerivativeOnUniv.add h h']
    simp only [Pi.add_apply, add_apply, VectorField.mlieBracket_add_left hX hX', map_add]
    abel

private theorem nativeExteriorAux_tensorial_right
    (cov : CovariantDerivative I F V)
    (α : (p : M) → TangentSpace I p →L[ℝ] V p)
    (hα : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, α z.proj z.2⟩ : TotalSpace F V)))
    (p : M) (X : (q : M) → TangentSpace I q) :
    TensorialAt I E (fun Y => nativeExteriorAux cov α X Y p) p where
  smul hf hY := by
    rename_i f Y
    have h := nativeOneForm_apply_mdifferentiableAt α hα hY
    have he : (fun q => α q ((f • Y) q)) = f • (fun q => α q (Y q)) := by
      funext q
      exact (α q).map_smul (f q) (Y q)
    unfold nativeExteriorAux
    rw [he, cov.isCovariantDerivativeOnUniv.leibniz h hf]
    simp [VectorField.mlieBracket_smul_right hf hY]
    module
  add hY hY' := by
    rename_i Y Y'
    have h := nativeOneForm_apply_mdifferentiableAt α hα hY
    have h' := nativeOneForm_apply_mdifferentiableAt α hα hY'
    have he : (fun q => α q ((Y + Y') q)) = (fun q => α q (Y q)) + (fun q => α q (Y' q)) := by
      funext q
      exact (α q).map_add (Y q) (Y' q)
    unfold nativeExteriorAux
    rw [he, cov.isCovariantDerivativeOnUniv.add h h']
    simp only [Pi.add_apply, add_apply, VectorField.mlieBracket_add_right hY hY', map_add]
    abel

variable [FiniteDimensional ℝ E]

/-- The native covariant exterior derivative on the existing bundle, as an
actual continuous-bilinear alternating tangent family. -/
def nativeCovariantExteriorDerivative (cov : CovariantDerivative I F V)
    (α : (p : M) → TangentSpace I p →L[ℝ] V p)
    (hα : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, α z.proj z.2⟩ : TotalSpace F V)))
    (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] V p :=
  TensorialAt.mkHom₂ (fun X Y => nativeExteriorAux cov α X Y p) p
    (fun Y _ => nativeExteriorAux_tensorial_left cov α hα p Y)
    (fun X _ => nativeExteriorAux_tensorial_right cov α hα p X)

/-- Evaluation on differentiable vector fields is the genuine Koszul formula. -/
theorem nativeCovariantExteriorDerivative_apply
    (cov : CovariantDerivative I F V)
    (α : (p : M) → TangentSpace I p →L[ℝ] V p)
    (hα : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, α z.proj z.2⟩ : TotalSpace F V)))
    {p : M} {X Y : (q : M) → TangentSpace I q}
    (hX : MDifferentiableAt I I.tangent (fun q => (X q : TangentBundle I M)) p)
    (hY : MDifferentiableAt I I.tangent (fun q => (Y q : TangentBundle I M)) p) :
    nativeCovariantExteriorDerivative cov α hα p (X p) (Y p) =
      cov (fun q => α q (Y q)) p (X p) - cov (fun q => α q (X q)) p (Y p) -
        α p (VectorField.mlieBracket I X Y p) :=
  TensorialAt.mkHom₂_apply _ _ hX hY

/-- An arbitrary pair of tangent values may be evaluated using the native
local extensions. No global vector-field choice is supplied as an assumption. -/
theorem nativeCovariantExteriorDerivative_apply_extend
    (cov : CovariantDerivative I F V)
    (α : (p : M) → TangentSpace I p →L[ℝ] V p)
    (hα : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, α z.proj z.2⟩ : TotalSpace F V)))
    (p : M) (u w : TangentSpace I p) :
    nativeCovariantExteriorDerivative cov α hα p u w =
      cov (fun q => α q (extend E w q)) p u -
        cov (fun q => α q (extend E u q)) p w -
        α p (VectorField.mlieBracket I (extend E u) (extend E w) p) := by
  simp [nativeCovariantExteriorDerivative, TensorialAt.mkHom₂_apply_eq_extend,
    nativeExteriorAux]

@[simp] theorem nativeCovariantExteriorDerivative_self
    (cov : CovariantDerivative I F V)
    (α : (p : M) → TangentSpace I p →L[ℝ] V p)
    (hα : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, α z.proj z.2⟩ : TotalSpace F V)))
    (p : M) (u : TangentSpace I p) :
    nativeCovariantExteriorDerivative cov α hα p u u = 0 := by
  simp [nativeCovariantExteriorDerivative_apply_extend]

theorem nativeCovariantExteriorDerivative_antisymm
    (cov : CovariantDerivative I F V)
    (α : (p : M) → TangentSpace I p →L[ℝ] V p)
    (hα : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, α z.proj z.2⟩ : TotalSpace F V)))
    (p : M) (u w : TangentSpace I p) :
    nativeCovariantExteriorDerivative cov α hα p u w =
      -nativeCovariantExteriorDerivative cov α hα p w u := by
  simp only [nativeCovariantExteriorDerivative_apply_extend]
  rw [VectorField.mlieBracket_swap]
  simp only [Pi.neg_apply, map_neg]
  abel

/-- Vanishing of the constructed tensor is exactly the native closedness
identity on actual differentiable fields, with no replacement closed-form carrier. -/
theorem nativeCovariantExteriorDerivative_eq_zero_iff
    (cov : CovariantDerivative I F V)
    (α : (p : M) → TangentSpace I p →L[ℝ] V p)
    (hα : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, α z.proj z.2⟩ : TotalSpace F V))) :
    nativeCovariantExteriorDerivative cov α hα = 0 ↔
      ∀ (p : M) (X Y : (q : M) → TangentSpace I q),
        MDifferentiableAt I I.tangent (fun q => (X q : TangentBundle I M)) p →
        MDifferentiableAt I I.tangent (fun q => (Y q : TangentBundle I M)) p →
        cov (fun q => α q (Y q)) p (X p) - cov (fun q => α q (X q)) p (Y p) =
          α p (VectorField.mlieBracket I X Y p) := by
  constructor
  · intro hz p X Y hX hY
    have h := congrArg (fun B => B p (X p) (Y p)) hz
    rw [nativeCovariantExteriorDerivative_apply cov α hα hX hY] at h
    exact sub_eq_zero.mp h
  · intro h
    funext p
    ext u w
    rw [nativeCovariantExteriorDerivative_apply_extend]
    apply sub_eq_zero.mpr
    simpa using h p (extend E u) (extend E w)
      (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E w)

end KnotHolonomy.Dots.Development.GaugeGeometry
