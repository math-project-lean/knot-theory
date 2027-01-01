import KnotHolonomy.ContractRevision20261024.NativeScalarLieCommutator
import KnotHolonomy.ContractRevision20261024.NativeComplexConnectionLocality
import KnotHolonomy.ContractRevision20261024.NativeCovariantCartanLocality

/-!
The actual Cartan commutator is complex-linear over smooth scalar functions
in its section. The second derivatives cancel by the proved actual native
scalar/Lie-bracket identity. This is a step toward intrinsic reduced
curvature regularity, not an assumed curvature tensor.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexCartanScalar
open NativeScalarLieCommutator NativeComplexConnectionLocality
open NativeCovariantAlongSmooth NativeCovariantCartanLocality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] [∀ p, NormedSpace ℝ (V p)]
  [∀ p, IsScalarTower ℝ ℂ (V p)]
  [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
  [∀ p, IsScalarTower ℝ ℂ (V p)] [VectorBundle ℝ ℂ V] [∀ p, NormedSpace ℝ (V p)] in
private theorem complex_smul_smooth {f : M → ℂ} {s : ∀ p, V p}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% s)) :
    ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% (fun q => f q • s q)) :=
  contMDiffOn_univ.mp (complex_smul_contMDiffOn I hf.contMDiffOn hs.contMDiffOn)

omit [∀ p, IsScalarTower ℝ ℂ (V p)] in
theorem cartan_complex_smul (b : CovariantDerivative I ℂ V)
    [b.ContMDiffCovariantDerivative ∞] (hC : GlobalComplexLeibniz I b)
    (f : M → ℂ) (s : ∀ p, V p)
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% s))
    (X Y : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) (p : M) :
    cartan I b X Y (fun q => f q • s q) p = f p • cartan I b X Y s p := by
  let dx : M → ℂ := fun q => mvfderiv I f q (X q)
  let dy : M → ℂ := fun q => mvfderiv I f q (Y q)
  let sx : ∀ q, V q := fun q => b s q (X q)
  let sy : ∀ q, V q := fun q => b s q (Y q)
  have hdx := derivative_along_contMDiff I hf X hX
  have hdy := derivative_along_contMDiff I hf Y hY
  have hsx := covariantAlong_smooth I b hs hX
  have hsy := covariantAlong_smooth I b hs hY
  have hx : (fun q => b (fun r => f r • s r) q (X q)) =
      (fun q => f q • sx q) + (fun q => dx q • s q) := by
    funext q
    exact hC f s hf hs q (X q)
  have hy : (fun q => b (fun r => f r • s r) q (Y q)) =
      (fun q => f q • sy q) + (fun q => dy q • s q) := by
    funext q
    exact hC f s hf hs q (Y q)
  have hfx := (complex_smul_smooth I hf hsx p).mdifferentiableAt (by simp)
  have hfy := (complex_smul_smooth I hf hsy p).mdifferentiableAt (by simp)
  have hdsx := (complex_smul_smooth I hdx hs p).mdifferentiableAt (by simp)
  have hdsy := (complex_smul_smooth I hdy hs p).mdifferentiableAt (by simp)
  unfold cartan
  rw [hy, hx, b.isCovariantDerivativeOnUniv.add hfy hdsy,
    b.isCovariantDerivativeOnUniv.add hfx hdsx]
  simp only [add_apply]
  rw [hC f sy hf hsy, hC dy s hdy hs, hC f sx hf hsx,
    hC dx s hdx hs, hC f s hf hs]
  rw [mvfderiv_apply_mlieBracket I hf X Y hX hY]
  dsimp [dx, dy, sx, sy]
  module

end KnotHolonomy.ContractRevision20261024.NativeComplexCartanScalar
