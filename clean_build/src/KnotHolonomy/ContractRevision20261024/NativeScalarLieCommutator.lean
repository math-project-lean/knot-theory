import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
Actual scalar/vector-valued manifold differentiation commutes with the
original Lie bracket. The proof uses genuine inverse-chart germs and
Mathlib's ordinary second derivative symmetry, never a formal bracket.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter Manifold Function
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeScalarLieCommutator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem derivative_along_contMDiff {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (X : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I I.tangent ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ, F) ∞ (fun q => mvfderiv I f q (X q)) := by
  exact ((contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F) (n := ∞)).comp
    (hf.contMDiff_tangentMap (m := ∞) (by simp))).comp hX

variable [I.Boundaryless]

def chartVectorField (a : M) (X : ∀ q : M, TangentSpace I q) : E → E := fun x =>
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
    (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I a).symm X (range I) x)

omit [I.Boundaryless] in
theorem chartVectorField_center (a : M) (X : ∀ q : M, TangentSpace I q) :
    chartVectorField I a X (extChartAt I a a) = (show E from X a) := by
  simp only [chartVectorField, VectorField.mpullbackWithin_apply,
    mfderivWithin_range_extChartAt_symm, ContinuousLinearMap.inverse_id]
  change (X ((extChartAt I a).symm (extChartAt I a a)) : E) = (X a : E)
  exact congrArg (fun q => (show E from X q)) (extChartAt_to_inv (I := I) a)

theorem chartVectorField_lieBracket_center (a : M)
    (X Y : ∀ q : M, TangentSpace I q) :
    VectorField.lieBracket ℝ (chartVectorField I a X) (chartVectorField I a Y)
      (extChartAt I a a) = (show E from VectorField.mlieBracket I X Y a) := by
  have hfield (Z : ∀ q : M, TangentSpace I q) :
      chartVectorField I a Z = VectorField.mpullbackWithin
        𝓘(ℝ, E) I (extChartAt I a).symm Z univ := by
    funext x
    unfold chartVectorField
    rw [ModelWithCorners.range_eq_univ]
    rfl
  rw [hfield X, hfield Y]
  simp only [VectorField.mlieBracket, VectorField.mlieBracketWithin,
    VectorField.mpullback_apply, preimage_univ, ModelWithCorners.range_eq_univ,
    inter_univ, VectorField.lieBracketWithin_univ, mfderiv_extChartAt_self,
    ContinuousLinearMap.inverse_id]
  rfl

theorem chart_derivative_along {f : M → F} (a : M)
    (X : ∀ q : M, TangentSpace I q) {x : E}
    (hx : x ∈ (extChartAt I a).target)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f ((extChartAt I a).symm x)) :
    fderiv ℝ (fun y => f ((extChartAt I a).symm y)) x (chartVectorField I a X x) =
      mvfderiv I f ((extChartAt I a).symm x) (X ((extChartAt I a).symm x)) := by
  have hφ := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a x hx).contMDiffAt
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hx)).mdifferentiableAt (by simp)
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := I) hx
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  have hd := mvfderiv_comp x hf hφ
  have h := DFunLike.congr_fun hd
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (chartVectorField I a X x))
  rw [mvfderiv_eq_fderiv] at h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h
  have hc : (mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (chartVectorField I a X x)) =
      X ((extChartAt I a).symm x) := by
    simp only [chartVectorField, ContinuousLinearEquiv.symm_apply_apply,
      VectorField.mpullbackWithin_apply, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    exact (hi.inverse_apply_eq.mp rfl).symm
  rw [hc] at h
  exact h

variable [CompleteSpace E]

theorem chartVectorField_contDiffAt_one (a : M) (X : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I I.tangent ∞ (T% X)) :
    ContDiffAt ℝ 1 (chartVectorField I a X) (extChartAt I a a) := by
  have h := VectorField.contMDiffWithinAt_mpullbackWithin_extChartAt_symm
    (I := I) (n := ∞) (s := (univ : Set M))
    (((hX a).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contMDiffWithinAt)
    (uniqueMDiffOn_univ (I := I)) (mem_univ a) (by simp)
  simp only [preimage_univ, inter_univ] at h
  have ht := h.contMDiffAt
    ((isOpen_extChartAt_target (I := I) a).mem_nhds (mem_extChartAt_target a))
  exact (contMDiffAt_vectorSpace_iff_contDiffAt).mp ht

/-- Genuine manifold scalar commutator, for the actual native Lie bracket. -/
theorem mvfderiv_apply_mlieBracket {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (X Y : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) (a : M) :
    mvfderiv I f a (VectorField.mlieBracket I X Y a) =
      mvfderiv I (fun q => mvfderiv I f q (Y q)) a (X a) -
        mvfderiv I (fun q => mvfderiv I f q (X q)) a (Y a) := by
  let ψ := (extChartAt I a).symm
  let x := extChartAt I a a
  let g : E → F := fun y => f (ψ y)
  have hx : x ∈ (extChartAt I a).target := mem_extChartAt_target a
  have hψ := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) a x hx).contMDiffAt
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hx)
  have hg : ContDiffAt ℝ ∞ g x := ((hf _).comp x hψ).contDiffAt
  have hcomm := VectorField.fderiv_apply_lieBracket hg (by simp)
    ((chartVectorField_contDiffAt_one I a Y hY).differentiableAt (by norm_num))
    ((chartVectorField_contDiffAt_one I a X hX).differentiableAt (by norm_num))
  have he (Z : ∀ q : M, TangentSpace I q) :
      (fun y => fderiv ℝ g y (chartVectorField I a Z y)) =ᶠ[𝓝 x]
        (fun y => mvfderiv I f (ψ y) (Z (ψ y))) := by
    filter_upwards [(isOpen_extChartAt_target (I := I) a).mem_nhds hx] with y hy
    exact chart_derivative_along I a Z hy ((hf _).mdifferentiableAt (by simp))
  rw [(he Y).fderiv_eq, (he X).fderiv_eq,
    chartVectorField_lieBracket_center I a X Y] at hcomm
  have hl := chart_derivative_along I (f := f) a (VectorField.mlieBracket I X Y) hx
    ((hf _).mdifferentiableAt (by simp))
  have h1 := chart_derivative_along I (f := fun q => mvfderiv I f q (Y q)) a X hx
    ((derivative_along_contMDiff I hf Y hY _).mdifferentiableAt (by simp))
  have h2 := chart_derivative_along I (f := fun q => mvfderiv I f q (X q)) a Y hx
    ((derivative_along_contMDiff I hf X hX _).mdifferentiableAt (by simp))
  have hxinv : (extChartAt I a).symm x = a := extChartAt_to_inv (I := I) a
  rw [hxinv] at hl h1 h2
  rw [chartVectorField_center I a (VectorField.mlieBracket I X Y)] at hl
  rw [← hl, ← h1, ← h2]
  exact hcomm

end KnotHolonomy.ContractRevision20261024.NativeScalarLieCommutator
