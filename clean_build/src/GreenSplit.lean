import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Module.LinearMap.Index

/-! Green operators with the kernel projection taken in the physical source space. -/

noncomputable section

namespace Knot036.ShortIndex

open ContinuousLinearMap
open scoped RealInnerProductSpace BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 900000

private theorem projection_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ U) (x : E) :
    U.starProjection x = ∑ i, ⟪(b i : E), x⟫_ℝ • (b i : E) := by
  rw [Submodule.starProjection_apply]
  change U.subtype (U.orthogonalProjectionOnto x) = _
  rw [b.orthogonalProjectionOnto_apply_eq_sum, map_sum]
  simp only [map_smul, Submodule.subtype_apply]

variable {W H K : Type*}
  [NormedAddCommGroup W] [innerW : InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [completeH : CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

include innerW completeH in
theorem exists_green (ι : W →L[ℝ] H) (hi : Function.Injective ι)
    (D : W →L[ℝ] K) (hD : D.IsFredholm) :
    ∃ (p q : ℕ) (e : Fin p → H) (f : Fin q → K) (G : K →L[ℝ] W),
      Orthonormal ℝ e ∧ Orthonormal ℝ f ∧ D.toLinearMap.index = (p : ℤ) - (q : ℤ) ∧
        (∀ w, ι (G (D w)) = ι w - ∑ i, ⟪e i, ι w⟫_ℝ • e i) ∧
        (∀ k, D (G k) = k - ∑ j, ⟪f j, k⟫_ℝ • f j) := by
  classical
  let A : D.ker →L[ℝ] H := ι.comp D.ker.subtypeL
  let U : Submodule ℝ H := A.range
  let R : Submodule ℝ K := D.range
  let V : Submodule ℝ K := Rᗮ
  letI : FiniteDimensional ℝ D.ker := hD.finite_ker
  have hA : Function.Injective A := hi.comp Subtype.val_injective
  let kernelEquiv : D.ker ≃ₗ[ℝ] U := LinearEquiv.ofInjective A.toLinearMap hA
  letI : FiniteDimensional ℝ U :=
    FiniteDimensional.of_injective kernelEquiv.symm.toLinearMap kernelEquiv.symm.injective
  letI : CompleteSpace U := FiniteDimensional.complete ℝ U
  letI : CompleteSpace R := hD.isClosed_range.completeSpace_coe
  letI : FiniteDimensional ℝ (K ⧸ R) := hD.finite_coker
  let cokerEquiv : (K ⧸ R) ≃ₗ[ℝ] V := R.quotientEquivOfIsCompl V R.isCompl_orthogonal
  letI : FiniteDimensional ℝ V :=
    FiniteDimensional.of_injective cokerEquiv.symm.toLinearMap cokerEquiv.symm.injective
  letI : CompleteSpace V := R.isClosed_orthogonal.completeSpace_coe

  let X : Submodule ℝ W := Uᗮ.comap ι.toLinearMap
  have hX : IsClosed (X : Set W) := U.isClosed_orthogonal.preimage ι.continuous
  letI : CompleteSpace X := hX.completeSpace_coe
  let kernelPart (w : W) : D.ker := kernelEquiv.symm (U.orthogonalProjectionOnto (ι w))
  have hPart (w : W) : ι (kernelPart w : W) = U.starProjection (ι w) :=
    congrArg (fun x : U => (x : H))
      (kernelEquiv.apply_symm_apply (U.orthogonalProjectionOnto (ι w)))

  let remove (w : W) : X := ⟨w - (kernelPart w : W), by
    change ι (w - (kernelPart w : W)) ∈ Uᗮ
    rw [map_sub, hPart]
    exact Submodule.sub_starProjection_mem_orthogonal (K := U) (ι w)⟩
  have hRemove (w : W) : D (remove w : W) = D w := by
    change D (w - (kernelPart w : W)) = D w
    rw [map_sub, show D (kernelPart w : W) = 0 from (kernelPart w).property, sub_zero]

  let T : X →L[ℝ] R := D.restrict (fun w _ => ⟨w, rfl⟩)
  have hTker : T.ker = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have hDv : D (v : W) = 0 := congrArg (fun y : R => (y : K)) hv
    have hvU : ι (v : W) ∈ U := ⟨⟨v.val, hDv⟩, rfl⟩
    have hvOrth : ι (v : W) ∈ Uᗮ := v.property
    have hBoth : ι (v : W) ∈ U ⊓ Uᗮ := ⟨hvU, hvOrth⟩
    have hZero : ι (v : W) = 0 := by
      rwa [U.inf_orthogonal_eq_bot, Submodule.mem_bot] at hBoth
    apply Subtype.ext
    apply hi
    rw [Submodule.coe_zero, map_zero]
    exact hZero
  have hTrange : T.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro k
    obtain ⟨w, hw⟩ := k.property
    exact ⟨remove w, Subtype.ext ((hRemove w).trans hw)⟩
  let E : X ≃L[ℝ] R := ContinuousLinearEquiv.ofBijective T hTker hTrange
  let G : K →L[ℝ] W := X.subtypeL.comp (E.symm.toContinuousLinearMap.comp R.orthogonalProjectionOnto)

  have hTarget (k : K) : D (G k) = R.starProjection k :=
    congrArg (fun y : R => (y : K)) (E.apply_symm_apply (R.orthogonalProjectionOnto k))
  have hSource (w : W) : G (D w) = (remove w : W) := by
    have hProj : R.orthogonalProjectionOnto (D w) = E (remove w) := by
      apply Subtype.ext
      change R.starProjection (D w) = D (remove w : W)
      exact (Submodule.starProjection_eq_self_iff.mpr (show D w ∈ R from ⟨w, rfl⟩)).trans (hRemove w).symm
    change ((E.symm (R.orthogonalProjectionOnto (D w)) : X) : W) = _
    rw [hProj, E.symm_apply_apply]

  let p := Module.finrank ℝ U
  let q := Module.finrank ℝ V
  let e : OrthonormalBasis (Fin p) ℝ U := stdOrthonormalBasis ℝ U
  let f : OrthonormalBasis (Fin q) ℝ V := stdOrthonormalBasis ℝ V
  refine ⟨p, q, (fun i => (e i : H)), (fun j => (f j : K)), G,
    e.orthonormal, f.orthonormal, ?_, ?_, ?_⟩
  · change (Module.finrank ℝ D.ker : ℤ) - (Module.finrank ℝ (K ⧸ R) : ℤ) =
      (Module.finrank ℝ U : ℤ) - (Module.finrank ℝ V : ℤ)
    rw [kernelEquiv.finrank_eq, cokerEquiv.finrank_eq]
  · intro w
    rw [hSource]
    change ι (w - (kernelPart w : W)) = _
    rw [map_sub, hPart, projection_sum U e]
  · intro k
    calc
      D (G k) = R.starProjection k := hTarget k
      _ = k - V.starProjection k :=
        eq_sub_iff_add_eq.mpr (R.starProjection_add_starProjection_orthogonal k)
      _ = _ := by rw [projection_sum V f]

#print axioms exists_green

end Knot036.ShortIndex
end
