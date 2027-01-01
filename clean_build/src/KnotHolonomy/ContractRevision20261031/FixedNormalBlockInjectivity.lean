import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Only the normal block of an injective finite-dimensional block triangular
map is extracted. No orthogonality, determinant sign, or selected positive
normal frame is introduced. The actual caller supplies the full derivative
and the axis-preserving identity from the original chart and tube.
SOURCE_ONLY until matching native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261031.FixedNormalBlockInjectivity
open Function

universe u v
variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An injective upper triangular map has injective normal block; only the
finite dimension of the tangential block is used. -/
theorem normalBlock_injective (L : E × F →L[ℝ] E × F)
    (hL : Injective L) (haxis : ∀ x : E, (L (x,0)).2=0) :
    Injective ((ContinuousLinearMap.snd ℝ E F).comp
      (L.comp (ContinuousLinearMap.inr ℝ E F))) := by
  let A : E →L[ℝ] E := (ContinuousLinearMap.fst ℝ E F).comp
    (L.comp (ContinuousLinearMap.inl ℝ E F))
  let N : F →L[ℝ] F := (ContinuousLinearMap.snd ℝ E F).comp
    (L.comp (ContinuousLinearMap.inr ℝ E F))
  have hAi : Injective A := by
    intro x y hxy
    have hh : L (x,0)=L (y,0) :=
      Prod.ext hxy ((haxis x).trans (haxis y).symm)
    exact congrArg Prod.fst (hL hh)
  have hAs : Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hAi
  intro v w hvw
  have hn : N (v-w)=0 := by
    rw [map_sub,hvw,sub_self]
  obtain ⟨x,hx⟩ := hAs ((L (0,v-w)).1)
  have hh : L (x,0)=L (0,v-w) := Prod.ext hx ((haxis x).trans hn.symm)
  have he : (0 : F)=v-w := congrArg Prod.snd (hL hh)
  exact sub_eq_zero.mp he.symm

#print axioms normalBlock_injective
end KnotHolonomy.ContractRevision20261031.FixedNormalBlockInjectivity
end
