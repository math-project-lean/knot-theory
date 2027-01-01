import DenseFredholm

/-! A two-sided parametrix after restricting to a common end. The
operators p b and q d only have to become identities in the limit. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1030000
open ContinuousLinearMap Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace Knot036.Excision

variable {X Y Z W : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

open KnotHolonomy.ContractRevision20261030.RealHilbertCompactFredholmTransfer

private theorem compact_finite (F : X →L[ℝ] X) (hf : F.toLinearMap.HasFiniteRange) :
    IsCompactOperator F := by
  letI : FiniteDimensional ℝ F.range := (Submodule.fg_iff_finiteDimensional F.range).mp hf
  exact (isCompactOperator_of_locallyCompactSpace_dom F.rangeRestrict).clm_comp F.range.subtypeL

theorem partial_parametrix (A : X →L[ℝ] Y) (D : Z →L[ℝ] W)
    (p : X →L[ℝ] Z) (q : Y →L[ℝ] W) (b : Z →L[ℝ] X) (d : W →L[ℝ] Y)
    (ha : A.IsFredholm)
    (hf : IsCompactOperator (D.comp p - q.comp A))
    (hg : IsCompactOperator (d.comp D - A.comp b)) :
    ∃ F : W →L[ℝ] Z, IsCompactOperator (F.comp D - p.comp b) ∧
      IsCompactOperator (D.comp F - q.comp d) := by
  obtain ⟨G,hG⟩ := ha.exists_isQuasiInverse
  have h1 : IsCompactOperator (G.comp A - (1 : X →L[ℝ] X)) :=
    compact_finite (G.comp A - (1 : X →L[ℝ] X))
      (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hG.1)
  have h2 : IsCompactOperator (A.comp G - (1 : Y →L[ℝ] Y)) :=
    compact_finite (A.comp G - (1 : Y →L[ℝ] Y))
      (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hG.2)
  let F := p.comp (G.comp d)
  refine ⟨F,?_,?_⟩
  · have h : F.comp D - p.comp b =
        (p.comp G).comp (d.comp D - A.comp b) + p.comp ((G.comp A - (1 : X →L[ℝ] X)).comp b) := by
      ext x
      simp only [F,sub_apply,comp_apply,add_apply,one_apply,map_sub]
      abel
    rw [h]
    exact (hg.clm_comp (p.comp G)).add ((h1.comp_clm b).clm_comp p)
  · have h : D.comp F - q.comp d =
        (D.comp p - q.comp A).comp (G.comp d) + q.comp ((A.comp G - (1 : Y →L[ℝ] Y)).comp d) := by
      ext x
      simp only [F,sub_apply,comp_apply,add_apply,one_apply,map_sub]
      abel
    rw [h]
    exact (hf.comp_clm (G.comp d)).add ((h2.comp_clm d).clm_comp q)

#print axioms partial_parametrix
end Knot036.Excision
end
