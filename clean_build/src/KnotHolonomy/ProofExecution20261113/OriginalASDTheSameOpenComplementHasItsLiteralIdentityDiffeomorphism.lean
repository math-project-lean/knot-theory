import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism

noncomputable section
open Bundle Function Manifold TopologicalSpace
open scoped Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism
universe u

set_option linter.style.haveILetI false in
/-- The ambient identity restricts to the literal identity on the open subtype.
The derivative commutes with the two actual inclusion maps. -/
theorem the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism :
    ∀ (M : Type u) [hTop : TopologicalSpace M],
      let E := EuclideanSpace ℝ (Fin 4)
      ∀ (A B : ChartedSpace E M) (U : Opens M),
        (letI := A; IsManifold 𝓘(ℝ,E) ∞ M) →
        (letI := B; IsManifold 𝓘(ℝ,E) ∞ M) →
        B.atlas = A.atlas →
        let Aopen : ChartedSpace E U := @TopologicalSpace.Opens.instChartedSpace E M _ hTop A U
        let Bopen : ChartedSpace E U := @TopologicalSpace.Opens.instChartedSpace E M _ hTop B U
        ∃ e : @Diffeomorph ℝ _ E _ _ E _ _ E _ E _
            𝓘(ℝ,E) 𝓘(ℝ,E) U _ Bopen U _ Aopen ∞,
          @Diffeomorph.toEquiv ℝ _ E _ _ E _ _ E _ E _
            𝓘(ℝ,E) 𝓘(ℝ,E) U _ Bopen U _ Aopen ∞ e = Equiv.refl U ∧
          ∀ q : U,
            (@mfderiv ℝ _ E _ _ E _ 𝓘(ℝ,E) U _ Aopen
                E _ _ E _ 𝓘(ℝ,E) M hTop A (Subtype.val : U → M) q).comp
              (@mfderiv ℝ _ E _ _ E _ 𝓘(ℝ,E) U _ Bopen
                E _ _ E _ 𝓘(ℝ,E) U _ Aopen (id : U → U) q) =
            (@mfderiv ℝ _ E _ _ E _ 𝓘(ℝ,E) M hTop B
                E _ _ E _ 𝓘(ℝ,E) M hTop A (id : M → M) q.val).comp
              (@mfderiv ℝ _ E _ _ E _ 𝓘(ℝ,E) U _ Bopen
                E _ _ E _ 𝓘(ℝ,E) M hTop B (Subtype.val : U → M) q) := by
  intro M hTop E A B U hA _ hAtlas Aopen Bopen
  let I := 𝓘(ℝ,E)
  obtain ⟨eAmbient, hEquiv⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      M A B hA hAtlas
  have hAB : @ContMDiff ℝ _ E _ _ E _ I M hTop A E _ _ E _ I M hTop B ∞ id := by
    have h := @Diffeomorph.contMDiff_toFun ℝ _ E _ _ E _ _ E _ E _ I I M hTop A M hTop B ∞ eAmbient
    rw [hEquiv] at h
    exact h
  have hBA : @ContMDiff ℝ _ E _ _ E _ I M hTop B E _ _ E _ I M hTop A ∞ id := by
    have h := @Diffeomorph.contMDiff_invFun ℝ _ E _ _ E _ _ E _ E _ I I M hTop A M hTop B ∞ eAmbient
    rw [hEquiv] at h
    exact h
  let openCharts (C : ChartedSpace E M) : ChartedSpace E U :=
    @TopologicalSpace.Opens.instChartedSpace E M _ hTop C U
  have hInclude (C : ChartedSpace E M) :
      @ContMDiff ℝ _ E _ _ E _ I U _ (openCharts C) E _ _ E _ I M hTop C ∞
        (Subtype.val : U → M) :=
    @contMDiff_subtype_val ℝ _ E _ _ E _ I M hTop C ∞ U
  have hOpen (C C' : ChartedSpace E M)
      (h : @ContMDiff ℝ _ E _ _ E _ I M hTop C E _ _ E _ I M hTop C' ∞ id) :
      @ContMDiff ℝ _ E _ _ E _ I U _ (openCharts C) E _ _ E _ I U _ (openCharts C') ∞ id := by
    have hComp := @ContMDiff.comp ℝ _ E _ _ E _ I U _ E _ _ E _ I M hTop
      E _ _ E _ I M hTop (openCharts C) C C' (Subtype.val : U → M) ∞ (id : M → M)
      h (hInclude C)
    exact (@ContMDiff.subtypeVal_comp_iff ℝ _ E _ _ E _ I U _ E _ _ E _ I M hTop
      (openCharts C) C' U (id : U → U)).mp hComp
  have hOpenBA := hOpen B A hBA
  have hOpenAB := hOpen A B hAB
  refine ⟨@Diffeomorph.mk ℝ _ E _ _ E _ _ E _ E _ I I U _ Bopen U _ Aopen ∞
    (Equiv.refl U) hOpenBA hOpenAB, rfl, ?_⟩
  intro q
  have hLeft := @mfderiv_comp ℝ _ E _ _ E _ I U _ Bopen E _ _ E _ I U _ Aopen
    E _ _ E _ I M hTop A (id : U → U) q (Subtype.val : U → M)
    (@ContMDiff.mdifferentiableAt ℝ _ E _ _ E _ I U _ Aopen E _ _ E _ I M hTop A
      (Subtype.val : U → M) q ∞ (hInclude A) (by simp))
    (@ContMDiff.mdifferentiableAt ℝ _ E _ _ E _ I U _ Bopen E _ _ E _ I U _ Aopen
      (id : U → U) q ∞ hOpenBA (by simp))
  have hRight := @mfderiv_comp ℝ _ E _ _ E _ I U _ Bopen E _ _ E _ I M hTop B
    E _ _ E _ I M hTop A (Subtype.val : U → M) q (id : M → M)
    (@ContMDiff.mdifferentiableAt ℝ _ E _ _ E _ I M hTop B E _ _ E _ I M hTop A
      (id : M → M) q.val ∞ hBA (by simp))
    (@ContMDiff.mdifferentiableAt ℝ _ E _ _ E _ I U _ Bopen E _ _ E _ I M hTop B
      (Subtype.val : U → M) q ∞ (hInclude B) (by simp))
  exact hLeft.symm.trans hRight


#print axioms the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism

end KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism
