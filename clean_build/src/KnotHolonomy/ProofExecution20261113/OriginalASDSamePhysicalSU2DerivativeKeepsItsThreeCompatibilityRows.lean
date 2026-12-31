import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDSameSmoothBundleCarriesItsNativeCovariantDerivative

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalSU2DerivativeKeepsItsThreeCompatibilityRows
universe u v

/-- The same physical connection readout preserves the complex Leibniz,
Hermitian, and determinant equations under the literal ambient identity. -/
theorem the_same_smooth_su2_derivative_keeps_the_actual_complex_hermitian_and_determinant_rows :
    ∀ (M : Type u) [hTop : TopologicalSpace M] (V : M → Type v)
      [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℂ (V q)]
      [∀ q, NormedSpace ℝ (V q)] [∀ q, IsScalarTower ℝ ℂ (V q)]
      [TopologicalSpace (TotalSpace SU2Model V)] [FiberBundle SU2Model V]
      [VectorBundle ℝ SU2Model V]
      (determinant : ∀ q, ContinuousAlternatingMap ℂ (V q) ℂ (Fin 2)),
      let Z := Model 4
      let I := 𝓡 4
      ∀ (A B : ChartedSpace Z M)
        (hA : letI := A; IsManifold I ∞ M)
        (hB : letI := B; IsManifold I ∞ M),
        B.atlas = A.atlas →
        let Cov := fun C : ChartedSpace Z M =>
          @CovariantDerivative ℝ _ Z _ _ Z _ I M hTop C SU2Model _ _ V _ _ _ _ _ _ _
        let Smooth := fun (C : ChartedSpace Z M) (h : letI := C; IsManifold I ∞ M) (D : Cov C) =>
          letI := C
          letI := h
          CovariantDerivative.ContMDiffCovariantDerivative D ∞
        let SectionSmooth := fun (C : ChartedSpace Z M) (s : ∀ q, V q) =>
          letI := C
          ContMDiff I (I.prod 𝓘(ℝ, SU2Model)) ∞
            (fun q => (⟨q, s q⟩ : TotalSpace SU2Model V))
        let read := fun (C : ChartedSpace Z M) (D : Cov C) (s : ∀ q, V q) (q : M) (z : Z) =>
          (@CovariantDerivative.toFun ℝ _ Z _ _ Z _ I M hTop C SU2Model _ _ V _ _ _ _ _ _ _ D s q) z
        let Compatible := fun (C : ChartedSpace Z M) (D : Cov C) =>
          letI := C
          (∀ (f : M → ℂ) (s : ∀ q, V q),
            ContMDiff I 𝓘(ℝ, ℂ) ∞ f → SectionSmooth C s →
            ∀ (q : M) (z : Z),
              read C D (fun p => f p • s p) q z =
                f q • read C D s q z + (mvfderiv I f q z) • s q) ∧
          (∀ (s t : ∀ q, V q), SectionSmooth C s → SectionSmooth C t →
            ∀ (q : M) (z : Z),
              mvfderiv I (fun p => inner ℂ (s p) (t p)) q z =
                inner ℂ (read C D s q z) (t q) + inner ℂ (s q) (read C D t q z)) ∧
          (∀ (s t : ∀ q, V q), SectionSmooth C s → SectionSmooth C t →
            ∀ (q : M) (z : Z),
              mvfderiv I (fun p => determinant p ![s p, t p]) q z =
                determinant q ![read C D s q z, t q] + determinant q ![s q, read C D t q z])
        ∀ D : Cov A, Smooth A hA D → Compatible A D →
          ∃ D' : Cov B, Smooth B hB D' ∧ Compatible B D' ∧
            ∀ (s : ∀ q, V q) (p : M) (z : Z),
              read B D' s p z =
                read A D s p ((@mfderiv ℝ _ Z _ _ Z _ I M hTop B Z _ _ Z _ I M hTop A id p) z) := by
  classical
  intro M hTop V _ _ _ _ _ _ _ determinant Z I A B hA hB hAtlas
    Cov Smooth SectionSmooth read Compatible D hD hCompatibility
  obtain ⟨D', hD', hTransport⟩ :=
    OriginalASDSameSmoothBundleCarriesItsNativeCovariantDerivative.the_same_smooth_bundle_keeps_its_actual_covariant_derivative
      M SU2Model V A B hA hB hAtlas D hD
  obtain ⟨e, he⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      M A B hA hAtlas
  have hAB : @ContMDiff ℝ _ Z _ _ Z _ I M hTop A Z _ _ Z _ I M hTop B ∞ id := by
    have h := @Diffeomorph.contMDiff_toFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I M hTop A M hTop B ∞ e
    rw [he] at h
    exact h
  have hBA : @ContMDiff ℝ _ Z _ _ Z _ I M hTop B Z _ _ Z _ I M hTop A ∞ id := by
    have h := @Diffeomorph.contMDiff_invFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I M hTop A M hTop B ∞ e
    rw [he] at h
    exact h
  let X := TotalSpace SU2Model V
  let H := ModelProd Z SU2Model
  let IX := I.prod 𝓘(ℝ,SU2Model)
  let totalChart (C : ChartedSpace Z M) : ChartedSpace H X := by
    letI := C
    infer_instance
  have hTotal (C C' : ChartedSpace Z M)
      (hCC' : @ContMDiff ℝ _ Z _ _ Z _ I M hTop C Z _ _ Z _ I M hTop C' ∞ id) :
      @ContMDiff ℝ _ (Z × SU2Model) _ _ H _ IX X _ (totalChart C)
        (Z × SU2Model) _ _ H _ IX X _ (totalChart C') ∞ id := by
    intro x
    have hCoords := (@Bundle.contMDiffAt_totalSpace ∞ ℝ M SU2Model X V _ _ _ _ _
      Z _ _ Z _ I (Z × SU2Model) _ _ H _ IX _ (totalChart C) hTop C _ id x).mp
      (@contMDiffAt_id ℝ _ (Z × SU2Model) _ _ H _ IX X _ (totalChart C) x ∞)
    refine (@Bundle.contMDiffAt_totalSpace ∞ ℝ M SU2Model X V _ _ _ _ _
      Z _ _ Z _ I (Z × SU2Model) _ _ H _ IX _ (totalChart C) hTop C' _ id x).mpr ⟨?_, hCoords.2⟩
    exact @ContMDiffAt.comp ℝ _ (Z × SU2Model) _ _ H _ IX X _
      Z _ _ Z _ I M hTop Z _ _ Z _ I M hTop (totalChart C) C C'
      (TotalSpace.proj : X → M) ∞ id x (hCC' x.proj) hCoords.1
  let sectionMap (s : ∀ q : M, V q) (q : M) : X := ⟨q, s q⟩
  have hSection (C C' : ChartedSpace Z M)
      (hCC' : @ContMDiff ℝ _ Z _ _ Z _ I M hTop C Z _ _ Z _ I M hTop C' ∞ id)
      (hC'C : @ContMDiff ℝ _ Z _ _ Z _ I M hTop C' Z _ _ Z _ I M hTop C ∞ id)
      (s : ∀ q : M, V q) (hs : SectionSmooth C s) : SectionSmooth C' s := by
    have hs' := @ContMDiff.comp ℝ _ Z _ _ Z _ I M hTop Z _ _ Z _ I M hTop
      (Z × SU2Model) _ _ H _ IX X _ C' C (totalChart C) id ∞ (sectionMap s) hs hC'C
    exact @ContMDiff.comp ℝ _ Z _ _ Z _ I M hTop (Z × SU2Model) _ _ H _ IX X _
      (Z × SU2Model) _ _ H _ IX X _ C' (totalChart C) (totalChart C')
      (sectionMap s) ∞ id (hTotal C C' hCC') hs'
  have hSections (s : ∀ q : M, V q) : SectionSmooth B s ↔ SectionSmooth A s :=
    ⟨hSection B A hBA hAB s, hSection A B hAB hBA s⟩
  let dId (q : M) : Z →L[ℝ] Z :=
    @mfderiv ℝ _ Z _ _ Z _ I M hTop B Z _ _ Z _ I M hTop A id q
  let nativeDeriv (C : ChartedSpace Z M) (f : M → ℂ) (q : M) : Z →L[ℝ] ℂ :=
    @mfderiv ℝ _ Z _ _ Z _ I M hTop C ℂ _ _ ℂ _ 𝓘(ℝ,ℂ) ℂ _ _ f q
  let scalarRead (C : ChartedSpace Z M) (f : M → ℂ) (q : M) (z : Z) : ℂ :=
    letI := C
    mvfderiv I f q z
  have hABDiff (q : M) := @ContMDiff.mdifferentiableAt ℝ _ Z _ _ Z _ I M hTop A
    Z _ _ Z _ I M hTop B id q ∞ hAB (by simp)
  have hBADiff (q : M) := @ContMDiff.mdifferentiableAt ℝ _ Z _ _ Z _ I M hTop B
    Z _ _ Z _ I M hTop A id q ∞ hBA (by simp)
  have hScalar (f : M → ℂ) (q : M) (z : Z) :
      scalarRead B f q z = scalarRead A f q (dId q z) := by
    have hNative : nativeDeriv B f q = (nativeDeriv A f q).comp (dId q) := by
      by_cases hf : @MDifferentiableAt ℝ _ Z _ _ Z _ I M hTop A
          ℂ _ _ ℂ _ 𝓘(ℝ,ℂ) ℂ _ _ f q
      · exact @mfderiv_comp ℝ _ Z _ _ Z _ I M hTop B Z _ _ Z _ I M hTop A
          ℂ _ _ ℂ _ 𝓘(ℝ,ℂ) ℂ _ _ id q f hf (hBADiff q)
      · have hfB : ¬ @MDifferentiableAt ℝ _ Z _ _ Z _ I M hTop B
            ℂ _ _ ℂ _ 𝓘(ℝ,ℂ) ℂ _ _ f q := fun hm =>
          hf (@MDifferentiableAt.comp ℝ _ Z _ _ Z _ I M hTop A Z _ _ Z _ I M hTop B
            ℂ _ _ ℂ _ 𝓘(ℝ,ℂ) ℂ _ _ id q f hm (hABDiff q))
        have hZeroA : nativeDeriv A f q = 0 :=
          @mfderiv_zero_of_not_mdifferentiableAt ℝ _ Z _ _ Z _ I M hTop A
            ℂ _ _ ℂ _ 𝓘(ℝ,ℂ) ℂ _ _ f q hf
        have hZeroB : nativeDeriv B f q = 0 :=
          @mfderiv_zero_of_not_mdifferentiableAt ℝ _ Z _ _ Z _ I M hTop B
            ℂ _ _ ℂ _ 𝓘(ℝ,ℂ) ℂ _ _ f q hfB
        rw [hZeroA, hZeroB, ContinuousLinearMap.zero_comp]
    exact congrArg (fun L : Z →L[ℝ] ℂ => NormedSpace.fromTangentSpace (𝕜 := ℝ) (f q) (L z)) hNative
  have hRead (s : ∀ q : M, V q) (q : M) (z : Z) :
      read B D' s q z = read A D s q (dId q z) := hTransport s q z
  obtain ⟨hComplex, hHermitian, hDeterminant⟩ := hCompatibility
  refine ⟨D', hD', ?_, hRead⟩
  refine ⟨?_, ?_, ?_⟩
  · intro f s hf hs q z
    have hfA := @ContMDiff.comp ℝ _ Z _ _ Z _ I M hTop Z _ _ Z _ I M hTop
      ℂ _ _ ℂ _ 𝓘(ℝ,ℂ) ℂ _ A B _ id ∞ f hf hAB
    change read B D' (fun p => f p • s p) q z =
      f q • read B D' s q z + (scalarRead B f q z) • s q
    rw [hRead, hRead, hScalar]
    exact hComplex f s hfA ((hSections s).mp hs) q (dId q z)
  · intro s t hs ht q z
    change scalarRead B (fun p => inner ℂ (s p) (t p)) q z =
      inner ℂ (read B D' s q z) (t q) + inner ℂ (s q) (read B D' t q z)
    rw [hScalar, hRead, hRead]
    exact hHermitian s t ((hSections s).mp hs) ((hSections t).mp ht) q (dId q z)
  · intro s t hs ht q z
    change scalarRead B (fun p => determinant p ![s p, t p]) q z =
      determinant q ![read B D' s q z, t q] + determinant q ![s q, read B D' t q z]
    rw [hScalar, hRead, hRead]
    exact hDeterminant s t ((hSections s).mp hs) ((hSections t).mp ht) q (dId q z)

#print axioms the_same_smooth_su2_derivative_keeps_the_actual_complex_hermitian_and_determinant_rows

end KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalSU2DerivativeKeepsItsThreeCompatibilityRows
