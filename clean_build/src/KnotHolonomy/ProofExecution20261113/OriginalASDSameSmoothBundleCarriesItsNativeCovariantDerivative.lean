import KnotHolonomy.FullContracts20261013.ASDSectors
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
open Bundle Filter Manifold Set
open scoped Manifold ContDiff _root_.Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameSmoothBundleCarriesItsNativeCovariantDerivative
universe u v w

/-- Transport the same native covariant derivative through the identity
between two chart selectors for the same smooth atlas. -/
theorem the_same_smooth_bundle_keeps_its_actual_covariant_derivative :
    ∀ (M : Type u) [hTop : TopologicalSpace M]
      (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type v)
      [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
      [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V],
      let Z := Model 4
      let I := 𝓡 4
      ∀ (A B : ChartedSpace Z M)
        (hA : letI := A; IsManifold I ∞ M)
        (hB : letI := B; IsManifold I ∞ M),
        B.atlas = A.atlas →
        let Cov := fun C : ChartedSpace Z M =>
          @CovariantDerivative ℝ _ Z _ _ Z _ I M hTop C F _ _ V _ _ _ _ _ _ _
        let Smooth := fun (C : ChartedSpace Z M) (h : letI := C; IsManifold I ∞ M) (D : Cov C) =>
          letI := C
          letI := h
          CovariantDerivative.ContMDiffCovariantDerivative D ∞
        ∀ D : Cov A, Smooth A hA D →
          ∃ D' : Cov B, Smooth B hB D' ∧
            ∀ (s : ∀ q, V q) (p : M) (z : Z),
              (@CovariantDerivative.toFun ℝ _ Z _ _ Z _ I M hTop B F _ _ V _ _ _ _ _ _ _ D' s p) z =
                (@CovariantDerivative.toFun ℝ _ Z _ _ Z _ I M hTop A F _ _ V _ _ _ _ _ _ _ D s p)
                  ((@mfderiv ℝ _ Z _ _ Z _ I M hTop B Z _ _ Z _ I M hTop A id p) z) := by
  intro M hTop F _ _ V _ _ _ _ _ Z I A B hA hB hAtlas Cov Smooth D hD
  let X := TotalSpace F V
  let H := ModelProd Z F
  let IX := I.prod 𝓘(ℝ,F)
  let totalChart (C : ChartedSpace Z M) : ChartedSpace H X := by
    letI := C
    infer_instance
  have baseIdentity (C C' : ChartedSpace Z M)
      (hC : letI := C; IsManifold I ∞ M) (hCC' : C'.atlas = C.atlas) :
      @ContMDiff ℝ _ Z _ _ Z _ I M hTop C Z _ _ Z _ I M hTop C' ∞ id := by
    obtain ⟨e, he⟩ :=
      OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
        M C C' hC hCC'
    let e₀ := @Diffeomorph.toEquiv ℝ _ Z _ _ Z _ _ Z _ Z _ I I M hTop C M hTop C' ∞ e
    have heId : (e₀ : M → M) = id :=
      congrArg (fun j : M ≃ M => (j : M → M)) he
    have h := @Diffeomorph.contMDiff_toFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I M hTop C M hTop C' ∞ e
    change @ContMDiff ℝ _ Z _ _ Z _ I M hTop C Z _ _ Z _ I M hTop C' ∞ e₀ at h
    rwa [heId] at h
  have hAB := baseIdentity A B hA hAtlas
  have hBA := baseIdentity B A hB hAtlas.symm
  have hABDiff (p : M) :=
    @ContMDiff.mdifferentiableAt ℝ _ Z _ _ Z _ I M hTop A
      Z _ _ Z _ I M hTop B id p ∞ hAB (by simp)
  have hBADiff (p : M) :=
    @ContMDiff.mdifferentiableAt ℝ _ Z _ _ Z _ I M hTop B
      Z _ _ Z _ I M hTop A id p ∞ hBA (by simp)
  -- The identity on the total space changes only the base coordinate.
  have hTotalBA : @ContMDiff ℝ _ (Z × F) _ _ H _ IX X _ (totalChart B)
      (Z × F) _ _ H _ IX X _ (totalChart A) ∞ id := by
    intro x
    have hAt := (@Bundle.contMDiffAt_totalSpace ∞ ℝ M F X V _ _ _ _ _
      Z _ _ Z _ I (Z × F) _ _ H _ IX _ (totalChart B) hTop B _ id x).mp
      (@contMDiffAt_id ℝ _ (Z × F) _ _ H _ IX X _ (totalChart B) x ∞)
    refine (@Bundle.contMDiffAt_totalSpace ∞ ℝ M F X V _ _ _ _ _
      Z _ _ Z _ I (Z × F) _ _ H _ IX _ (totalChart B) hTop A _ id x).mpr ⟨?_, hAt.2⟩
    exact @ContMDiffAt.comp ℝ _ (Z × F) _ _ H _ IX X _
      Z _ _ Z _ I M hTop Z _ _ Z _ I M hTop (totalChart B) B A
      (TotalSpace.proj : X → M) ∞ id x (hBA x.proj) hAt.1
  let sectionMap (s : (q : M) → V q) (q : M) : X := ⟨q, s q⟩
  have sectionDiffOld (s : (q : M) → V q) (p : M)
      (hs : @MDifferentiableAt ℝ _ Z _ _ Z _ I M hTop B
        (Z × F) _ _ H _ IX X _ (totalChart B) (sectionMap s) p) :
      @MDifferentiableAt ℝ _ Z _ _ Z _ I M hTop A
        (Z × F) _ _ H _ IX X _ (totalChart A) (sectionMap s) p := by
    have hs' := @MDifferentiableAt.comp ℝ _ Z _ _ Z _ I M hTop A Z _ _ Z _ I M hTop B
      (Z × F) _ _ H _ IX X _ (totalChart B) id p (sectionMap s) hs (hABDiff p)
    have ht := @ContMDiff.mdifferentiableAt ℝ _ (Z × F) _ _ H _ IX X _ (totalChart B)
      (Z × F) _ _ H _ IX X _ (totalChart A) id (sectionMap s p) ∞ hTotalBA (by simp)
    exact @MDifferentiableAt.comp ℝ _ Z _ _ Z _ I M hTop A
      (Z × F) _ _ H _ IX X _ (totalChart B) (Z × F) _ _ H _ IX X _ (totalChart A)
      (sectionMap s) p id ht hs'
  have sectionSmoothOld (s : (q : M) → V q)
      (hs : @ContMDiff ℝ _ Z _ _ Z _ I M hTop B
        (Z × F) _ _ H _ IX X _ (totalChart B) ∞ (sectionMap s)) :
      @ContMDiff ℝ _ Z _ _ Z _ I M hTop A
        (Z × F) _ _ H _ IX X _ (totalChart A) ∞ (sectionMap s) := by
    have hs' := @ContMDiff.comp ℝ _ Z _ _ Z _ I M hTop Z _ _ Z _ I M hTop
      (Z × F) _ _ H _ IX X _ A B (totalChart B) id ∞ (sectionMap s) hs hAB
    exact @ContMDiff.comp ℝ _ Z _ _ Z _ I M hTop (Z × F) _ _ H _ IX X _
      (Z × F) _ _ H _ IX X _ A (totalChart B) (totalChart A) (sectionMap s) ∞ id hTotalBA hs'
  let T (C : ChartedSpace Z M) := @TangentSpace ℝ _ Z _ _ Z _ I M hTop C
  let dId (p : M) : T B p →L[ℝ] T A p :=
    @mfderiv ℝ _ Z _ _ Z _ I M hTop B Z _ _ Z _ I M hTop A id p
  let oldValue := @CovariantDerivative.toFun ℝ _ Z _ _ Z _ I M hTop A F _ _ V _ _ _ _ _ _ _ D
  let value (s : (q : M) → V q) (p : M) := (oldValue s p).comp (dId p)
  let realDeriv (C : ChartedSpace Z M) (g : M → ℝ) (p : M) : T C p →L[ℝ] ℝ :=
    @mfderiv ℝ _ Z _ _ Z _ I M hTop C ℝ _ _ ℝ _ 𝓘(ℝ,ℝ) ℝ _ _ g p
  have hOldCov :=
    @CovariantDerivative.isCovariantDerivativeOnUniv ℝ _ Z _ _ Z _ I M hTop A F _ _ V _ _ _ _ _ _ _ D
  have hCov : @IsCovariantDerivativeOn ℝ _ Z _ _ Z _ I M hTop B F _ _ V _ _ _ _ _ _ _ value univ := by
    constructor
    · intro s t p hs ht hp
      letI := A
      have h := hOldCov.add (sectionDiffOld s p hs) (sectionDiffOld t p ht) hp
      apply ContinuousLinearMap.ext
      intro z
      exact congrArg (fun L : T A p →L[ℝ] V p => L (dId p z)) h
    · intro s g p hs hg hp
      have hgA :=
        @MDifferentiableAt.comp ℝ _ Z _ _ Z _ I M hTop A Z _ _ Z _ I M hTop B
          ℝ _ _ ℝ _ 𝓘(ℝ,ℝ) ℝ _ _ id p g hg (hABDiff p)
      have hChain : realDeriv B g p = (realDeriv A g p).comp (dId p) :=
        @mfderiv_comp ℝ _ Z _ _ Z _ I M hTop B Z _ _ Z _ I M hTop A
          ℝ _ _ ℝ _ 𝓘(ℝ,ℝ) ℝ _ _ id p g hgA (hBADiff p)
      letI := A
      have h := hOldCov.leibniz (sectionDiffOld s p hs) hgA hp
      apply ContinuousLinearMap.ext
      intro z
      change oldValue (g • s) p (dId p z) =
        g p • oldValue s p (dId p z) + realDeriv B g p z • s p
      rw [hChain]
      exact congrArg (fun L : T A p →L[ℝ] V p => L (dId p z)) h
  let D' : Cov B :=
    @CovariantDerivative.mk ℝ _ Z _ _ Z _ I M hTop B F _ _ V _ _ _ _ _ _ _ value hCov
  refine ⟨D', ?_, fun _ _ _ => rfl⟩
  let L := Z →L[ℝ] F
  letI := B
  letI := hB
  constructor
  constructor
  intro s hs
  have hsB : @ContMDiff ℝ _ Z _ _ Z _ I M hTop B
      (Z × F) _ _ H _ IX X _ (totalChart B) ∞ (sectionMap s) := by
    simpa [contMDiffOn_univ] using hs
  have hsA := sectionSmoothOld s hsB
  have hSmoothA : letI := A; ContMDiff I (I.prod 𝓘(ℝ,L)) ∞
      (fun q => (⟨q, oldValue s q⟩ : TotalSpace L (fun p => T A p →L[ℝ] V p))) := by
    letI := A
    letI := hA
    have hProper : CovariantDerivative.ContMDiffCovariantDerivative D ∞ := hD
    have h := hProper.contMDiff.contMDiff (σ := s)
      (by simpa [contMDiffOn_univ] using hsA)
    simpa only [contMDiffOn_univ] using h
  let coords (C : ChartedSpace Z M) (hC : letI := C; IsManifold I ∞ M)
      (a q : M) (l : T C q →L[ℝ] V q) : L :=
    letI := C
    letI := hC
    ContinuousLinearMap.inCoordinates Z (T C) F V a q a q l
  let tangentFrame (C : ChartedSpace Z M) (hC : letI := C; IsManifold I ∞ M) (p : M) :=
    letI := C
    letI := hC
    trivializationAt Z (T C) p
  let tangentForward (C : ChartedSpace Z M) (hC : letI := C; IsManifold I ∞ M) (a q : M) :=
    letI := C
    letI := hC
    (tangentFrame C hC a).continuousLinearMapAt ℝ q
  let tangentBack (C : ChartedSpace Z M) (hC : letI := C; IsManifold I ∞ M) (a q : M) :=
    letI := C
    letI := hC
    (tangentFrame C hC a).symmL ℝ q
  have hA1 : letI := A; IsManifold I 1 M := by
    letI := A
    letI := hA
    infer_instance
  let dRead :=
    @inTangentCoordinates ℝ _ Z _ _ Z _ _ Z _ I Z _ I M hTop B M hTop A
      (inferInstance : IsManifold I 1 M) hA1 M id id dId
  apply ContMDiff.contMDiffOn
  intro p
  apply (Bundle.contMDiffAt_section p).mpr
  change ContMDiffAt I 𝓘(ℝ,L) ∞ (fun q => coords B hB p q (value s q)) p
  have hOldRead : letI := A; ContMDiffAt I 𝓘(ℝ,L) ∞ (fun q => coords A hA p q (oldValue s q)) p := by
    letI := A
    exact (Bundle.contMDiffAt_section p).mp (hSmoothA p)
  have hReadA : ContMDiffAt I 𝓘(ℝ,L) ∞ (fun q => coords A hA p q (oldValue s q)) p :=
    @ContMDiffAt.comp ℝ _ Z _ _ Z _ I M hTop Z _ _ Z _ I M hTop
      L _ _ L _ 𝓘(ℝ,L) L _ B A _ id ∞
      (fun q => coords A hA p q (oldValue s q)) p hOldRead (hBA p)
  have hReadD : ContMDiffAt I 𝓘(ℝ,Z →L[ℝ] Z) ∞ (dRead p) p :=
    @ContMDiffAt.mfderiv_const ℝ _ ∞ ∞ Z _ _ Z _ I M hTop B Z _ _ Z _ I M hTop A
      (inferInstance : IsManifold I 1 M) hA1 p id (hBA p) (by simp)
  have hComposition :=
    ((ContinuousLinearMap.compL ℝ Z Z F).contDiff.contMDiff.contMDiffAt.comp p hReadA).clm_apply hReadD
  apply hComposition.congr_of_eventuallyEq
  have hMem : p ∈ (tangentFrame A hA p).baseSet := by
    letI := A
    letI := hA
    exact mem_baseSet_trivializationAt Z (T A) p
  filter_upwards [(tangentFrame A hA p).open_baseSet.mem_nhds hMem] with q hq
  apply ContinuousLinearMap.ext
  intro z
  let e := trivializationAt F V p
  change e.continuousLinearMapAt ℝ q (oldValue s q (dId q (tangentBack B hB p q z))) =
    e.continuousLinearMapAt ℝ q (oldValue s q
      (tangentBack A hA p q (tangentForward A hA p q (dId q (tangentBack B hB p q z)))))
  have hCancel (y : T A q) : tangentBack A hA p q (tangentForward A hA p q y) = y := by
    letI := A
    letI := hA
    exact (tangentFrame A hA p).symmL_continuousLinearMapAt hq y
  rw [hCancel]

#print axioms the_same_smooth_bundle_keeps_its_actual_covariant_derivative
end KnotHolonomy.ProofExecution20261113.OriginalASDSameSmoothBundleCarriesItsNativeCovariantDerivative
