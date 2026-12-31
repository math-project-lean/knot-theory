import KnotHolonomy.FullContracts20261013.ASDSectors
import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff _root_.Topology
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenSU2ConnectionKeepsItsActualDerivative
universe u v

/-- A native connection and its three compatibility equations transfer through
both smooth directions of the literal identity on the same physical bundle. -/
private theorem connectionThroughSmoothIdentity :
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
        (@ContMDiff ℝ _ Z _ _ Z _ I M hTop A Z _ _ Z _ I M hTop B ∞ id) →
        (@ContMDiff ℝ _ Z _ _ Z _ I M hTop B Z _ _ Z _ I M hTop A ∞ id) →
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
  intro M hTop V _ _ _ _ _ _ _ determinant Z I A B hA hB hAB hBA
    Cov Smooth SectionSmooth read Compatible D hD hCompatibility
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
  have sectionDiffOld (s : (q : M) → V q) (p : M)
      (hs : @MDifferentiableAt ℝ _ Z _ _ Z _ I M hTop B
        (Z × SU2Model) _ _ H _ IX X _ (totalChart B) (sectionMap s) p) :
      @MDifferentiableAt ℝ _ Z _ _ Z _ I M hTop A
        (Z × SU2Model) _ _ H _ IX X _ (totalChart A) (sectionMap s) p := by
    have hs' := @MDifferentiableAt.comp ℝ _ Z _ _ Z _ I M hTop A Z _ _ Z _ I M hTop B
      (Z × SU2Model) _ _ H _ IX X _ (totalChart B) id p (sectionMap s) hs (hABDiff p)
    have ht := @ContMDiff.mdifferentiableAt ℝ _ (Z × SU2Model) _ _ H _ IX X _ (totalChart B)
      (Z × SU2Model) _ _ H _ IX X _ (totalChart A) id (sectionMap s p) ∞ (hTotal B A hBA) (by simp)
    exact @MDifferentiableAt.comp ℝ _ Z _ _ Z _ I M hTop A
      (Z × SU2Model) _ _ H _ IX X _ (totalChart B) (Z × SU2Model) _ _ H _ IX X _ (totalChart A)
      (sectionMap s) p id ht hs'
  have hNativeConnection : ∃ D' : Cov B, Smooth B hB D' ∧
      ∀ (s : ∀ q : M, V q) (p : M) (z : Z),
        read B D' s p z = read A D s p (dId p z) := by
    let T (C : ChartedSpace Z M) := @TangentSpace ℝ _ Z _ _ Z _ I M hTop C
    let oldValue := @CovariantDerivative.toFun ℝ _ Z _ _ Z _ I M hTop A SU2Model _ _ V _ _ _ _ _ _ _ D
    let value (s : (q : M) → V q) (p : M) := (oldValue s p).comp (dId p)
    let realDeriv (C : ChartedSpace Z M) (g : M → ℝ) (p : M) : T C p →L[ℝ] ℝ :=
      @mfderiv ℝ _ Z _ _ Z _ I M hTop C ℝ _ _ ℝ _ 𝓘(ℝ,ℝ) ℝ _ _ g p
    have hOldCov :=
      @CovariantDerivative.isCovariantDerivativeOnUniv ℝ _ Z _ _ Z _ I M hTop A SU2Model _ _ V _ _ _ _ _ _ _ D
    have hCov : @IsCovariantDerivativeOn ℝ _ Z _ _ Z _ I M hTop B SU2Model _ _ V _ _ _ _ _ _ _ value univ := by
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
      @CovariantDerivative.mk ℝ _ Z _ _ Z _ I M hTop B SU2Model _ _ V _ _ _ _ _ _ _ value hCov
    refine ⟨D', ?_, fun _ _ _ => rfl⟩
    let L := Z →L[ℝ] SU2Model
    letI := B
    letI := hB
    constructor
    constructor
    intro s hs
    have hsB : @ContMDiff ℝ _ Z _ _ Z _ I M hTop B
        (Z × SU2Model) _ _ H _ IX X _ (totalChart B) ∞ (sectionMap s) := by
      simpa [contMDiffOn_univ] using hs
    have hsA := (hSections s).mp hsB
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
      ContinuousLinearMap.inCoordinates Z (T C) SU2Model V a q a q l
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
      ((ContinuousLinearMap.compL ℝ Z Z SU2Model).contDiff.contMDiff.contMDiffAt.comp p hReadA).clm_apply hReadD
    apply hComposition.congr_of_eventuallyEq
    have hMem : p ∈ (tangentFrame A hA p).baseSet := by
      letI := A
      letI := hA
      exact mem_baseSet_trivializationAt Z (T A) p
    filter_upwards [(tangentFrame A hA p).open_baseSet.mem_nhds hMem] with q hq
    apply ContinuousLinearMap.ext
    intro z
    let e := trivializationAt SU2Model V p
    change e.continuousLinearMapAt ℝ q (oldValue s q (dId q (tangentBack B hB p q z))) =
      e.continuousLinearMapAt ℝ q (oldValue s q
        (tangentBack A hA p q (tangentForward A hA p q (dId q (tangentBack B hB p q z)))))
    have hCancel (y : T A q) : tangentBack A hA p q (tangentForward A hA p q y) = y := by
      letI := A
      letI := hA
      exact (tangentFrame A hA p).symmL_continuousLinearMapAt hq y
    rw [hCancel]
  obtain ⟨D', hD', hTransport⟩ := hNativeConnection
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

/-- Restrict the ambient change of preferred charts to the given open subtype,
and transport the same physical SU(2) connection through its literal identity. -/
theorem the_same_actual_open_su2_connection_keeps_the_native_derivative_and_compatibility :
    ∀ (Mbase : Type u) [hBase : TopologicalSpace Mbase],
      let Z := Model 4
      let I := 𝓡 4
      ∀ (A0 B0 : ChartedSpace Z Mbase) (U : Opens Mbase)
        (hA0 : letI := A0; IsManifold I ∞ Mbase)
        (hB0 : letI := B0; IsManifold I ∞ Mbase),
        B0.atlas = A0.atlas →
        let M : Type u := U
        let hTop : TopologicalSpace M := inferInstanceAs (TopologicalSpace U)
        let A : ChartedSpace Z M := @TopologicalSpace.Opens.instChartedSpace Z Mbase _ hBase A0 U
        let B : ChartedSpace Z M := @TopologicalSpace.Opens.instChartedSpace Z Mbase _ hBase B0 U
        let hA : letI := A; IsManifold I ∞ M := by
          letI : ChartedSpace Z Mbase := A0
          letI : IsManifold I ∞ Mbase := hA0
          letI : ChartedSpace Z M := A
          exact inferInstance
        let hB : letI := B; IsManifold I ∞ M := by
          letI : ChartedSpace Z Mbase := B0
          letI : IsManifold I ∞ Mbase := hB0
          letI : ChartedSpace Z M := B
          exact inferInstance
        ∀ (V : M → Type v)
          [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℂ (V q)]
          [∀ q, NormedSpace ℝ (V q)] [∀ q, IsScalarTower ℝ ℂ (V q)]
          [TopologicalSpace (TotalSpace SU2Model V)] [FiberBundle SU2Model V]
          [VectorBundle ℝ SU2Model V]
          (determinant : ∀ q, ContinuousAlternatingMap ℂ (V q) ℂ (Fin 2)),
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
  intro Mbase hBase Z I A0 B0 U hA0 hB0 hAtlas M hTop A B hA hB
  letI : TopologicalSpace M := hTop
  intro V _ _ _ _ _ _ _ determinant Cov Smooth SectionSmooth read Compatible D hD hCompatibility
  obtain ⟨e, he, _⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      Mbase A0 B0 U hA0 hB0 hAtlas
  have hAB : @ContMDiff ℝ _ Z _ _ Z _ I M hTop A Z _ _ Z _ I M hTop B ∞ id := by
    have h := @Diffeomorph.contMDiff_invFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I M hTop B M hTop A ∞ e
    rw [he] at h
    exact h
  have hBA : @ContMDiff ℝ _ Z _ _ Z _ I M hTop B Z _ _ Z _ I M hTop A ∞ id := by
    have h := @Diffeomorph.contMDiff_toFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I M hTop B M hTop A ∞ e
    rw [he] at h
    exact h
  exact connectionThroughSmoothIdentity M V determinant A B hA hB hAB hBA D hD hCompatibility

#print axioms the_same_actual_open_su2_connection_keeps_the_native_derivative_and_compatibility

end KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenSU2ConnectionKeepsItsActualDerivative
