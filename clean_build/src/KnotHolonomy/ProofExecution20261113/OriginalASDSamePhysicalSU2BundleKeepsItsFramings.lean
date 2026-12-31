import KnotHolonomy.FullContracts20261013.ASDSectors
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalSU2BundleKeepsItsFramings
universe u

/-- Changing the base chart selector preserves the fixed Hermitian fibers,
determinant and physical end framings. -/
theorem the_same_actual_framed_su2_bundle_keeps_its_physical_data :
    ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (E : FramedSU2Bundle.{u} d G),
      G'.ambientCharts.atlas = G.ambientCharts.atlas →
      ∃ E' : FramedSU2Bundle.{u} d G',
        let M := Completion.Ambient d
        let A := G.ambientCharts
        let B := G'.ambientCharts
        let outer := Completion.outerEnd d
        let inner := Completion.innerEndMap d
        let oldBundle := @FramedSU2BundleData.bundle M _ A outer inner E
        let newBundle := @FramedSU2BundleData.bundle M _ B outer inner E'
        @NativeSU2Bundle.Fiber M _ B newBundle = @NativeSU2Bundle.Fiber M _ A oldBundle ∧
        HEq (@NativeSU2Bundle.normedFiber M _ B newBundle)
          (@NativeSU2Bundle.normedFiber M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.hermitianFiber M _ B newBundle)
          (@NativeSU2Bundle.hermitianFiber M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.realNormedFiber M _ B newBundle)
          (@NativeSU2Bundle.realNormedFiber M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.scalarTower M _ B newBundle)
          (@NativeSU2Bundle.scalarTower M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.totalTopology M _ B newBundle)
          (@NativeSU2Bundle.totalTopology M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.fiberBundle M _ B newBundle)
          (@NativeSU2Bundle.fiberBundle M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.complexVectorBundle M _ B newBundle)
          (@NativeSU2Bundle.complexVectorBundle M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.realVectorBundle M _ B newBundle)
          (@NativeSU2Bundle.realVectorBundle M _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.determinant M _ B newBundle)
          (@NativeSU2Bundle.determinant M _ A oldBundle) ∧
        HEq (@FramedSU2BundleData.outer M _ B outer inner E') (@FramedSU2BundleData.outer M _ A outer inner E) ∧
        HEq (@FramedSU2BundleData.inner M _ B outer inner E') (@FramedSU2BundleData.inner M _ A outer inner E) := by
  intro K d G G' E hAtlas
  let M := Completion.Ambient d
  let W := Model 4
  let I := 𝓡 4
  let A := G.ambientCharts
  let B := G'.ambientCharts
  letI := A
  let N := E.bundle
  let F := N.Fiber
  letI := N.normedFiber
  letI := N.hermitianFiber
  letI := N.realNormedFiber
  letI := N.scalarTower
  letI := N.totalTopology
  letI := N.fiberBundle
  letI := N.complexVectorBundle
  letI := N.realVectorBundle
  let V := SU2Model
  let X := TotalSpace V F
  let H := ModelProd W V
  let IX := I.prod 𝓘(ℝ,V)
  let totalChart (C : ChartedSpace W M) : ChartedSpace H X := by
    letI := C
    infer_instance
  have baseIdentity (C D : ChartedSpace W M)
      (hC : letI := C; IsManifold I ∞ M) (hCD : D.atlas = C.atlas) :
      @ContMDiff ℝ _ W _ _ W _ I M _ C W _ _ W _ I M _ D ∞ id := by
    obtain ⟨e, he⟩ :=
      OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
        M C D hC hCD
    let e₀ := @Diffeomorph.toEquiv ℝ _ W _ _ W _ _ W _ W _ I I M _ C M _ D ∞ e
    have heId : (e₀ : M → M) = id :=
      congrArg (fun j : M ≃ M => (j : M → M)) he
    have h := @Diffeomorph.contMDiff_toFun ℝ _ W _ _ W _ _ W _ W _ I I M _ C M _ D ∞ e
    change @ContMDiff ℝ _ W _ _ W _ I M _ C W _ _ W _ I M _ D ∞ e₀ at h
    rwa [heId] at h
  have hAB := baseIdentity A B G.ambientManifold hAtlas
  have hBA := baseIdentity B A G'.ambientManifold hAtlas.symm
  -- The ordinary bundle transition already uses the same two trivializations.
  have hBundleSmooth : letI := B; ContMDiffVectorBundle ∞ V F I := by
    letI := B
    constructor
    intro t t' _ _
    let O := t.baseSet ∩ t'.baseSet
    let L := V →L[ℝ] V
    let transition (p : M) : L := t.coordChangeL ℝ t' p
    have hTransition : letI := A; ContMDiffOn I 𝓘(ℝ,L) ∞ transition O := by
      letI := A
      exact N.smoothVectorBundle.contMDiffOn_coordChangeL t t'
    have hIdOn := @ContMDiff.contMDiffOn ℝ _ W _ _ W _ I M _ B
      W _ _ W _ I M _ A id O ∞ hBA
    exact @ContMDiffOn.comp ℝ _ W _ _ W _ I M _
      W _ _ W _ I M _ L _ _ L _ 𝓘(ℝ,L) L _ B A _ id O ∞ O transition
      hTransition hIdOn (fun _ h => h)
  -- In total space, the fiber coordinate is literally the same function.
  have totalIdentity (C D : ChartedSpace W M)
      (hCD : @ContMDiff ℝ _ W _ _ W _ I M _ C W _ _ W _ I M _ D ∞ id) :
      @ContMDiff ℝ _ (W × V) _ _ H _ IX X _ (totalChart C)
        (W × V) _ _ H _ IX X _ (totalChart D) ∞ id := by
    intro x
    have hAt := (@Bundle.contMDiffAt_totalSpace ∞ ℝ M V X F _ _ _ _ _
      W _ _ W _ I (W × V) _ _ H _ IX _ (totalChart C) _ C _ id x).mp
      (@contMDiffAt_id ℝ _ (W × V) _ _ H _ IX X _ (totalChart C) x ∞)
    refine (@Bundle.contMDiffAt_totalSpace ∞ ℝ M V X F _ _ _ _ _
      W _ _ W _ I (W × V) _ _ H _ IX _ (totalChart C) _ D _ id x).mpr ⟨?_, hAt.2⟩
    exact @ContMDiffAt.comp ℝ _ (W × V) _ _ H _ IX X _
      W _ _ W _ I M _ W _ _ W _ I M _ (totalChart C) C D
      (TotalSpace.proj : X → M) ∞ id x (hCD x.proj) hAt.1
  have hTotalBA := totalIdentity B A hBA
  let normSquare (p : X) : ℝ := ‖p.snd‖ ^ 2
  have hNorm : letI := B; ContMDiff IX 𝓘(ℝ,ℝ) ∞ normSquare :=
    @ContMDiff.comp ℝ _ (W × V) _ _ H _ IX X _
      (W × V) _ _ H _ IX X _ ℝ _ _ ℝ _ 𝓘(ℝ,ℝ) ℝ _
      (totalChart B) (totalChart A) _ id ∞ normSquare N.normSquare_smooth hTotalBA
  let sectionMap (s : (q : M) → F q) (q : M) : X := ⟨q, s q⟩
  have sectionOld (s : (q : M) → F q)
      (hs : @ContMDiff ℝ _ W _ _ W _ I M _ B
        (W × V) _ _ H _ IX X _ (totalChart B) ∞ (sectionMap s)) :
      @ContMDiff ℝ _ W _ _ W _ I M _ A
        (W × V) _ _ H _ IX X _ (totalChart A) ∞ (sectionMap s) := by
    have hs' : @ContMDiff ℝ _ W _ _ W _ I M _ A
        (W × V) _ _ H _ IX X _ (totalChart B) ∞ (sectionMap s) :=
      @ContMDiff.comp ℝ _ W _ _ W _ I M _ W _ _ W _ I M _
        (W × V) _ _ H _ IX X _ A B (totalChart B) id ∞ (sectionMap s) hs hAB
    exact @ContMDiff.comp ℝ _ W _ _ W _ I M _ (W × V) _ _ H _ IX X _
      (W × V) _ _ H _ IX X _ A (totalChart B) (totalChart A) (sectionMap s) ∞ id hTotalBA hs'
  have hDet : letI := B; ∀ (σ τ : (q : M) → F q),
      ContMDiff I IX ∞ (sectionMap σ) → ContMDiff I IX ∞ (sectionMap τ) →
      ContMDiff I 𝓘(ℝ,ℂ) ∞ (fun q => @NativeSU2Bundle.determinant M _ A N q ![σ q, τ q]) := by
    letI := B
    intro σ τ hσ hτ
    have hOld := @NativeSU2Bundle.determinant_smooth M _ A N
      σ τ (sectionOld σ hσ) (sectionOld τ hτ)
    exact @ContMDiff.comp ℝ _ W _ _ W _ I M _ W _ _ W _ I M _
      ℂ _ _ ℂ _ 𝓘(ℝ,ℂ) ℂ _ B A _ id ∞ _ hOld hBA
  let N' : @NativeSU2Bundle.{u} M _ B :=
    @NativeSU2Bundle.mk.{u} M _ B F
      N.normedFiber N.hermitianFiber N.realNormedFiber N.scalarTower
      N.totalTopology N.fiberBundle N.complexVectorBundle N.realVectorBundle
      hBundleSmooth hNorm N.determinant N.determinant_nonzero N.determinant_normalized hDet
  let E' : FramedSU2Bundle.{u} d G' :=
    @FramedSU2BundleData.mk.{u} M _ B (Completion.outerEnd d) (Completion.innerEndMap d)
      N' E.outer E.inner E.outerLinear E.innerLinear E.outerAtlas E.innerAtlas
      E.outer_end E.inner_end E.outer_unitary E.inner_unitary E.outer_determinant E.inner_determinant
  exact ⟨E', rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl,
    HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

#print axioms the_same_actual_framed_su2_bundle_keeps_its_physical_data
end KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalSU2BundleKeepsItsFramings
