import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameAtlasHasBorelFramesOnEveryOpenSubtype
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasPreservesItsActualAmbientOrientation
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletionMapsStaySmoothOnTheSameAtlas

noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff _root_.Topology
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletionHasItsActualBorelTangentFrames

/-- The same completion admits preferred tangent-frame reads on its literal
open complement, with the old orientation pulled back by the identity. -/
theorem the_same_actual_completion_has_borel_tangent_frame_reads :
    ∀ (K : Representative) (d : ImmersedDisk K) (G : Completion.Geometry d),
      ∃ G' : Completion.Geometry d,
        G'.ambientCharts.atlas = G.ambientCharts.atlas ∧
        G'.surfaceCharts = G.surfaceCharts ∧
        HEq G'.surfaceOrientation G.surfaceOrientation ∧
        G'.complementOpen = G.complementOpen ∧
        (∀ (p : Completion.Ambient d) (v : Fin 4 → Model 4),
          @SmoothOrientation.topForm 4 (Completion.Ambient d) _ G'.ambientCharts
            G'.ambientOrientation p v =
            @SmoothOrientation.topForm 4 (Completion.Ambient d) _ G.ambientCharts
              G.ambientOrientation p
              (fun i => (@mfderiv ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4)
                (Completion.Ambient d) _ G'.ambientCharts
                (Model 4) _ _ (Model 4) _ (𝓡 4)
                (Completion.Ambient d) _ G.ambientCharts id p) (v i))) ∧
        let P := ASDGeometry.Complement G'
        letI := G'.ambientCharts
        letI := G'.ambientManifold
        let E := Model 4
        let T := TangentSpace (𝓡 4) (M := P)
        let L := E →L[ℝ] E
        ∀ a : P,
          @Measurable P L (borel P) (borel L)
            (fun q => ((trivializationAt E T q).continuousLinearMapAt ℝ q).comp
              ((trivializationAt E T a).symmL ℝ q)) ∧
          @Measurable P L (borel P) (borel L)
            (fun q => ((trivializationAt E T a).continuousLinearMapAt ℝ q).comp
              ((trivializationAt E T q).symmL ℝ q)) := by
  intro K d G
  let X := Completion.Ambient d
  let E := Model 4
  let I := 𝓡 4
  let A := G.ambientCharts
  letI : SecondCountableTopology X := G.ambientSecondCountable
  letI : Nonempty X :=
    ⟨Completion.outerOpenEnd d (K (1 : Circle), ⟨1, by change (0 : ℝ) < 1; norm_num⟩)⟩
  obtain ⟨B, hB, hAtlas, _, hOpenReads⟩ :=
    OriginalASDTheSameAtlasHasBorelFramesOnEveryOpenSubtype.the_same_atlas_supplies_borel_tangent_reads_on_every_actual_open_subtype
      X A G.ambientManifold
  obtain ⟨Ω, hΩ⟩ :=
    OriginalASDSameAtlasPreservesItsActualAmbientOrientation.the_same_smooth_atlas_preserves_the_actual_ambient_orientation
      X A B G.ambientManifold hB hAtlas G.ambientOrientation
  obtain ⟨hEmbedding, hCoreSmooth, hCoreImmersion, hOuterSeam, hInnerSeam,
    hOuterOpenEnd, hInnerOpenEnd⟩ :=
    OriginalASDCompletionMapsStaySmoothOnTheSameAtlas.the_original_completion_maps_stay_smooth_on_the_same_atlas
      K d G B hB hAtlas
  obtain ⟨e, he⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      X B A hB hAtlas.symm
  let e₀ := @Diffeomorph.toEquiv ℝ _ E _ _ E _ _ E _ E _ I I X _ B X _ A ∞ e
  have heId : (e₀ : X → X) = id :=
    congrArg (fun j : X ≃ X => (j : X → X)) he
  have hId : @ContMDiff ℝ _ E _ _ E _ I X _ B E _ _ E _ I X _ A ∞ id := by
    have h := @Diffeomorph.contMDiff_toFun ℝ _ E _ _ E _ _ E _ E _ I I X _ B X _ A ∞ e
    change @ContMDiff ℝ _ E _ _ E _ I X _ B E _ _ E _ I X _ A ∞ e₀ at h
    rwa [heId] at h
  let idDeriv (q : X) :=
    @mfderiv ℝ _ E _ _ E _ I X _ B E _ _ E _ I X _ A (id : X → X) q
  let coreDeriv (C : ChartedSpace E X) (p : GlobalBlowup d) :=
    @mfderiv ℝ _ E _ _ _ _ (𝓡∂ 4) (GlobalBlowup d) _ _
      E _ _ E _ I X _ C (Completion.ambientCore d) p
  -- The identity transports the new core derivative to the original one.
  have hCoreChain (p : GlobalBlowup d) :
      coreDeriv A p = (idDeriv (Completion.ambientCore d p)).comp (coreDeriv B p) :=
    @mfderiv_comp ℝ _ E _ _ _ _ (𝓡∂ 4) (GlobalBlowup d) _ _
      E _ _ E _ I X _ B E _ _ E _ I X _ A (Completion.ambientCore d) p id
      (@ContMDiff.mdifferentiableAt ℝ _ E _ _ E _ I X _ B E _ _ E _ I X _ A
        id (Completion.ambientCore d p) ∞ hId (by simp))
      (@ContMDiff.mdifferentiableAt ℝ _ E _ _ _ _ (𝓡∂ 4) (GlobalBlowup d) _ _
        E _ _ E _ I X _ B (Completion.ambientCore d) p ∞ hCoreSmooth (by simp))
  have hCorePositive :
      ∀ (p : GlobalBlowup d) (v : Fin 4 → TangentSpace (𝓡∂ 4) p),
        Completion.PositiveAmbientFrame d p v →
        0 < @SmoothOrientation.topForm 4 X _ B Ω (Completion.ambientCore d p)
          (fun i => coreDeriv B p (v i)) := by
    intro p v hv
    rw [hΩ]
    have hFrame :
        (fun i => idDeriv (Completion.ambientCore d p) (coreDeriv B p (v i))) =
          (fun i => coreDeriv A p (v i)) := by
      funext i
      exact (congrArg (fun L : E →L[ℝ] E => L (v i)) (hCoreChain p)).symm
    change 0 < @SmoothOrientation.topForm 4 X _ A G.ambientOrientation
      (Completion.ambientCore d p)
      (fun i => idDeriv (Completion.ambientCore d p) (coreDeriv B p (v i)))
    rw [hFrame]
    exact G.ambientOrientation_core p v hv
  let G' : Completion.Geometry d :=
    { G with
      ambientCharts := B
      ambientManifold := hB
      surfaceEmbedding := hEmbedding
      ambientOrientation := Ω
      ambientCore_smooth := hCoreSmooth
      ambientCore_immersion := hCoreImmersion
      outerSeam_immersion := hOuterSeam
      innerSeam_immersion := hInnerSeam
      outerOpenEnd_immersion := hOuterOpenEnd
      innerOpenEnd_immersion := hInnerOpenEnd
      ambientOrientation_core := hCorePositive }
  refine ⟨G', hAtlas, rfl, HEq.rfl, rfl, hΩ, ?_⟩
  letI := B
  letI := hB
  exact hOpenReads G'.complementOpen

#print axioms the_same_actual_completion_has_borel_tangent_frame_reads
end KnotHolonomy.ProofExecution20261113.OriginalASDCompletionHasItsActualBorelTangentFrames
