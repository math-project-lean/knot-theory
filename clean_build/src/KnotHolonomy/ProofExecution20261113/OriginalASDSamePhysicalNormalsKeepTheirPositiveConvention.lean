import KnotHolonomy.ProofExecution20261113.Original0306Assumption
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalNormalsKeepTheirPositiveConvention

private theorem surfaceForm_eq {P : Type} [TopologicalSpace P]
    (C C' : ChartedSpace (Model 2) P)
    (O : @SmoothOrientation 2 P _ C) (O' : @SmoothOrientation 2 P _ C')
    (hC : C' = C) (hO : HEq O' O) (p : P) (v : Fin 2 → Model 2) :
    @SmoothOrientation.topForm 2 P _ C' O' p v =
      @SmoothOrientation.topForm 2 P _ C O p v := by
  subst C'
  cases hO
  rfl

/-- Transport the two native normal-convention rows along the same physical
surface map and actual normal-coordinate charts. -/
theorem the_same_physical_normals_keep_their_positive_convention :
  ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
    (M : ASDGeometry.MetricData G) (M' : ASDGeometry.MetricData G'),
    let W := Completion.Ambient d
    let A := G.ambientCharts
    let B := G'.ambientCharts
    let Z := Model 4
    let dAmb := fun q : W =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) W _ B Z _ _ Z _ (𝓡 4) W _ A id q
    B.atlas = A.atlas →
    G'.surfaceCharts = G.surfaceCharts →
    HEq G'.surfaceOrientation G.surfaceOrientation →
    (∀ (p : W) (v : Fin 4 → Z),
      @SmoothOrientation.topForm 4 W _ B G'.ambientOrientation p v =
      @SmoothOrientation.topForm 4 W _ A G.ambientOrientation p (fun i => dAmb p (v i))) →
    (∀ s : Completion.Surface d, (M'.normalCharts s).chart = (M.normalCharts s).chart) →
    M'.normalConnections = M.normalConnections →
    ((∀ s : Completion.Surface d, ASDNormalConventions.PositiveNormalChartCondition G' (M'.normalCharts s)) ↔
      (∀ s : Completion.Surface d, ASDNormalConventions.PositiveNormalChartCondition G (M.normalCharts s))) ∧
    (ASDNormalConventions.NormalConnectionCompatibility G' M' ↔
      ASDNormalConventions.NormalConnectionCompatibility G M) := by
  intro K d G G' M M' W A B Z dAmb hAtlas hSurface hSurfaceO hAmbient hCharts hConnections
  let P := Completion.Surface d
  let U := Model 2
  let C := G.surfaceCharts
  let C' := G'.surfaceCharts
  let f := Completion.surfaceMap d
  obtain ⟨ambient, hAmbientId⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      W A B G.ambientManifold hAtlas
  have hBA : @ContMDiff ℝ _ Z _ _ Z _ (𝓡 4) W _ B Z _ _ Z _ (𝓡 4) W _ A ∞ id := by
    have h := @Diffeomorph.contMDiff_invFun ℝ _ Z _ _ Z _ _ Z _ Z _
      (𝓡 4) (𝓡 4) W _ A W _ B ∞ ambient
    rw [hAmbientId] at h
    exact h
  have hIdDiff (q : W) :
      @MDifferentiableAt ℝ _ Z _ _ Z _ (𝓡 4) W _ B Z _ _ Z _ (𝓡 4) W _ A id q :=
    @ContMDiff.mdifferentiableAt ℝ _ Z _ _ Z _ (𝓡 4) W _ B Z _ _ Z _ (𝓡 4) W _ A
      id q ∞ hBA (by simp)
  let tangentA (p : P) :=
    @mfderiv ℝ _ U _ _ U _ (𝓡 2) P _ C Z _ _ Z _ (𝓡 4) W _ A f p
  let tangentB (p : P) :=
    @mfderiv ℝ _ U _ _ U _ (𝓡 2) P _ C' Z _ _ Z _ (𝓡 4) W _ B f p
  have hTangent (p : P) (v : U) : dAmb (f p) (tangentB p v) = tangentA p v := by
    have hSmooth : @ContMDiff ℝ _ U _ _ U _ (𝓡 2) P _ C' Z _ _ Z _ (𝓡 4) W _ B ∞ f :=
      G'.surfaceEmbedding.isImmersion.contMDiff
    have hDiff := @ContMDiff.mdifferentiableAt ℝ _ U _ _ U _ (𝓡 2) P _ C' Z _ _ Z _ (𝓡 4) W _ B
      f p ∞ hSmooth (by simp)
    have hChain := @mfderiv_comp ℝ _ U _ _ U _ (𝓡 2) P _ C' Z _ _ Z _ (𝓡 4) W _ B
      Z _ _ Z _ (𝓡 4) W _ A f p id (hIdDiff (f p)) hDiff
    have h := (DFunLike.congr_fun hChain v).symm
    change dAmb (f p) (tangentB p v) =
      @mfderiv ℝ _ U _ _ U _ (𝓡 2) P _ C' Z _ _ Z _ (𝓡 4) W _ A f p v at h
    have hSame : C' = C := hSurface
    calc
      dAmb (f p) (tangentB p v) =
          @mfderiv ℝ _ U _ _ U _ (𝓡 2) P _ C' Z _ _ Z _ (𝓡 4) W _ A f p v := h
      _ = tangentA p v := by
        unfold tangentA
        rw [hSame]
  have hNormal (s p : P) (hp : f p ∈ (M'.normalCharts s).chart.target) (i : Fin 2) :
      dAmb (f p) (ASDNormalConventions.chartNormalFrame G' (M'.normalCharts s) p i) =
        ASDNormalConventions.chartNormalFrame G (M.normalCharts s) p i := by
    let c := (M.normalCharts s).chart
    let c' := (M'.normalCharts s).chart
    let z := c'.symm (f p)
    let v := EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val + 2, by omega⟩
    have hz : z ∈ c'.source := c'.map_target hp
    have hPoint : c' z = f p := c'.right_inv hp
    have hDiff : @MDifferentiableAt ℝ _ Z _ _ Z _ (𝓡 4) Z _ _
        Z _ _ Z _ (𝓡 4) W _ B (c' : Z → W) z := by
      let _ : ChartedSpace Z W := B
      exact (((M'.normalCharts s).smooth z hz).contMDiffAt (c'.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    have hChain := @mfderiv_comp ℝ _ Z _ _ Z _ (𝓡 4) Z _ _ Z _ _ Z _ (𝓡 4) W _ B
      Z _ _ Z _ (𝓡 4) W _ A (c' : Z → W) z id (hIdDiff (c' z)) hDiff
    have h := (DFunLike.congr_fun hChain v).symm
    change dAmb (c' z)
        (@mfderiv ℝ _ Z _ _ Z _ (𝓡 4) Z _ _ Z _ _ Z _ (𝓡 4) W _ B (c' : Z → W) z v) =
        @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) Z _ _ Z _ _ Z _ (𝓡 4) W _ A (c' : Z → W) z v at h
    rw [hPoint] at h
    change dAmb (f p)
        (@mfderiv ℝ _ Z _ _ Z _ (𝓡 4) Z _ _ Z _ _ Z _ (𝓡 4) W _ B (c' : Z → W) z v) =
        @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) Z _ _ Z _ _ Z _ (𝓡 4) W _ A (c : Z → W) (c.symm (f p)) v
    have hc : c' = c := hCharts s
    rwa [← hc]
  let ambientA (s p : P) (v : Fin 2 → U) : Fin 4 → Z :=
    ![tangentA p (v 0), tangentA p (v 1),
      ASDNormalConventions.chartNormalFrame G (M.normalCharts s) p 0,
      ASDNormalConventions.chartNormalFrame G (M.normalCharts s) p 1]
  let ambientB (s p : P) (v : Fin 2 → U) : Fin 4 → Z :=
    ![tangentB p (v 0), tangentB p (v 1),
      ASDNormalConventions.chartNormalFrame G' (M'.normalCharts s) p 0,
      ASDNormalConventions.chartNormalFrame G' (M'.normalCharts s) p 1]
  have hFrame (s p : P) (hp : f p ∈ (M'.normalCharts s).chart.target) (v : Fin 2 → U) :
      (fun i => dAmb (f p) (ambientB s p v i)) = ambientA s p v := by
    funext i
    fin_cases i <;> simp [ambientB, ambientA]
    · exact hTangent p (v 0)
    · exact hTangent p (v 1)
    · exact hNormal s p hp 0
    · exact hNormal s p hp 1
  have hTop (s p : P) (hp : f p ∈ (M'.normalCharts s).chart.target) (v : Fin 2 → U) :
      @SmoothOrientation.topForm 4 W _ B G'.ambientOrientation (f p) (ambientB s p v) =
        @SmoothOrientation.topForm 4 W _ A G.ambientOrientation (f p) (ambientA s p v) := by
    rw [hAmbient, hFrame s p hp]
  have hForm (p : P) (v : Fin 2 → U) :=
    surfaceForm_eq C C' G.surfaceOrientation G'.surfaceOrientation hSurface hSurfaceO p v
  constructor
  · unfold ASDNormalConventions.PositiveNormalChartCondition
    constructor
    · intro h s p hp v hv
      have hp' : f p ∈ (M'.normalCharts s).chart.target := by rwa [hCharts s]
      have hv' : 0 < @SmoothOrientation.topForm 2 P _ C' G'.surfaceOrientation p v := by
        rwa [hForm p v]
      change 0 < @SmoothOrientation.topForm 4 W _ A G.ambientOrientation (f p) (ambientA s p v)
      rw [← hTop s p hp' v]
      exact h s p hp' v hv'
    · intro h s p hp v hv
      have hpA : f p ∈ (M.normalCharts s).chart.target := by simpa only [hCharts s] using hp
      have hvA : 0 < @SmoothOrientation.topForm 2 P _ C G.surfaceOrientation p v := by
        rwa [← hForm p v]
      change 0 < @SmoothOrientation.topForm 4 W _ B G'.ambientOrientation (f p) (ambientB s p v)
      rw [hTop s p hp v]
      exact h s p hpA v hvA
  · unfold ASDNormalConventions.NormalConnectionCompatibility ASDNormalConventions.normalTransition
      ASDNormalConventions.baseTransition
    simp only [hCharts, hConnections]

#print axioms the_same_physical_normals_keep_their_positive_convention
end KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalNormalsKeepTheirPositiveConvention
