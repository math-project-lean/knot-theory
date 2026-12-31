import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms

noncomputable section
open Bundle Function Manifold Set
open scoped Manifold ContDiff Topology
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
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameAngularFormKeepsItsActualNormalModel
universe u

local macro "actualOpenInclusionInvertible" : term =>
  pure (Lean.mkIdent ((Lean.Name.mkNum
    `_private.KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms 0).append
    `KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms.complement_inclusion_has_invertible_derivative))

/-- Precompose the same angular one-form with the actual open-subtype identity
map's derivative. The original support, cutoff and normal-chart readout persist. -/
theorem the_same_angular_form_keeps_its_actual_normal_model :
    ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (M : ASDGeometry.MetricData G) (M' : ASDGeometry.MetricData G')
      (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
      (R : ASDReference.NormalReduction E) (R' : ASDReference.NormalReduction E')
      (cutoff : ℝ → ℝ)
      (eta : ASDGeometry.Complement G → Model 4 →L[ℝ] ℝ),
      G'.ambientCharts.atlas = G.ambientCharts.atlas →
      (∀ s : Completion.Surface d, (M'.normalCharts s).chart = (M.normalCharts s).chart) →
      M'.normalConnections = M.normalConnections →
      R'.neighborhood = R.neighborhood →
      ASDReference.AngularModelCondition E M R cutoff eta →
      ∃ eta' : ASDGeometry.Complement G' → Model 4 →L[ℝ] ℝ,
        ASDReference.AngularModelCondition E' M' R' cutoff eta' ∧
        let Z := Model 4
        let P := ASDGeometry.Complement G
        let P' := ASDGeometry.Complement G'
        ∀ q : P',
          eta' q = (eta q).comp
            (@mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
              (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
              (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q) := by
  intro K d G G' M M' E E' R R' cutoff eta hAtlas hCharts hConnections hNeighborhood hAngular
  let Z := Model 4
  let I := 𝓡 4
  let W := Completion.Ambient d
  let P := ASDGeometry.Complement G
  let P' := ASDGeometry.Complement G'
  let A := G.ambientCharts
  let B := G'.ambientCharts
  let D (q : P') : Z →L[ℝ] Z :=
    @mfderiv ℝ _ Z _ _ Z _ I P' (ASDGeometry.complementTopology G')
      (ASDGeometry.complementCharts G') Z _ _ Z _ I P (ASDGeometry.complementTopology G)
      (ASDGeometry.complementCharts G) (id : P' → P) q
  let IA (q : P) := @mfderiv ℝ _ Z _ _ Z _ I P (ASDGeometry.complementTopology G)
    (ASDGeometry.complementCharts G) Z _ _ Z _ I W _ A (Subtype.val : P → W) q
  let IB (q : P') := @mfderiv ℝ _ Z _ _ Z _ I P' (ASDGeometry.complementTopology G')
    (ASDGeometry.complementCharts G') Z _ _ Z _ I W _ B (Subtype.val : P' → W) q
  let J (p : W) := @mfderiv ℝ _ Z _ _ Z _ I W _ B Z _ _ Z _ I W _ A (id : W → W) p
  obtain ⟨ambient, hAmbient⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      W A B G.ambientManifold hAtlas
  have hBA : @ContMDiff ℝ _ Z _ _ Z _ I W _ B Z _ _ Z _ I W _ A ∞ id := by
    have h := @Diffeomorph.contMDiff_invFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I W _ A W _ B ∞ ambient
    rw [hAmbient] at h
    exact h
  have hDiff (p : W) : @MDifferentiableAt ℝ _ Z _ _ Z _ I W _ B Z _ _ Z _ I W _ A id p :=
    @ContMDiff.mdifferentiableAt ℝ _ Z _ _ Z _ I W _ B Z _ _ Z _ I W _ A id p ∞ hBA (by simp)
  obtain ⟨_, _, hIncl⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      W A B G.complementOpen G.ambientManifold G'.ambientManifold hAtlas
  have hInclude (q : P') : (IA q).comp (D q) = (J q.val).comp (IB q) := hIncl q
  have hInvA (q : P) : (IA q).IsInvertible := actualOpenInclusionInvertible G q
  have hInvB (q : P') : (IB q).IsInvertible := actualOpenInclusionInvertible G' q
  let eta' (q : P') : Z →L[ℝ] ℝ := (eta q).comp (D q)
  obtain ⟨hCover, hCutoff, hOne, hZero, hOutside, hFormula⟩ := hAngular
  refine ⟨eta', ?_, fun _ => rfl⟩
  refine ⟨?_, hCutoff, hOne, hZero, ?_, ?_⟩
  · intro p hp
    have hpOld := hCover (by simpa only [hNeighborhood] using hp)
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hpOld
    exact Set.mem_iUnion.mpr ⟨s, by rwa [hCharts s]⟩
  · intro q hq
    change (eta q).comp (D q) = 0
    have hqOld : q.val ∉ R.neighborhood := by simpa only [hNeighborhood] using hq
    rw [hOutside q hqOld, ContinuousLinearMap.zero_comp]
  · intro s z hz hn v
    let c' := M'.normalCharts s
    let c := M.normalCharts s
    have hc : c'.chart = c.chart := hCharts s
    have hzOld : z ∈ c.chart.source := by rwa [← hc]
    let q' := ASDGeometry.normalChartPoint G' c' z hz hn
    let q := ASDGeometry.normalChartPoint G c z hzOld hn
    have hPoint : (q' : P) = q := by
      apply Subtype.ext
      exact congrArg (fun e : OpenPartialHomeomorph Z W => e z) hc
    let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v
    let dfB := @mfderiv ℝ _ Z _ _ Z _ I Z _ _ Z _ _ Z _ I W _ B (c'.chart : Z → W) z w
    let dfA := @mfderiv ℝ _ Z _ _ Z _ I Z _ _ Z _ _ Z _ I W _ A (c'.chart : Z → W) z w
    have hSmooth : @MDifferentiableAt ℝ _ Z _ _ Z _ I Z _ _ Z _ _ Z _ I W _ B
        (c'.chart : Z → W) z := by
      letI := B
      exact ((c'.smooth z hz).contMDiffAt (c'.chart.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    have hChain := @mfderiv_comp ℝ _ Z _ _ Z _ I Z _ _ Z _ _ Z _ I W _ B
      Z _ _ Z _ I W _ A (c'.chart : Z → W) z id (hDiff (c'.chart z)) hSmooth
    have hApply : J q'.val dfB = dfA := (DFunLike.congr_fun hChain w).symm
    let u := (IB q').inverse dfB
    have hEq : IA q' (D q' u) = J q'.val (IB q' u) := DFunLike.congr_fun (hInclude q') u
    have hBu : IB q' u = dfB := (hInvB q').self_apply_inverse dfB
    have hLift : D q' u = (IA q').inverse dfA := by
      apply (hInvA q').injective
      rw [(hInvA q').self_apply_inverse, hEq, hBu]
      exact hApply
    have hVector : D q' u = ASDGeometry.normalChartVector G c z hzOld hn v := by
      change D q' u = (IA q).inverse
        (@mfderiv ℝ _ Z _ _ Z _ I Z _ _ Z _ _ Z _ I W _ A (c.chart : Z → W) z w)
      rw [hLift, hPoint]
      congr 1
      change @mfderiv ℝ _ Z _ _ Z _ I Z _ _ Z _ _ Z _ I W _ A (c'.chart : Z → W) z w = _
      rw [hc]
    change eta q' (D q' u) = _
    rw [hVector, hPoint, hConnections]
    exact hFormula s z hzOld hn v

#print axioms the_same_angular_form_keeps_its_actual_normal_model

end KnotHolonomy.ProofExecution20261113.OriginalASDSameAngularFormKeepsItsActualNormalModel
