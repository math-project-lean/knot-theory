import KnotHolonomy.FullContracts20261013.ASDGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism

noncomputable section
open Bundle Function Manifold Set
open scoped Manifold ContDiff Topology
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms

/-- The fixed four-dimensional open inclusion has an invertible actual
derivative, so its literal inverse in the normal form is a two-sided inverse. -/
private theorem complement_inclusion_has_invertible_derivative
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (q : ASDGeometry.Complement G) :
    (@mfderiv ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) (ASDGeometry.Complement G)
      (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G)
      (Model 4) _ _ (Model 4) _ (𝓡 4) (Completion.Ambient d) _ G.ambientCharts
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q).IsInvertible := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
  have hImm : IsImmersionAtOfComplement PUnit.{1} (𝓡 4) (𝓡 4) ∞ inc q :=
    IsImmersionAtOfComplement.of_opens G.complementOpen q
  let L : Model 4 →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) inc q
  have hi : Injective L.toLinearMap := hImm.mfderiv_injective (by simp)
  have hs := LinearMap.injective_iff_surjective.mp hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv, rfl⟩

theorem the_same_physical_metric_keeps_its_actual_cone_and_end_normal_forms :
    ∀ (K : Representative) (d : ImmersedDisk K) (ν : ℕ)
      (G G' : Completion.Geometry d) (M : ASDGeometry.MetricData G) (g' : ASDGeometry.Metric G'),
      let E := Model 4
      let P := ASDGeometry.Complement G
      let P' := ASDGeometry.Complement G'
      let D := fun q : P' =>
        @mfderiv ℝ _ E _ _ E _ (𝓡 4) P' (ASDGeometry.complementTopology G')
          (ASDGeometry.complementCharts G') E _ _ E _ (𝓡 4) P
          (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
      G'.ambientCharts.atlas = G.ambientCharts.atlas →
      (∀ (q : P') (v w : E),
        @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q v w =
        @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) M.metric q (D q v) (D q w)) →
      ASDGeometry.MetricConditions G ν M →
      ∃ M' : ASDGeometry.MetricData G',
        M'.metric = g' ∧
        (∀ s : Completion.Surface d, (M'.normalCharts s).chart = (M.normalCharts s).chart) ∧
        M'.surfaceMetrics = M.surfaceMetrics ∧
        M'.normalConnections = M.normalConnections ∧
        ASDGeometry.MetricConditions G' ν M' := by
  intro K d ν G G' M g' E P P' D hAtlas hTensor hMetric
  let W := Completion.Ambient d
  let A := G.ambientCharts
  let B := G'.ambientCharts
  let I := 𝓡 4
  let incA : P → W := Subtype.val
  let incB : P' → W := Subtype.val
  let IA (q : P) :=
    @mfderiv ℝ _ E _ _ E _ I P (ASDGeometry.complementTopology G)
      (ASDGeometry.complementCharts G) E _ _ E _ I W _ A incA q
  let IB (q : P') :=
    @mfderiv ℝ _ E _ _ E _ I P' (ASDGeometry.complementTopology G')
      (ASDGeometry.complementCharts G') E _ _ E _ I W _ B incB q
  let J (p : W) := @mfderiv ℝ _ E _ _ E _ I W _ B E _ _ E _ I W _ A (id : W → W) p
  obtain ⟨e, he⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      W A B G.ambientManifold hAtlas
  have hAB : @ContMDiff ℝ _ E _ _ E _ I W _ A E _ _ E _ I W _ B ∞ id := by
    have h := @Diffeomorph.contMDiff_toFun ℝ _ E _ _ E _ _ E _ E _ I I W _ A W _ B ∞ e
    rw [he] at h
    exact h
  have hBA : @ContMDiff ℝ _ E _ _ E _ I W _ B E _ _ E _ I W _ A ∞ id := by
    have h := @Diffeomorph.contMDiff_invFun ℝ _ E _ _ E _ _ E _ E _ I I W _ A W _ B ∞ e
    rw [he] at h
    exact h
  have hABOn (S : Set W) : @ContMDiffOn ℝ _ E _ _ E _ I W _ A E _ _ E _ I W _ B ∞ id S :=
    @ContMDiff.contMDiffOn ℝ _ E _ _ E _ I W _ A E _ _ E _ I W _ B id S ∞ hAB
  have hBAOn (S : Set W) : @ContMDiffOn ℝ _ E _ _ E _ I W _ B E _ _ E _ I W _ A ∞ id S :=
    @ContMDiff.contMDiffOn ℝ _ E _ _ E _ I W _ B E _ _ E _ I W _ A id S ∞ hBA
  have hDiff (p : W) :
      @MDifferentiableAt ℝ _ E _ _ E _ I W _ B E _ _ E _ I W _ A id p :=
    @ContMDiff.mdifferentiableAt ℝ _ E _ _ E _ I W _ B E _ _ E _ I W _ A id p ∞ hBA (by simp)
  obtain ⟨_, _, hIncl⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      W A B G.complementOpen G.ambientManifold G'.ambientManifold hAtlas
  have hInclude (q : P') : (IA q).comp (D q) = (J q.val).comp (IB q) :=
    hIncl q
  have hInvA (q : P) : (IA q).IsInvertible := complement_inclusion_has_invertible_derivative G q
  have hInvB (q : P') : (IB q).IsInvertible := complement_inclusion_has_invertible_derivative G' q

  -- The same argument applies to a normal chart and to either actual end map.
  have liftVector {F H X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
      (I₀ : ModelWithCorners ℝ F H) (f : X → W) (x : X) (q : P') (hq : f x = q.val)
      (hf : @MDifferentiableAt ℝ _ F _ _ H _ I₀ X _ _ E _ _ E _ I W _ B f x)
      (v : TangentSpace I₀ x) :
      D q ((IB q).inverse
        (@mfderiv ℝ _ F _ _ H _ I₀ X _ _ E _ _ E _ I W _ B f x v)) =
      (IA q).inverse (@mfderiv ℝ _ F _ _ H _ I₀ X _ _ E _ _ E _ I W _ A f x v) := by
    let dfB := @mfderiv ℝ _ F _ _ H _ I₀ X _ _ E _ _ E _ I W _ B f x v
    let dfA := @mfderiv ℝ _ F _ _ H _ I₀ X _ _ E _ _ E _ I W _ A f x v
    let u := (IB q).inverse dfB
    have hChain := @mfderiv_comp ℝ _ F _ _ H _ I₀ X _ _ E _ _ E _ I W _ B
      E _ _ E _ I W _ A f x id (hDiff (f x)) hf
    have hApply : J (f x) dfB = dfA := (DFunLike.congr_fun hChain v).symm
    have hEq : IA q (D q u) = J q.val (IB q u) := DFunLike.congr_fun (hInclude q) u
    have hBu : IB q u = dfB := (hInvB q).self_apply_inverse dfB
    rw [hBu] at hEq
    have hAtPoint : J (f x) dfB = J q.val dfB := congrArg (fun y => J y dfB) hq
    apply (hInvA q).injective
    change IA q (D q u) = IA q ((IA q).inverse dfA)
    rw [(hInvA q).self_apply_inverse, hEq, ← hAtPoint]
    exact hApply

  let charts (s : Completion.Surface d) : ASDGeometry.AdaptedNormalChart G' := {
    chart := (M.normalCharts s).chart
    smooth := by
      let c := M.normalCharts s
      have h := @ContMDiffOn.comp ℝ _ E _ _ E _ I E _ E _ _ E _ I W _ E _ _ E _ I W _
        _ A B c.chart c.chart.source ∞ Set.univ id (hABOn Set.univ) c.smooth
        (fun _ _ => Set.mem_univ _)
      simpa only [Function.id_comp] using h
    smooth_inverse := by
      let c := M.normalCharts s
      have h := @ContMDiffOn.comp ℝ _ E _ _ E _ I W _ E _ _ E _ I W _ E _ _ E _ I E _
        B A _ id c.chart.target ∞ c.chart.target c.chart.symm c.smooth_inverse (hBAOn c.chart.target)
        (fun _ h => h)
      simpa only [Function.comp_id] using h
    surface_iff := (M.normalCharts s).surface_iff }
  have hNormal (s : Completion.Surface d) (z : Model 4) (hz : z ∈ (charts s).chart.source)
      (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u : Model 4) :
      D (ASDGeometry.normalChartPoint G' (charts s) z hz hn)
        (ASDGeometry.normalChartVector G' (charts s) z hz hn u) =
      ASDGeometry.normalChartVector G (M.normalCharts s) z hz hn u := by
    let _ := B
    have h := (((charts s).smooth z hz).contMDiffAt
      ((charts s).chart.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    exact liftVector I (charts s).chart z (ASDGeometry.normalChartPoint G' (charts s) z hz hn)
      rfl h ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
  have hEnd (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
      (v : TangentSpace Completion.ambientEndModel p) :
      D (ASDGeometry.endPoint G' side p hp) (ASDGeometry.endVector G' side p hp v) =
        ASDGeometry.endVector G side p hp v := by
    let _ := B
    have hImm : IsImmersion Completion.ambientEndModel I ∞ (ASDGeometry.openEndMap (d := d) side) := by
      cases side
      · exact G'.innerOpenEnd_immersion
      · exact G'.outerOpenEnd_immersion
    have h := (hImm.isImmersionAt p).contMDiffAt.mdifferentiableAt (by simp)
    exact liftVector Completion.ambientEndModel (ASDGeometry.openEndMap (d := d) side) p
      (ASDGeometry.endPoint G' side p hp) rfl h v
  let M' : ASDGeometry.MetricData G' := ⟨g', charts, M.surfaceMetrics,M.normalConnections⟩
  refine ⟨M',rfl,fun _ => rfl,rfl,rfl,hMetric.1,?_,?_⟩
  · refine ⟨hMetric.2.1.1,hMetric.2.1.2.1,?_⟩
    intro s z hz hn u v
    change (@SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g'
      (ASDGeometry.normalChartPoint G' (charts s) z hz hn))
      (ASDGeometry.normalChartVector G' (charts s) z hz hn u)
      (ASDGeometry.normalChartVector G' (charts s) z hz hn v) = _
    rw [hTensor,hNormal,hNormal]
    exact hMetric.2.1.2.2 s z hz hn u v
  · intro side p ht hp u v
    change (@SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' (ASDGeometry.endPoint G' side p hp))
      (ASDGeometry.endVector G' side p hp u) (ASDGeometry.endVector G' side p hp v) = _
    rw [hTensor,hEnd,hEnd]
    exact hMetric.2.2 side p ht hp u v

#print axioms the_same_physical_metric_keeps_its_actual_cone_and_end_normal_forms

end KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms
