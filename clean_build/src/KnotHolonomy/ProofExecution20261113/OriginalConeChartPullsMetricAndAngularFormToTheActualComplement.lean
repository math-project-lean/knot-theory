import KnotHolonomy.ProofExecution20261113.OriginalModelConeTensorIsPositiveAndSmoothOffAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDGeometry
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalModelConeTensorIsPositiveAndSmoothOffAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalConeChartPullsMetricAndAngularFormToTheActualComplement

variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (C : AdaptedNormalChart G)

private abbrev patch : Set (ASDGeometry.Complement G) :=
  {q | q.val ∈ C.chart.target}

private abbrev deleted : Set (Model 4) := {z | ¬ (z 2 = 0 ∧ z 3 = 0)}

private def coords (q : ASDGeometry.Complement G) : Model 4 := C.chart.symm q.val

private theorem coords_mem (q : ASDGeometry.Complement G) (hq : q ∈ patch G C) :
    coords G C q ∈ deleted := by
  intro h
  have hm := (C.surface_iff (C.chart.symm q.val) (C.chart.map_target hq)).mpr h
  rw [C.chart.right_inv hq] at hm
  exact q.property hm

private theorem coords_eval (z : Model 4) (hz : z ∈ C.chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    coords G C (normalChartPoint G C z hz hn) = z :=
  C.chart.left_inv hz

private theorem patch_open : IsOpen (patch G C) := by
  have h : Continuous (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) :=
    continuous_subtype_val
  exact C.chart.open_target.preimage h

private theorem inclusion_smooth :
    letI := G.ambientCharts
    ContMDiff (𝓡 4) (𝓡 4) ∞
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) := by
  let := G.ambientCharts
  let := G.ambientManifold
  exact contMDiff_subtype_val (I := 𝓡 4) (n := ∞) (U := G.complementOpen)

private theorem coords_smooth :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (coords G C) (patch G C) := by
  let := G.ambientCharts
  let := G.ambientManifold
  exact C.smooth_inverse.comp (inclusion_smooth G).contMDiffOn (fun _ hx => hx)

private theorem chart_diff :
    letI := G.ambientCharts
    C.chart.MDifferentiable 𝓘(ℝ, Model 4) (𝓡 4) := by
  let := G.ambientCharts
  let := G.ambientManifold
  exact ⟨C.smooth.mdifferentiableOn (by simp),
    C.smooth_inverse.mdifferentiableOn (by simp)⟩

private abbrev velocity (q : ASDGeometry.Complement G) :
    TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
  mvfderiv (𝓡 4) (coords G C) q

-- The coordinate map factors through the actual open inclusion.  Keep
-- the inverse chart differential after removing its identity factor.
set_option maxHeartbeats 900000 in
private theorem velocity_eval (q : ASDGeometry.Complement G) (hq : q ∈ patch G C)
    (u : TangentSpace (𝓡 4) q) :
    letI := G.ambientCharts
    velocity G C q u =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm q.val))
        (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm q.val u) := by
  let := G.ambientCharts
  let := G.ambientManifold
  let ι : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4) ι q :=
    (inclusion_smooth G).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm (ι q) :=
    (chart_diff G C).mdifferentiableAt_symm hq
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm q.val))
      (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) (C.chart.symm ∘ ι) q u) = _
  rw [mfderiv_comp q hc hi]
  have he : mfderiv (𝓡 4) (𝓡 4) ι q u = (show Model 4 from u) :=
    congrArg (fun L : Model 4 →L[ℝ] Model 4 => L u)
      (original_complement_inclusion_derivative_is_identity G q)
  exact congrArg (fun w : Model 4 =>
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm q.val))
      (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm q.val w)) he

private theorem velocity_injective (q : ASDGeometry.Complement G) (hq : q ∈ patch G C) :
    Injective (velocity G C q) := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro u v h
  rw [velocity_eval G C q hq u, velocity_eval G C q hq v] at h
  have he := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm q.val)).injective h
  exact (chart_diff G C).symm.mfderiv_injective hq he

-- The chart vector in the contract starts at the model, then uses the
-- ambient derivative and finally the inverse derivative of inclusion.
private theorem vector_eval (z : Model 4) (hz : z ∈ C.chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (w : Model 4) :
    letI := G.ambientCharts
    normalChartVector G C z hz hn w =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w) := by
  let := G.ambientCharts
  let := G.ambientManifold
  exact original_complement_inclusion_inverse_is_identity G
    (normalChartPoint G C z hz hn)
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w))

set_option maxHeartbeats 900000 in
private theorem velocity_vector (z : Model 4) (hz : z ∈ C.chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (w : Model 4) :
    velocity G C (normalChartPoint G C z hz hn) (normalChartVector G C z hz hn w) = w := by
  let := G.ambientCharts
  let := G.ambientManifold
  have hq : normalChartPoint G C z hz hn ∈ patch G C := C.chart.map_source hz
  rw [velocity_eval G C _ hq, vector_eval G C z hz hn w]
  let e := (chart_diff G C).mfderiv hz
  let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w
  exact e.symm_apply_apply v

private theorem vector_bijective (z : Model 4) (hz : z ∈ C.chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    Bijective (normalChartVector G C z hz hn) := by
  let := G.ambientCharts
  let := G.ambientManifold
  constructor
  · exact LeftInverse.injective (g := velocity G C (normalChartPoint G C z hz hn))
      (velocity_vector G C z hz hn)
  · intro u
    refine ⟨velocity G C (normalChartPoint G C z hz hn) u, ?_⟩
    apply velocity_injective G C _ (show normalChartPoint G C z hz hn ∈ patch G C from
      C.chart.map_source hz)
    exact velocity_vector G C z hz hn _


private abbrev tangentPatch : Set (TangentBundle (𝓡 4) (ASDGeometry.Complement G)) :=
  Bundle.TotalSpace.proj ⁻¹' patch G C

set_option maxHeartbeats 900000 in
private theorem velocity_smooth :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Model 4) ∞
      (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => velocity G C t.proj t.2)
      (tangentPatch G C) := by
  have ho := patch_open G C
  have ht := (coords_smooth G C).contMDiffOn_tangentMapWithin
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞) ho.uniqueMDiffOn
  have hv := contMDiff_snd_tangentBundle_modelSpace (Model 4) 𝓘(ℝ, Model 4) (n := ∞)
  apply (hv.comp_contMDiffOn ht).congr
  intro t ht'
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coords G C t.proj))
      (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) (coords G C) t.proj t.2) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coords G C t.proj))
      (mfderivWithin (𝓡 4) 𝓘(ℝ, Model 4) (coords G C) (patch G C) t.proj t.2)
  rw [mfderivWithin_of_mem_nhds (ho.mem_nhds ht')]

private theorem coeff_on_bundle {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Model 4 → F) (hf : ContDiffOn ℝ ∞ f deleted) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, F) ∞
      (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => f (coords G C t.proj))
      (tangentPatch G C) := by
  have hπ : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => t.proj) :=
    contMDiff_proj _
  have hc := hf.contMDiffOn.comp (coords_smooth G C) (fun q hq => coords_mem G C q hq)
  exact hc.comp hπ.contMDiffOn (fun _ ht => ht)

private def pullMetric (B : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (q : ASDGeometry.Complement G) :
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
  let D : Model 4 →L[ℝ] Model 4 := velocity G C q
  let Q : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ := (B (coords G C q)).bilinearComp D D
  Q

private def pullAngular (η : Model 4 → Model 4 →L[ℝ] ℝ)
    (q : ASDGeometry.Complement G) :
    TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
  (η (coords G C q)).comp (velocity G C q)

private theorem pull_pos (B : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (hp : ∀ z ∈ deleted, ∀ u, u ≠ 0 → 0 < B z u u)
    (q : ASDGeometry.Complement G) (hq : q ∈ patch G C)
    (u : TangentSpace (𝓡 4) q) (hu : u ≠ 0) :
    0 < pullMetric G C B q u u := by
  have hv : velocity G C q u ≠ 0 :=
    fun h => hu (velocity_injective G C q hq (h.trans (map_zero _).symm))
  exact hp _ (coords_mem G C q hq) _ hv

private theorem pull_metric_smooth
    (B : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B deleted) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
        pullMetric G C B t.proj t.2 t.2) (tangentPatch G C) := by
  have hv := velocity_smooth G C
  exact ((coeff_on_bundle G C B hB).clm_apply hv).clm_apply hv

private theorem pull_angular_smooth (η : Model 4 → Model 4 →L[ℝ] ℝ)
    (hη : ContDiffOn ℝ ∞ η deleted) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
        pullAngular G C η t.proj t.2) (tangentPatch G C) :=
  (coeff_on_bundle G C η hη).clm_apply (velocity_smooth G C)

private theorem pull_metric_eval
    (B : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (u v : Model 4) :
    pullMetric G C B (normalChartPoint G C z hz hn)
      (normalChartVector G C z hz hn u) (normalChartVector G C z hz hn v) =
      B z u v := by
  let q := normalChartPoint G C z hz hn
  change B (coords G C q) (velocity G C q (normalChartVector G C z hz hn u))
    (velocity G C q (normalChartVector G C z hz hn v)) = B z u v
  unfold q
  rw [coords_eval G C z hz hn, velocity_vector, velocity_vector]

private theorem pull_angular_eval (η : Model 4 → Model 4 →L[ℝ] ℝ)
    (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (u : Model 4) :
    pullAngular G C η (normalChartPoint G C z hz hn) (normalChartVector G C z hz hn u) =
      η z u := by
  rw [pullAngular, ContinuousLinearMap.comp_apply,
    coords_eval G C z hz hn, velocity_vector]


set_option maxHeartbeats 900000 in
theorem cone_chart_pulls_metric_and_angular_form_to_the_actual_complement :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (C : AdaptedNormalChart G) (ν : ℕ), 0 < ν →
    ∀ (b : SmoothMetric (n := 2) (Model 2)) (A : Model 2 → Model 2 →L[ℝ] ℝ),
      ContDiff ℝ ∞ A →
      let V : Set P := {q | q.val ∈ C.chart.target}
      let T := (Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V
      ∃ (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
        (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
        (∀ q : P, ∀ u v, B q u v = B q v u) ∧
        (∀ q ∈ V, ∀ u, u ≠ 0 → 0 < B q u u) ∧
        ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2) T ∧
        ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => η t.proj t.2) T ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q : P => normalRadius (C.chart.symm q.val)) V ∧
        ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          Bijective (normalChartVector G C z hz hn) ∧
          (∀ u v, B (normalChartPoint G C z hz hn) (normalChartVector G C z hz hn u)
            (normalChartVector G C z hz hn v) = coneTensor ν b A z u v) ∧
          (∀ u, η (normalChartPoint G C z hz hn) (normalChartVector G C z hz hn u) =
            angularCoefficient z u + A (baseCoordinates z) (baseCoordinates u)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  dsimp only
  intro C ν hν b A hA
  obtain ⟨B, η, hB, hη, hs, hp, hBs, hηs, hr⟩ :=
    model_cone_tensor_is_positive_and_smooth_off_axis ν hν b A hA
  refine ⟨pullMetric G C B, pullAngular G C η, ?_, pull_pos G C B hp,
    pull_metric_smooth G C B hBs, pull_angular_smooth G C η hηs, ?_, ?_⟩
  · intro q u v
    exact hs (coords G C q) (velocity G C q u) (velocity G C q v)
  · exact hr.contMDiffOn.comp (coords_smooth G C) (fun q hq => coords_mem G C q hq)
  · intro z hz hn
    refine ⟨vector_bijective G C z hz hn, ?_, ?_⟩
    · intro u v
      exact (pull_metric_eval G C B z hz hn u v).trans (hB z u v)
    · intro u
      exact (pull_angular_eval G C η z hz hn u).trans (hη z u)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (C : AdaptedNormalChart G) (ν : ℕ), 0 < ν →
    ∀ (b : SmoothMetric (n := 2) (Model 2)) (A : Model 2 → Model 2 →L[ℝ] ℝ),
      ContDiff ℝ ∞ A →
      let V : Set P := {q | q.val ∈ C.chart.target}
      let T := (Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V
      ∃ (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
        (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
        (∀ q : P, ∀ u v, B q u v = B q v u) ∧
        (∀ q ∈ V, ∀ u, u ≠ 0 → 0 < B q u u) ∧
        ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2) T ∧
        ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun t : TangentBundle (𝓡 4) P => η t.proj t.2) T ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q : P => normalRadius (C.chart.symm q.val)) V ∧
        ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          Bijective (normalChartVector G C z hz hn) ∧
          (∀ u v, B (normalChartPoint G C z hz hn) (normalChartVector G C z hz hn u)
            (normalChartVector G C z hz hn v) = coneTensor ν b A z u v) ∧
          (∀ u, η (normalChartPoint G C z hz hn) (normalChartVector G C z hz hn u) =
            angularCoefficient z u + A (baseCoordinates z) (baseCoordinates u)) := cone_chart_pulls_metric_and_angular_form_to_the_actual_complement

end KnotHolonomy.ProofExecution20261113.OriginalConeChartPullsMetricAndAngularFormToTheActualComplement
