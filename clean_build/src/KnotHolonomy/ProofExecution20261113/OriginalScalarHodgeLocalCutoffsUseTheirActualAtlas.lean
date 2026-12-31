import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarHodgeLocalCutoffsUseTheirActualAtlas
universe u

def ExpectedWholeB2313 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame S.metricData.metric q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ (T : ℝ) (W : Set M) (x : M),
    IsOpen W → x ∈ W → W ⊆ originalCompletionCompactBody disk T →
    ∃ (O Q : Set M) (χ : M → ℝ) (c : ℝ),
      IsOpen O ∧ x ∈ O ∧ O ⊆ Q ∧ IsCompact Q ∧ Q ⊆ W ∧
      (∀ q : M, 0 ≤ χ q ∧ χ q ≤ 1) ∧
      EqOn χ (fun _ => 1) O ∧
      (∀ q : M, q ∉ Q → χ q = 0) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧
      (∀ s : Completion.Surface disk,
        let chart := (S.atlas.charts s).chart;
        ContDiffOn ℝ ∞ (χ ∘ ASDGeometry.uniformizingMap G ν chart)
          (ASDGeometry.uniformizingSource G ν chart)) ∧
      let χP := fun q : P => χ q.val;
      let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χP ∧
      0 < c ∧
      (∀ j : Fin 4, Measurable (fun q => dχ q j)) ∧
      (∀ q : P, ∀ j : Fin 4, |dχ q j| ≤ c) ∧
      ∀ q : P, (q.val ∈ O ∨ q.val ∉ Q) → ∀ j : Fin 4, dχ q j = 0

open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002PartitionBounds

open private AmbientOrbifoldScalar regular_ambient_bump singular_ambient_bump from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
open private actual_metric_frame_unit from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionGeometry
open private actual_inverse_tangent_transition_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume

set_option linter.style.haveILetI false

/-- A compactly supported scalar cutoff in one actual neighborhood of the original atlas,
including its full uniformizing lifts and its differential in the actual metric frame. -/
theorem the_same_original_scalar_hodge_local_cutoffs_use_their_actual_atlas :
    ExpectedWholeB2313.{u} := by
  classical
  intro K disk ν omega S G M P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro e hGeom hFrames T W x hW hx hBody
  obtain ⟨ψ, Q, hψ, hQcompact, hQsub, hψx, hψzero⟩ :
      ∃ (ψ : M → ℝ) (Q : Set M),
        AmbientOrbifoldScalar S ψ ∧ IsCompact Q ∧ Q ⊆ W ∧
        0 < ψ x ∧ ∀ q, q ∉ Q → ψ q = 0 := by
    by_cases hxSurface : x ∈ range (Completion.surfaceMap disk)
    · obtain ⟨s, rfl⟩ := hxSurface
      let C := (S.atlas.charts s).chart.chart
      let p₀ := C.symm (Completion.surfaceMap disk s)
      have hp₀T : Completion.surfaceMap disk s ∈ C.target := S.atlas.covers_surface s
      have hp₀S : p₀ ∈ C.source := C.map_target hp₀T
      have hCp₀ : C p₀ = Completion.surfaceMap disk s := C.right_inv hp₀T
      have hOpen : IsOpen (C.source ∩ C ⁻¹' W) :=
        C.continuousOn.isOpen_inter_preimage C.open_source hW
      have hp₀ : p₀ ∈ C.source ∩ C ⁻¹' W := by
        refine ⟨hp₀S, ?_⟩
        change C p₀ ∈ W
        rwa [hCp₀]
      obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hOpen p₀ hp₀
      let r := R / 2
      have hr : 0 < r := half_pos hR
      have hSub : Metric.closedBall p₀ r ⊆ C.source ∩ C ⁻¹' W :=
        (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRsub
      have hHalf : Metric.closedBall p₀ (r / 2) ⊆ C.source ∩ C ⁻¹' W :=
        (Metric.closedBall_subset_closedBall (half_le_self hr.le)).trans hSub
      obtain ⟨β, hβ, _, hβzero, hβx, _⟩ :=
        singular_ambient_bump S hGeom.metric.1 s hr (hSub.trans inter_subset_left)
          (fun _ => 1) contDiffOn_const (fun _ _ => rfl) (fun _ _ => zero_le_one)
      refine ⟨β, C '' Metric.closedBall p₀ (r / 2), hβ, ?_, ?_, ?_, hβzero⟩
      · exact (isCompact_closedBall p₀ (r / 2)).image_of_continuousOn
          (C.continuousOn.mono (hHalf.trans inter_subset_left))
      · rintro _ ⟨z, hz, rfl⟩
        exact (hHalf hz).2
      · rw [hβx]
        exact zero_lt_one
    · obtain ⟨β, Q, hβ, hQclosed, hQsub, _, _, hβx, hβzero⟩ :=
        regular_ambient_bump S hxSurface hW hx
      exact ⟨β, Q, hβ,
        (original_completion_compact_body_isCompact disk T).of_isClosed_subset
          hQclosed (hQsub.trans hBody), hQsub, hβx, hβzero⟩
  let a : ℝ → ℝ := fun t => 2 * t / ψ x - 1 / 2
  let χ : M → ℝ := Real.smoothTransition ∘ a ∘ ψ
  let O : Set M := {q | 1 < a (ψ q)}
  have ha : ContDiff ℝ ∞ a :=
    ((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const
  have hNormalize : ContDiff ℝ ∞ (Real.smoothTransition ∘ a) :=
    Real.smoothTransition.contDiff.comp ha
  have hO : IsOpen O := isOpen_lt continuous_const (ha.continuous.comp hψ.1.continuous)
  have hxO : x ∈ O := by
    change 1 < 2 * ψ x / ψ x - 1 / 2
    rw [mul_div_assoc, div_self hψx.ne']
    norm_num
  have ha0 : a 0 ≤ 0 := by
    dsimp [a]
    simp
  have hOsub : O ⊆ Q := by
    intro q hq
    by_contra hn
    change 1 < a (ψ q) at hq
    rw [hψzero q hn] at hq
    exact (lt_irrefl 1) (hq.trans_le (ha0.trans zero_le_one))
  have hInterval (q : M) : 0 ≤ χ q ∧ χ q ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hOne : EqOn χ (fun _ => 1) O :=
    fun _ hq => Real.smoothTransition.one_of_one_le (le_of_lt hq)
  have hZero (q : M) (hq : q ∉ Q) : χ q = 0 := by
    change Real.smoothTransition (a (ψ q)) = 0
    rw [hψzero q hq]
    exact Real.smoothTransition.zero_of_nonpos ha0
  have hχ : AmbientOrbifoldScalar S χ := by
    refine ⟨hNormalize.contMDiff.comp hψ.1, fun s => ?_⟩
    exact hNormalize.comp_contDiffOn (hψ.2 s)
  let χP : P → ℝ := fun q => χ q.val
  have hχP : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χP :=
    hχ.1.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hOrb : ASDDomains.OrbifoldScalar S.bundle S.atlas χP := by
    intro s
    let C := S.atlas.charts s
    let F := ASDGeometry.uniformizingMap G ν C.chart
    exact ⟨χ ∘ F, hχ.2 s, fun _ => rfl, fun k z hz => congrArg χ (C.deck_base k z hz)⟩
  have hPInterval (q : P) : 0 ≤ χP q ∧ χP q ≤ 1 := hInterval q.val
  have hBodyEndpoint (q : P) (hq : q.val ∉ originalCompletionCompactBody disk T) :
      χP q = 0 ∨ χP q = 1 :=
    Or.inl (hZero q.val (fun hqQ => hq (hBody (hQsub hqQ))))
  obtain ⟨c, hc, hBound, _⟩ :=
    same_orbifold_interval_scalar_has_bounded_original_differential
      S hGeom χP hχP hOrb hPInterval T hBodyEndpoint
  refine ⟨O, Q, χ, c, hO, hxO, hOsub, hQcompact, hQsub, hInterval, hOne, hZero,
    hχ.1, hχ.2, hχP, hc, ?_, ?_, ?_⟩
  · intro j
    letI : MeasurableSpace (TangentBundle (𝓡 4) P) := borel _
    letI : BorelSpace (TangentBundle (𝓡 4) P) := ⟨rfl⟩
    have hAxis : Measurable (fun q : P => (⟨q, e q j⟩ : TangentBundle (𝓡 4) P)) :=
      original_actual_preferred_CFC_metric_frame_measurable S.metricData.metric
        (actual_inverse_tangent_transition_measurable S hFrames) j
    let D : TangentBundle (𝓡 4) P → ℝ :=
      fun w => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)
        (tangentMap (𝓡 4) 𝓘(ℝ,ℝ) χP w)).2
    have hD : Continuous D := continuous_snd.comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).continuous.comp
        (hχP.continuous_tangentMap (by simp)))
    exact hD.measurable.comp hAxis
  · intro q j
    have hUnit := actual_metric_frame_unit G S.metricData.metric q j
    simpa only [Real.norm_eq_abs] using hBound q (e q j) (le_of_eq hUnit)
  · intro q hq j
    have hEndpoint : χP q = 0 ∨ χP q = 1 :=
      hq.elim (fun h => Or.inr (hOne h)) (fun h => Or.inl (hZero q.val h))
    change ((NormedSpace.fromTangentSpace (χP q)).toContinuousLinearMap.comp
      (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) χP q)) (e q j) = 0
    rw [interval_cutoff_native_differential_zero_at_endpoint χP hPInterval q hEndpoint,
      ContinuousLinearMap.comp_zero, zero_apply]

end KnotHolonomy.ProofExecution20261113.OriginalScalarHodgeLocalCutoffsUseTheirActualAtlas
