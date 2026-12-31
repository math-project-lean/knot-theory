import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisMetricRows
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNormalizedPatchHasItsLocalSmoothEndJetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse
open EndHigherCovariantJets

set_option maxHeartbeats 1450000000
set_option maxRecDepth 160000
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
open OriginalASDActualNormalizedPatchHasItsLocalSmoothEndJetRead
set_option maxHeartbeats 1780000000
set_option maxRecDepth 174000

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePositiveMetricAndTheActualEndConnectionReadAllSmoothJetsThroughTheWholeAxis

universe u

theorem the_full_uniformizing_chart_controls_every_real_covariant_slot_of_an_actual_smooth_end_on_any_open_branch :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := V) p
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let Ad := ASDAdjoint.AdjointModel
    let g₀ := S.metricData.metric
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let Word := fun p : ℕ => Fin p → Fin 4
    let rank := fun j : ℕ => CovariantSobolev.tensorRank 0 j
    let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
    S.GeometryConditions → 0 < ν →
    ∀ s : Completion.Surface disk,
      let Ch := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν Ch.chart
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν Ch.chart
      let pc := ASDAdjoint.coverPoint ν Ch.chart
      let tc := ASDAdjoint.coverTangent ν Ch.chart
      let c := Ch.chart.chart.symm (Completion.surfaceMap disk s)
      let Ω := (fun y => c + y) ⁻¹' U
      let Ω₀ := (fun y => c + y) ⁻¹' U₀
      let read := fun (k : ℕ) (t : T k) (w : Word k) (y : X) =>
        if h : c + y ∈ U₀ then
          let z : U₀ := ⟨c+y,h⟩
          let A := Ch.unitaryFrame z
          let x := t (pc z) (fun i => tc z (d (w i)))
          ofOp (A.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((ASDAdjoint.FrobeniusEnd.toEnd _ x).comp
              A.symm.toContinuousLinearEquiv.toContinuousLinearMap))
        else 0
      (∃ B : X → X →L[ℝ] Ad →L[ℝ] Ad,
        ASDAdjoint.CoverConnectionCondition E Ch J S.reference.val.val S.nativeAdjoint B) →
      ∃ (g : X → X →L[ℝ] X →L[ℝ] ℝ)
        (C : Fin 4 → X → F →L[ℝ] F) (Γ : X → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ i j, ContinuousOn (fun y => g y (d i) (d j)) Ω) ∧
        (∀ y ∈ Ω, ∀ v, v ≠ 0 → 0 < g y v v) ∧
        (∀ y : X, ∀ h : c + y ∈ U₀, ∀ v : X,
          let z : U₀ := ⟨c+y,h⟩
          g y v v = g₀.tensor (pc z) (tc z v) (tc z v)) ∧
        (∀ i, ContDiffOn ℝ ∞ (C i) Ω) ∧
        (∀ i j l, ContDiffOn ℝ ∞ (fun y => Γ y i j l) Ω) ∧
        ∀ D : ∀ k : ℕ, (X → F) → Word k → X → F,
          (∀ f w, D 0 f w = f) →
          (∀ k f i (w : Word k) y, D (k+1) f (Fin.cons i w) y =
            fderiv ℝ (D k f w) y (d i) + C i y (D k f w y) -
              ∑ l : Fin k, ∑ j : Fin 4, Γ y i (w l) j • D k f (Function.update w l j) y) →
          ∀ (a : T 0) (ha : CovariantSobolev.SmoothTensor F a) (f : X → F) (O : Set X),
            IsOpen O → O ⊆ Ω₀ → EqOn f (read 0 a Fin.elim0) O →
            ∀ (k : ℕ) (h : rank k = k) (w : Word (rank k)) (y : X), y ∈ O →
              let B := smoothEndJetTensor E H g₀ S.reference.val.val S.nativeEnd a ha k
              read (rank k) B w y = D k f (fun j => w (Fin.cast h.symm j)) y := by
  intro K disk ν omega S G E H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro P X F V T J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro Ad g₀ d Word rank ofOp hGeom hν s Ch U U₀ pc tc c Ω Ω₀ read hB
  obtain ⟨B, hB⟩ := hB
  obtain ⟨BEnd, hSmooth, _, _, _, hEnd⟩ :=
    the_native_frobenius_connection_extends_from_the_same_actual_cover_adjoint_coefficients
      S s B hB
  let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
  have hMetric (z : U₀) (v w : X) :
      gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
      g₀.tensor (pc z) (tc z v) (tc z w) :=
    (actual_raw_original_metric_is_same_bundled_cover_pullback S hGeom s z v w).symm
  let shift := fun y : X => c + y
  have hs : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  let g := fun y : X => originalCoverMetricLinear gc (shift y)
  let C := fun (i : Fin 4) (y : X) => BEnd (shift y) (d i)
  let Γ := fun (y : X) (i j l : Fin 4) =>
    (originalCoverChristoffelLinear gc (shift y) (d i) (d j)).ofLp l
  refine ⟨g, C, Γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact ((original_cover_metric_pairing_smooth gc (d i) (d j)).comp hs).continuous.continuousOn
  · intro y _ v hv
    unfold g
    rw [original_cover_metric_linear_value]
    apply gc.positive
    let L := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (shift y)).symm
    exact fun hz => hv (L.injective (hz.trans (map_zero L).symm))
  · intro y hy v
    unfold g
    rw [original_cover_metric_linear_value]
    exact hMetric ⟨c+y, hy⟩ v v
  · intro i
    exact (hSmooth (d i)).comp hs.contDiffOn (show MapsTo shift Ω U from fun _ hy => hy)
  · intro i j l
    have hΓ : ContDiff ℝ ∞ (fun z : X =>
        (originalCoverChristoffelLinear gc z (d i) (d j)).ofLp l) := by
      let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) l
      have hp := proj.contDiff.comp (original_cover_christoffel_smooth gc (d i) (d j))
      simpa only [proj, Function.comp_def, PiLp.proj_apply,
        original_cover_christoffel_linear_value] using hp
    exact (hΓ.comp hs).contDiffOn
  · intro D hzero hstep a ha f O hO hsub hf k h w y hy A
    let σ : ASDWeightedGauge.EndSection E := fun x => a x Fin.elim0
    have hσ : ASDWeightedGauge.SmoothEndSection E H σ := by
      apply contMDiffOn_univ.mp
      exact (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H a).mp
        ha Set.univ isOpen_univ (fun j _ => Fin.elim0 j) (fun j => Fin.elim0 j)
    have hr : ContDiffOn ℝ ∞ (read 0 a Fin.elim0) Ω₀ := by
      apply (((hEnd σ hσ).1).comp hs.contDiffOn
        (show MapsTo shift Ω₀ U₀ from fun _ hz => hz)).congr
      intro z hz
      have hz' : c + z ∈ U₀ := hz
      let u : U₀ := ⟨c + z, hz'⟩
      let e := Ch.unitaryFrame u
      let eval := fun x : V (pc u) =>
        ofOp (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ASDAdjoint.FrobeniusEnd.toEnd _ x).comp
            e.symm.toContinuousLinearEquiv.toContinuousLinearMap))
      simp only [read, Function.comp_apply, shift, dite_eq_left hz', σ]
      rw [dite_eq_left (show c + z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart from hz')]
      exact congrArg (fun v => eval (a (pc u) v))
        (show (fun i : Fin 0 => tc u (d (Fin.elim0 i))) =
          (Fin.elim0 : Fin 0 → TangentSpace (𝓡 4) (pc u)) from funext fun i => Fin.elim0 i)
    let w' : Word k := fun j => w (Fin.cast h.symm j)
    have hagree :=
      (the_same_normalized_patch_reads_the_actual_smooth_end_jets_on_its_test_region
        S hν).2 s gc hMetric BEnd hSmooth hEnd a ha (read 0 a Fin.elim0) hr
          (fun _ _ => rfl) f O hO hsub hf D (fun v => hzero v Fin.elim0) hstep k w' y hy
    change D k f w' y = read (rank k) A (fun j => w' (Fin.cast h j)) y at hagree
    have hw : (fun j => w' (Fin.cast h j)) = w := by
      funext j
      exact congrArg w (Fin.ext rfl)
    rw [hw] at hagree
    exact hagree.symm

end KnotHolonomy.ProofExecution20261113.OriginalOnePositiveMetricAndTheActualEndConnectionReadAllSmoothJetsThroughTheWholeAxis
