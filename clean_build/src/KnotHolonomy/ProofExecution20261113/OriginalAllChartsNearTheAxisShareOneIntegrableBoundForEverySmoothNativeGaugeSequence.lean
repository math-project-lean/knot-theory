import KnotHolonomy.ProofExecution20261113.OriginalOnePositiveMetricAndTheActualEndConnectionReadAllSmoothJetsThroughTheWholeAxis
import KnotHolonomy.ProofExecution20261113.OriginalEveryNormalizedTangentFrameControlsTheSameNativeEndTensorAndItsTrueDifferences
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
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout
import KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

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
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
open OriginalOnePositiveMetricAndTheActualEndConnectionReadAllSmoothJetsThroughTheWholeAxis OriginalEveryNormalizedTangentFrameControlsTheSameNativeEndTensorAndItsTrueDifferences
set_option maxHeartbeats 1800000000
set_option maxRecDepth 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllChartsNearTheAxisShareOneIntegrableBoundForEverySmoothNativeGaugeSequence

universe u

theorem each_passing_smooth_family_reading_one_and_the_same_lift_is_controlled_by_the_same_finite_slot_limits :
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
    letI : MeasurableSpace P := borel _
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let R := fun (k : ℕ) (a : T k) => globalReadout E H S.metricData.metric standardEndBasis a
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let Ad := ASDAdjoint.AdjointModel
    let rank := fun j : ℕ => CovariantSobolev.tensorRank 0 j
    S.GeometryConditions → 0 < ν →
    ∀ s : Completion.Surface disk,
      let Ch := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν Ch.chart
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν Ch.chart
      let pc := ASDAdjoint.coverPoint ν Ch.chart
      let c := Ch.chart.chart.symm (Completion.surfaceMap disk s)
      (∃ B : X → X →L[ℝ] Ad →L[ℝ] Ad,
        ASDAdjoint.CoverConnectionCondition E Ch J S.reference.val.val S.nativeAdjoint B) →
      ∀ (K : Set X) (L : X ≃L[ℝ] X) (A : ℕ → X → Matrix2),
        let α := fun z => c + L z
        IsCompact K → IsOpen U → α '' K ⊆ U →
        (∀ (O Q : Set X), IsOpen O → IsCompact Q → Q ⊆ O → Q ⊆ K →
    ∀ (φ G : X → X), ContDiffOn ℝ ∞ φ O →
      (∀ z ∈ O, ContDiffAt ℝ ∞ G (φ z) ∧ G (φ z) = z ∧
        ∀ᶠ y in 𝓝 (φ z), φ (G y) = y) →
      ∀ (C₀ : Fin 4 → X → F →L[ℝ] F) (Γ : X → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ i, ContDiffOn ℝ ∞ (fun z => C₀ i (φ z)) O) →
        (∀ i j l, ContDiffOn ℝ ∞ (fun z => Γ (φ z) i j l) O) →
        let Word := fun k : ℕ => Fin k → Fin 4
        let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (L : X → Matrix2 →L[ℝ] F), ContDiffOn ℝ ∞ L O →
        ∃ D : ∀ p : ℕ, (X → F) → Word p → X → F,
          (∀ f w, D 0 f w = f) ∧
          (∀ p f i (w : Word p) y, D (p+1) f (Fin.cons i w) y =
            fderiv ℝ (D p f w) y (d i) + C₀ i y (D p f w y) -
              ∑ l : Fin p, ∑ j : Fin 4, Γ y i (w l) j • D p f (Function.update w l j) y) ∧
          ∀ f : ℕ → X → F, (∀ n z, z ∈ O → f n (φ z) = L z (A n z)) →
            ∀ p, p ≤ S.order → ∀ w : Word p,
              let B := fun n z => D p (f n) w (φ z)
              let ρ := (volume : Measure X).restrict Q
              (∀ n, MemLp (B n) 2 ρ) ∧
              ∃ u : X → F, MemLp u 2 ρ ∧
                Tendsto (fun n => eLpNorm (fun z => B n z - u z) 2 ρ) atTop (𝓝 0)) →
        ∀ j : Fin S.order,
          let k := rank j.succ.val
          let ρ := (volume : Measure X).restrict K
          ∃ (C : ℝ) (v : (Fin k → Fin 4) → ℕ → X → F),
            0 < C ∧
            (∀ w, (∀ n, MemLp (v w n) 2 ρ) ∧
              ∃ f : X → F, MemLp f 2 ρ ∧
                Tendsto (fun n => eLpNorm (fun z => v w n z - f z) 2 ρ) atTop (𝓝 0)) ∧
            ∀ (O : Set X) (a : ℕ → T 0) (ha : ∀ n, CovariantSobolev.SmoothTensor F (a n)),
              IsOpen O → α '' O ⊆ U₀ →
              (∀ z ∈ O, ∀ h : α z ∈ U₀,
                let t : U₀ := ⟨α z,h⟩
                let B := Ch.unitaryFrame t
                ∀ n x, op (A n z) (B x) = B (ASDAdjoint.FrobeniusEnd.toEnd _
                  (a n (pc t) Fin.elim0) x)) →
              ∀ z ∈ K ∩ O, ∀ h : α z ∈ U₀, ∀ n,
                let a' := smoothEndJetTensor E H S.metricData.metric S.reference.val.val S.nativeEnd
                  (a n) (ha n) j.succ.val
                ‖R k a' (pc ⟨α z,h⟩)‖ ≤ C * ∑ w, ‖v w n z‖ := by
  intro Knot disk ν omega S G E H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro P X F V T
  let _ : MeasurableSpace P := borel _
  intro op R J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro Ad rank hGeom hν s Ch U U₀ pc c hB K L A α hK hU hKα pass
  obtain ⟨g, C, Γ, hg, hpos, hmetric, hC, hΓ, hread⟩ :=
    the_full_uniformizing_chart_controls_every_real_covariant_slot_of_an_actual_smooth_end_on_any_open_branch
      S hGeom hν s hB
  let enc : Matrix2 →L[ℝ] F :=
    (((ASDAdjoint.FrobeniusEnd.operatorLinearEquiv SU2Model).symm.restrictScalars ℝ).toLinearMap.comp
      (op.toAlgEquiv.toLinearEquiv.restrictScalars ℝ).toLinearMap).toContinuousLinearMap
  let O₀ := α ⁻¹' U
  have hO₀ : IsOpen O₀ := hU.preimage (continuous_const.add L.continuous)
  have hk : K ⊆ O₀ := fun z hz => hKα ⟨z, hz, rfl⟩
  have hL : MapsTo L O₀ ((fun y : X => c + y) ⁻¹' U) := fun _ hz => hz
  obtain ⟨D, hzero, hstep, hpass⟩ :=
    pass O₀ K hO₀ hK hk (Set.Subset.refl K) L L.symm L.contDiff.contDiffOn
      (fun z _ => ⟨L.symm.contDiff.contDiffAt, L.symm_apply_apply z,
        Eventually.of_forall L.apply_symm_apply⟩) C Γ
      (fun i => (hC i).comp L.contDiff.contDiffOn hL)
      (fun i j l => (hΓ i j l).comp L.contDiff.contDiffOn hL)
      (fun _ => enc) contDiffOn_const
  let f := fun n y => enc (A n (L.symm y))
  have hf (n : ℕ) (z : X) (_hz : z ∈ O₀) : f n (L z) = enc (A n z) := by
    unfold f
    rw [L.symm_apply_apply]
  intro j k ρ
  have hrank : ∀ i, rank i = i :=
    fun i => Nat.rec (motive := fun m => rank m = m) rfl (fun _ ih => congrArg Nat.succ ih) i
  let p := j.succ.val
  have h : k = p := hrank p
  let word := fun (w : Fin k → Fin 4) (i : Fin p) => w (Fin.cast h.symm i)
  let v := fun (w : Fin k → Fin 4) (n : ℕ) (z : X) => D p (f n) (word w) (L z)
  obtain ⟨M, hM, bound⟩ :=
    one_actual_uniform_tensor_bound_in_the_regular_and_axis_frames_keeps_the_native_difference_in_all_ranks
      S k K (fun z => g (L z)) hK
      (fun i l => (hg i l).comp L.continuous.continuousOn (hL.mono_left hk))
      (fun z hz => hpos (L z) (hL (hk hz)))
  refine ⟨M, v, hM, fun w => hpass f hf p (Nat.le_of_lt_succ j.succ.isLt) (word w), ?_⟩
  intro O a ha hO hα hact z hz hz₀ n a'
  let tc := ASDAdjoint.coverTangent ν Ch.chart
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
  let frame := fun (t : U₀) (x : V (pc t)) =>
    let B := Ch.unitaryFrame t
    ofOp (B.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ASDAdjoint.FrobeniusEnd.toEnd _ x).comp B.symm.toContinuousLinearEquiv.toContinuousLinearMap))
  let read := fun (m : ℕ) (b : T m) (w : Fin m → Fin 4) (y : X) =>
    if hy : c + y ∈ U₀ then
      let t : U₀ := ⟨c + y, hy⟩
      frame t (b (pc t) (fun i => tc t (d (w i))))
    else 0
  have hsub : L '' O ⊆ (fun y : X => c + y) ⁻¹' U₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hα ⟨x, hx, rfl⟩
  have he : EqOn (f n) (read 0 (a n) Fin.elim0) (L '' O) := by
    rintro _ ⟨x, hx, rfl⟩
    have hu : c + L x ∈ U₀ := hα ⟨x, hx, rfl⟩
    let t : U₀ := ⟨c + L x, hu⟩
    let B := Ch.unitaryFrame t
    unfold f read
    rw [L.symm_apply_apply, dite_eq_left hu]
    change enc (A n x) = frame t (a n (pc t) (fun i : Fin 0 => tc t (d (Fin.elim0 i))))
    have hw : (fun i : Fin 0 => tc t (d (Fin.elim0 i))) =
        (Fin.elim0 : Fin 0 → TangentSpace (𝓡 4) (pc t)) := funext fun i => Fin.elim0 i
    rw [hw]
    change ofOp (op (A n x)) = ofOp (B.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ASDAdjoint.FrobeniusEnd.toEnd _ (a n (pc t) Fin.elim0)).comp
        B.symm.toContinuousLinearEquiv.toContinuousLinearMap))
    apply congrArg ofOp
    apply ContinuousLinearMap.ext
    intro b
    change op (A n x) b = B (ASDAdjoint.FrobeniusEnd.toEnd _ (a n (pc t) Fin.elim0) (B.symm b))
    have hb := hact x hx hu n (B.symm b)
    change op (A n x) (B (B.symm b)) = _ at hb
    rw [B.apply_symm_apply] at hb
    exact hb
  let t : U₀ := ⟨α z, hz₀⟩
  have hbound := (bound z hz.1 (pc t) (tc t) (Ch.unitaryFrame t)
    (hmetric (L z) hz₀) a').1
  change ‖R k a' (pc t)‖ ≤ M * ∑ w : Fin k → Fin 4,
    ‖frame t (a' (pc t) (fun i => tc t (d (w i))))‖ at hbound
  refine hbound.trans_eq ?_
  apply congrArg (M * ·)
  apply Finset.sum_congr rfl
  intro w _
  apply congrArg (fun x : F => ‖x‖)
  have hw := hread D hzero hstep (a n) (ha n) (f n) (L '' O)
    (L.toHomeomorph.isOpenMap O hO) hsub he p h w (L z) ⟨z, hz.2, rfl⟩
  change read k a' w (L z) = v w n z at hw
  unfold read at hw
  rw [dite_eq_left (show c + L z ∈ U₀ from hz₀)] at hw
  exact hw

end KnotHolonomy.ProofExecution20261113.OriginalAllChartsNearTheAxisShareOneIntegrableBoundForEverySmoothNativeGaugeSequence
