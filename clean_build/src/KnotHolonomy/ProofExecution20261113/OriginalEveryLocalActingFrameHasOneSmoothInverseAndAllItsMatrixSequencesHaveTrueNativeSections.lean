import KnotHolonomy.ProofExecution20261113.OriginalSmoothActingMatricesDetermineTheTruePreferredFrobeniusCoordinatesAtEveryPoint
import KnotHolonomy.ProofExecution20261113.OriginalOneOffAxisInverseRealizesEveryLocalSmoothSectionAndTheMeasurableGaugeReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout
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
open OriginalSmoothActingMatricesDetermineTheTruePreferredFrobeniusCoordinatesAtEveryPoint OriginalOneOffAxisInverseRealizesEveryLocalSmoothSectionAndTheMeasurableGaugeReadout

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryLocalActingFrameHasOneSmoothInverseAndAllItsMatrixSequencesHaveTrueNativeSections

universe u

theorem smooth_action_on_genuine_end_sections_produces_a_common_smooth_inverse_and_a_simultaneous_native_realization :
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
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (p : P),
      let χ := extChartAt (𝓡 4) p
      let e := trivializationAt F V p
      let ctr := fun y : X => χ p + y
      let q := fun y => χ.symm (ctr y)
      let U := ctr ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) F (V := V) p
      let get := fun (a : T 0) (y : X) =>
        e.continuousLinearMapAt ℝ (q y) (a (q y) Fin.elim0)
      ∀ (x : X) (O : Set X) (φ ψ : X → X),
        IsOpen O → x ∈ O → φ x = 0 → ContDiffOn ℝ ∞ φ O →
        (∀ z ∈ O, ContDiffAt ℝ ∞ ψ (φ z) ∧ ψ (φ z) = z ∧
          ∀ᶠ y in 𝓝 (φ z), φ (ψ y) = y) →
        ∀ Act : ∀ z : X, (E.Fiber (q (φ z)) ≃ₗᵢ[ℂ] SU2Model) → Prop,
          let Reads := fun (z : X) (a : T 0) (m : Matrix2) =>
            ∀ A, Act z A → ∀ v, op m (A v) =
              A (ASDAdjoint.FrobeniusEnd.toEnd _ (a (q (φ z)) Fin.elim0) v)
          (∀ z ∈ O, ∃ A, Act z A) →
          (∀ a : T 0, CovariantSobolev.SmoothTensor F a →
            ∃ Y : X → Matrix2, ContDiffOn ℝ ∞ Y O ∧ ∀ z ∈ O, Reads z a (Y z)) →
          ∃ (D : Set X) (L : X → Matrix2 →L[ℝ] F),
            IsOpen D ∧ x ∈ D ∧ D ⊆ O ∧ φ '' D ⊆ U ∧ ContDiffOn ℝ ∞ L D ∧
            (∀ z ∈ D, ∀ (a : T 0) (m : Matrix2),
              get a (φ z) = L z m ↔ Reads z a m) ∧
            ∀ A : X → Matrix2, ContDiff ℝ ∞ A →
              ∃ a : T 0, CovariantSobolev.SmoothTensor F a ∧
                ∀ z ∈ D, get a (φ z) = L z (A z) ∧ Reads z a (A z) := by
  intro Knot disk ν omega S G E H P X F V T op
  let := G.ambientCharts
  let := G.ambientManifold
  let := H.fiberBundle
  let := H.vectorBundle
  let := H.smoothBundle
  intro p χ e ctr q U get x O φ ψ hO hx h0 hφ hinv Act Reads hex hact
  have hext := ((the_preferred_zero_tensor_is_measurable_and_all_smooth_functions_on_a_lift_extend_on_one_shared_patch S).2 p).2.2.2
  obtain ⟨D₁, ho₁, hx₁, hs₁, hu₁, he₁⟩ := hext x O φ ψ hO hx h0 hφ hinv
  have hb (j : Fin ASDWeightedGauge.endCoefficientDimension) :
      ∃ Y : X → Matrix2, ContDiffOn ℝ ∞ Y D₁ ∧
        ∃ a : T 0, ∀ z ∈ D₁, get a (φ z) = standardEndBasis j ∧ Reads z a (Y z) := by
    obtain ⟨a, ha, hag⟩ := he₁ (fun _ => standardEndBasis j) contDiffOn_const
    obtain ⟨Y, hY, hr⟩ := hact a ha
    exact ⟨Y, hY.mono hs₁, a, fun z hz => ⟨hag z hz, hr z (hs₁ hz)⟩⟩
  choose Y hY hread using hb
  obtain ⟨L, hL, hval⟩ :=
    the_real_orthonormal_action_reads_the_inverse_frame_on_every_matrix_by_one_smooth_linear_map
      D₁ Y hY
  have hiff (z : X) (hz : z ∈ D₁) (a : T 0) (m : Matrix2) :
      get a (φ z) = L z m ↔ Reads z a m := by
    have hmem : φ z ∈ U := hu₁ ⟨z, hz, rfl⟩
    have hq : q (φ z) ∈ e.baseSet := hmem.2
    let B := H.unitaryFrame p (q (φ z)) hq
    let opE := ASDAdjoint.FrobeniusEnd.toEnd SU2Model
    have hB (t : T 0) (v : E.Fiber (q (φ z))) :
        opE (get t (φ z)) (B v) =
          B (ASDAdjoint.FrobeniusEnd.toEnd _ (t (q (φ z)) Fin.elim0) v) := by
      unfold get
      rw [← e.coe_continuousLinearEquivAt_eq' (R := ℝ) hq]
      have hc := H.frame_conjugation p (q (φ z)) hq (t (q (φ z)) Fin.elim0)
      change opE (e.continuousLinearEquivAt ℝ (q (φ z)) hq _) = _ at hc
      change opE (e.continuousLinearEquivAt ℝ (q (φ z)) hq _) (B v) = _
      rw [hc]
      change B (ASDAdjoint.FrobeniusEnd.toEnd _ (t (q (φ z)) Fin.elim0) (B.symm (B v))) = _
      rw [B.symm_apply_apply]
    have hframe (A : E.Fiber (q (φ z)) ≃ₗᵢ[ℂ] SU2Model) (hA : Act z A) :
        get a (φ z) = L z m ↔
          ∀ v, op m (A v) = A (ASDAdjoint.FrobeniusEnd.toEnd _ (a (q (φ z)) Fin.elim0) v) := by
      let C := B.symm.trans A
      have hC (v : E.Fiber (q (φ z))) : C (B v) = A v := by
        change A (B.symm (B v)) = _
        rw [B.symm_apply_apply]
      have hbas (j : Fin ASDWeightedGauge.endCoefficientDimension) (w : SU2Model) :
          op (Y j z) (C w) = C (opE (standardEndBasis j) w) := by
        obtain ⟨v, rfl⟩ := B.surjective w
        obtain ⟨t, ht⟩ := hread j
        obtain ⟨hg, hr⟩ := ht z hz
        rw [← hg, hB, hC, hC]
        exact hr A hA v
      have hm (v : E.Fiber (q (φ z))) : C (opE (L z m) (B v)) = op m (A v) := by
        have hv : opE (L z m) (B v) = C.symm (op m (C (B v))) :=
          hval z hz C hbas m (B v)
        rw [hv, C.apply_symm_apply, hC]
      constructor
      · intro heq v
        rw [← hm, ← heq, hB, hC]
      · intro hr
        apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
        apply ContinuousLinearMap.ext
        intro w
        obtain ⟨v, rfl⟩ := B.surjective w
        change opE (get a (φ z)) (B v) = opE (L z m) (B v)
        apply C.injective
        rw [hm, hB, hC, hr]
    constructor
    · exact fun heq A hA => (hframe A hA).mp heq
    · intro hr
      obtain ⟨A, hA⟩ := hex z (hs₁ hz)
      exact (hframe A hA).mpr (hr A hA)
  obtain ⟨D, ho, hxd, hs, hu, he⟩ :=
    hext x D₁ φ ψ ho₁ hx₁ h0 (hφ.mono hs₁) (fun z hz => hinv z (hs₁ hz))
  refine ⟨D, L, ho, hxd, hs.trans hs₁, hu, hL.mono hs, fun z hz => hiff z (hs hz), ?_⟩
  intro A hA
  obtain ⟨a, ha, hg⟩ := he (fun z => L z (A z)) (hL.clm_apply hA.contDiffOn)
  exact ⟨a, ha, fun z hz => ⟨hg z hz, (hiff z (hs hz) a (A z)).mp (hg z hz)⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalEveryLocalActingFrameHasOneSmoothInverseAndAllItsMatrixSequencesHaveTrueNativeSections
