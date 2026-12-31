import KnotHolonomy.ProofExecution20261113.OriginalEveryRegularPointOfBothTrueLiftsHasOneSmoothBranchReadingAllActualEndSections
import KnotHolonomy.ProofExecution20261113.OriginalEveryLocalActingFrameHasOneSmoothInverseAndAllItsMatrixSequencesHaveTrueNativeSections
import KnotHolonomy.ProofExecution20261113.OriginalEachCenteredMatrixApproximationOnASmoothLiftPassesEveryActualPhysicalJetTest
import KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 1050000000
set_option maxRecDepth 113000
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalEverySmoothEndDerivativeHasTheActualMatrixLawInAllOrdinaryAndLiftedActingFrames
open EndHigherCovariantJets

open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse
open OriginalEveryRegularPointOfBothTrueLiftsHasOneSmoothBranchReadingAllActualEndSections OriginalEveryLocalActingFrameHasOneSmoothInverseAndAllItsMatrixSequencesHaveTrueNativeSections OriginalEachCenteredMatrixApproximationOnASmoothLiftPassesEveryActualPhysicalJetTest
set_option maxHeartbeats 1800000000
set_option maxRecDepth 181000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryRegularPointOfOneTrueLiftHasTheSameSmoothGaugeSequenceAndFullPhysicalTests

universe u

theorem one_matrix_sequence_realizes_every_local_physical_gauge_approximation_and_all_native_jet_tests_on_both_chart_types :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let D := S.nativeAdjoint
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let Tan := fun p : P => TangentSpace (𝓡 4) p
    let Via := fun (i : I) (y w : X) (R : ∀ p : P, Tan p → Prop) => Sum.elim
      (fun a : P => R ((χ a).symm y)
        ((trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ ((χ a).symm y) w))
      (fun s => ∀ h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
        R (ASDAdjoint.coverPoint ν (C s).chart ⟨y,h⟩)
          (ASDAdjoint.coverTangent ν (C s).chart ⟨y,h⟩ w)) i
    let F₀ := ASDWeightedGauge.EndModel
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    let rank := fun j : ℕ => CovariantSobolev.tensorRank 0 j
    let R := fun (p : ℕ) (A : T p) => globalReadout E H g standardEndBasis A
    let Approx := fun (p : ℕ) (W : Set P) (A : ℕ → T p) (a : T p) =>
        (∀ n, Measurable (R p (A n))) ∧ Measurable (R p a) ∧
        (∀ n, MemLp (R p (A n)) 2 (μ.restrict W)) ∧ MemLp (R p a) 2 (μ.restrict W) ∧
        Tendsto (fun n => eLpNorm (fun y => R p (A n) y - R p a y) 2 (μ.restrict W))
          atTop (𝓝 0)
    S.GeometryConditions → 0 < ν →
    ∀ γ : ASDWeightedGauge.ContinuousGauge E,
      let a₀ := ASDWeightedGauge.gaugeTensor E γ
      let Good := fun (W : Set P) (a : ℕ → T 0)
          (ha : ∀ n, CovariantSobolev.SmoothTensor F₀ (a n)) =>
        IsOpen W ∧ Approx 0 W a a₀ ∧
        ∀ j : Fin S.order,
          let f := fun n => R (rank j.succ.val)
            (smoothEndJetTensor E H g S.reference.val.val S.nativeEnd (a n) (ha n) j.succ.val)
          (∀ n, MemLp (f n) 2 (μ.restrict W)) ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
            eLpNorm (fun p => f m p - f n p) 2 (μ.restrict W) < ENNReal.ofReal ε
    ∀ (i : I) (W : Set X) (r : Fin 4 → X → V),
      W ⊆ valid i →
      Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
        b.repr (bracket (r j z) (b l)) o =
          CovariantWeakSobolev.connectionCoefficient V D.val b a j o l z)
        (fun s => ∃ B : X → X →L[ℝ] V →L[ℝ] V,
          ASDAdjoint.CoverConnectionCondition E (C s) J S.reference.val.val D B ∧
          ∀ j z, z ∈ W → bracket (r j z) = B z (e j)) i →
      ∀ (c : X) (L : X ≃L[ℝ] X) (U : Set X),
        let α := fun z => c + L z
        let Reg := fun y : X => Sum.elim (fun _ : P => True)
          (fun s => y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
        IsOpen U → α '' U ⊆ W → (∀ z ∈ U, Reg (α z)) →
        ∀ (K : Set X) (Y : X → Matrix2) (A : ℕ → X → Matrix2),
          U ⊆ K → (∀ n, ContDiff ℝ ∞ (A n)) →
          (∀ᵐ z ∂(volume : Measure X).restrict K, Tendsto (fun n => A n z) atTop (𝓝 (Y z))) →
          (∀ z ∈ U, Via i (α z) 0 fun q _ =>
            ∀ B, Frame i (α z) q B → ∀ v, op (Y z) (B v) = B (γ.map q v)) →
        (∀ (O Q : Set X), IsOpen O → IsCompact Q → Q ⊆ O → Q ⊆ K →
    ∀ (F G : X → X), ContDiffOn ℝ ∞ F O →
      (∀ z ∈ O, ContDiffAt ℝ ∞ G (F z) ∧ G (F z) = z ∧
        ∀ᶠ y in 𝓝 (F z), F (G y) = y) →
      ∀ (C₀ : Fin 4 → X → F₀ →L[ℝ] F₀) (Γ : X → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ i, ContDiffOn ℝ ∞ (fun z => C₀ i (F z)) O) →
        (∀ i j l, ContDiffOn ℝ ∞ (fun z => Γ (F z) i j l) O) →
        let Word := fun k : ℕ => Fin k → Fin 4
        let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (L : X → Matrix2 →L[ℝ] F₀), ContDiffOn ℝ ∞ L O →
        ∃ D : ∀ p : ℕ, (X → F₀) → Word p → X → F₀,
          (∀ f w, D 0 f w = f) ∧
          (∀ p f i (w : Word p) y, D (p+1) f (Fin.cons i w) y =
            fderiv ℝ (D p f w) y (d i) + C₀ i y (D p f w y) -
              ∑ l : Fin p, ∑ j : Fin 4, Γ y i (w l) j • D p f (Function.update w l j) y) ∧
          ∀ f : ℕ → X → F₀, (∀ n z, z ∈ O → f n (F z) = L z (A n z)) →
            ∀ p, p ≤ S.order → ∀ w : Word p,
              let B := fun n z => D p (f n) w (F z)
              let ρ := (volume : Measure X).restrict Q
              (∀ n, MemLp (B n) 2 ρ) ∧
              ∃ u : X → F₀, MemLp u 2 ρ ∧
                Tendsto (fun n => eLpNorm (fun z => B n z - u z) 2 ρ) atTop (𝓝 0)) →
        ∀ x ∈ U, ∃ (D₁ : Set X) (W₁ : Set P) (a : ℕ → T 0)
          (ha : ∀ n, CovariantSobolev.SmoothTensor F₀ (a n)),
          IsOpen D₁ ∧ x ∈ D₁ ∧ D₁ ⊆ U ∧ Good W₁ a ha ∧
          ∀ z ∈ D₁, Via i (α z) 0 fun q _ =>
            q ∈ W₁ ∧ (∃ B, Frame i (α z) q B) ∧
            ∀ n B, Frame i (α z) q B → ∀ v,
              op (A n z) (B v) = B (ASDAdjoint.FrobeniusEnd.toEnd _ (a n q Fin.elim0) v) := by
  intro Knot disk ν omega S G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P D X V b H
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro I C χ valid e op Tr obs Frame Tan Via F₀ T
  let _ : MeasurableSpace P := borel _
  intro g μ rank R Approx hS hν γ a₀ Good i W r hW hr c L U α Reg hU hα hreg K Y A hUK hA hlim hγ hword x hx
  obtain ⟨p,O,φ,ψ,hO,hxO,hOU,hφx,hφ,hψ,hVia,hFrame,hSmooth⟩ :=
    a_single_centered_inverse_reads_every_genuine_smooth_tensor_in_all_the_acting_frames_on_either_lift
      S hν i W r hW hr c L U hU hα hreg x hx
  let base := fun y => (χ p).symm (χ p p + y)
  let q := fun z => base (φ z)
  let Act := fun (z : X) => Frame i (α z) (q z)
  obtain ⟨D,M,hD,hxD,hDO,hdom,hM,hequiv,hreal⟩ :=
    smooth_action_on_genuine_end_sections_produces_a_common_smooth_inverse_and_a_simultaneous_native_realization
      S p x O φ ψ hO hxO hφx hφ hψ Act hFrame hSmooth
  choose a ha haread using fun n => hreal (A n) (hA n)
  obtain ⟨δ,hδ,hQD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hxD)
  let Q := Metric.closedBall x δ
  have hQ : IsCompact Q := isCompact_closedBall x δ
  have hxQ : x ∈ interior Q := mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds x hδ)
  have hDU : D ⊆ U := hDO.trans hOU
  have hQK : Q ⊆ K := hQD.trans (hDU.trans hUK)
  let Regular := fun (k : I) (y : X) => Sum.elim (fun _ : P => True)
    (fun s => y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) k
  have via_iff : ∀ (k : I) (y : X) (b : P), Regular k y →
      (Via k y 0 fun t _ => t = b) → ∀ B : P → Prop, (Via k y 0 fun t _ => B t) ↔ B b := by
    intro k y b hy hb B
    cases k with
    | inl t =>
      change (χ t).symm y = b at hb
      rw [← hb]
      exact Iff.rfl
    | inr s =>
      have h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart := hy
      have he : ASDAdjoint.coverPoint ν (C s).chart ⟨y,h⟩ = b := hb h
      constructor
      · intro hB
        rw [← he]
        exact hB h
      · intro hB h'
        rw [← he] at hB
        exact hB
  have transVia : ∀ z ∈ D, ∀ B : P → Prop, (Via i (α z) 0 fun t _ => B t) ↔ B (q z) :=
    fun z hz => via_iff i (α z) (q z) (hreg z (hDU hz)) (hVia z (hDO hz))
  let tr := trivializationAt F₀ (ASDWeightedGauge.EndFiber E) p
  let get := fun (b : T 0) (y : X) =>
    tr.continuousLinearMapAt ℝ (base y) (b (base y) Fin.elim0)
  have hzero : ∀ᵐ z ∂(volume : Measure X).restrict Q,
      Tendsto (fun n => get (a n) (φ z)) atTop (𝓝 (get a₀ (φ z))) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQK hlim,
      ae_restrict_mem hQ.measurableSet] with z hz hzQ
    have hzD := hQD hzQ
    have hg : get a₀ (φ z) = M z (Y z) := by
      apply (hequiv z hzD a₀ (Y z)).mpr
      exact (transVia z hzD (fun t => ∀ B, Frame i (α z) t B → ∀ v,
        op (Y z) (B v) = B (γ.map t v))).mp (hγ z (hDU hzD))
    rw [hg]
    exact ((M z).continuous.continuousAt.tendsto.comp hz).congr'
      (Eventually.of_forall fun n => (haread n z hzD).1.symm)
  have hφD := hφ.mono hDO
  have hψD := fun z (hz : z ∈ D) => hψ z (hDO hz)
  refine ⟨interior Q,q '' interior Q,a,ha,isOpen_interior,hxQ,
    interior_subset.trans (hQD.trans hDU),?_,?_⟩
  · refine one_local_slot_sequence_on_a_true_branch_gives_both_the_gauge_limit_and_every_positive_native_cauchy_test
      S hS hν γ p D Q φ ψ hD hQ hQD hφD hψD hdom a ha hzero ?_
    intro C₀ Γ hC hΓ
    obtain ⟨Der,hbase,hstep,htest⟩ := hword D Q hD hQ hQD hQK φ ψ hφD hψD C₀ Γ
      (fun j => (hC j).comp hφD (fun z hz => hdom ⟨z,hz,rfl⟩))
      (fun j k l => (hΓ j k l).comp hφD (fun z hz => hdom ⟨z,hz,rfl⟩)) M hM
    exact ⟨Der,hbase,hstep,htest (fun n => get (a n)) (fun n z hz => (haread n z hz).1)⟩
  · intro z hz
    have hzD : z ∈ D := hQD (interior_subset hz)
    apply (transVia z hzD (fun t =>
      t ∈ q '' interior Q ∧ (∃ B, Frame i (α z) t B) ∧
        ∀ n B, Frame i (α z) t B → ∀ v,
          op (A n z) (B v) = B (ASDAdjoint.FrobeniusEnd.toEnd _ (a n t Fin.elim0) v))).mpr
    exact ⟨⟨z,hz,rfl⟩,hFrame z (hDO hzD),fun n => (haread n z hzD).2⟩

end KnotHolonomy.ProofExecution20261113.OriginalEveryRegularPointOfOneTrueLiftHasTheSameSmoothGaugeSequenceAndFullPhysicalTests
