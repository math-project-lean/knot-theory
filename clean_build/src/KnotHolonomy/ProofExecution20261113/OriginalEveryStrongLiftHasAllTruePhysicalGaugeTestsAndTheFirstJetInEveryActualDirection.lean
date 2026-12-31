import KnotHolonomy.ProofExecution20261113.OriginalAllTrueSmoothCoordinatesReadTheSameStrongLocalMatrixCoreThroughEveryGaugeOrder
import KnotHolonomy.ProofExecution20261113.OriginalEveryRegularPointOfOneTrueLiftHasTheSameSmoothGaugeSequenceAndFullPhysicalTests
import KnotHolonomy.ProofExecution20261113.OriginalTheSameFirstMetricEndLimitReadsEveryTrueMatrixDerivativeOnBothRegularLiftTypes
import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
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
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalAllTrueSmoothCoordinatesReadTheSameStrongLocalMatrixCoreThroughEveryGaugeOrder OriginalEveryRegularPointOfOneTrueLiftHasTheSameSmoothGaugeSequenceAndFullPhysicalTests OriginalTheSameFirstMetricEndLimitReadsEveryTrueMatrixDerivativeOnBothRegularLiftTypes

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryStrongLiftHasAllTruePhysicalGaugeTestsAndTheFirstJetInEveryActualDirection

universe u

private theorem regular_local_ae {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z]
    [SecondCountableTopology Z] [OpensMeasurableSpace Z]
    {m : Measure Z} {U : Set Z} (hU : IsOpen U) (R : Z → Prop)
    (hR : IsOpen {z | R z}) {p : Z → Prop}
    (hbad : ∀ z, ¬ R z → p z)
    (hgood : ∀ z ∈ U, R z → ∃ D : Set Z, IsOpen D ∧ z ∈ D ∧ ∀ᵐ w ∂m.restrict D, p w) :
    ∀ᵐ z ∂m.restrict U, p z := by
  let S := U ∩ {z | R z}
  have hex : ∀ z, ∃ D : Set Z, z ∈ S → IsOpen D ∧ z ∈ D ∧ ∀ᵐ w ∂m.restrict D, p w := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨D, hD⟩ := hgood z hz.1 hz.2
      exact ⟨D, fun _ => hD⟩
    · exact ⟨∅, fun h => (hz h).elim⟩
  choose D hD using hex
  obtain ⟨t, ht, hc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := D) (s := S) (fun z hz => mem_nhdsWithin_of_mem_nhds
      ((hD z hz).1.mem_nhds (hD z hz).2.1))
  have hs : ∀ᵐ z ∂m.restrict S, p z :=
    ae_restrict_of_ae_restrict_of_subset hcov
      ((ae_restrict_biUnion_iff D hc p).2 fun z hz => (hD z (ht hz)).2.2)
  apply (ae_restrict_iff' hU.measurableSet).2
  filter_upwards [(ae_restrict_iff' (hU.inter hR).measurableSet).1 hs] with z hz
  intro h
  by_cases hr : R z
  · exact hz ⟨h, hr⟩
  · exact hbad z hr

theorem one_local_strong_matrix_and_all_its_regular_branches_supply_the_native_candidates_and_the_exact_first_matrix_action :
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
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    S.GeometryConditions → 0 < ν → S.order = 4 →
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
    ∀ (i : I) (ρ : ℝ) (r : Fin 4 → X → V),
      let c := ctr i
      let W := Metric.ball c ρ
      0 < ρ → Metric.closedBall c ρ ⊆ valid i →
      (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) →
      Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
        b.repr (bracket (r j z) (b l)) o =
          CovariantWeakSobolev.connectionCoefficient V D.val b a j o l z)
        (fun s => ∃ B : X → X →L[ℝ] V →L[ℝ] V,
          ASDAdjoint.CoverConnectionCondition E (C s) J S.reference.val.val D B ∧
          ∀ j z, z ∈ W → bracket (r j z) = B z (e j)) i →
      ∀ (L : X ≃L[ℝ] X) (U : Set X),
        let α := fun z => c + L z
        let Reg := fun y : X => Sum.elim (fun _ : P => True)
          (fun s => y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
        IsOpen U → U ⊆ Metric.closedBall (0 : X) 1 →
        α '' Metric.closedBall (0 : X) 1 ⊆ W →
        ∀ Y : X → Matrix2, (∀ x ∈ U, StrongWithRowsAt 3 x (fun _ => Y)) →
          (∀ z ∈ U, Via i (α z) 0 fun q _ =>
            ∀ B, Frame i (α z) q B → ∀ v, op (Y z) (B v) = B (γ.map q v)) →
        (∀ x ∈ U, ∃ (K : Set X) (A : ℕ → X → Matrix2),
          IsCompact K ∧ x ∈ interior K ∧ K ⊆ U ∧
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
                Tendsto (fun n => eLpNorm (fun z => B n z - u z) 2 ρ) atTop (𝓝 0)) ∧
        ∀ x ∈ interior K, Reg (α x) → ∃ (D₁ : Set X) (W₁ : Set P) (a : ℕ → T 0)
          (ha : ∀ n, CovariantSobolev.SmoothTensor F₀ (a n)),
          IsOpen D₁ ∧ x ∈ D₁ ∧ D₁ ⊆ interior K ∧ (∀ y ∈ D₁, Reg (α y)) ∧ Good W₁ a ha ∧
          ∀ z ∈ D₁, Via i (α z) 0 fun q _ =>
            q ∈ W₁ ∧ (∃ B, Frame i (α z) q B) ∧
            ∀ n B, Frame i (α z) q B → ∀ v,
              op (A n z) (B v) = B (ASDAdjoint.FrobeniusEnd.toEnd _ (a n q Fin.elim0) v)) ∧
        ∀ J₁ : T 1,
          (∀ (W₁ : Set P) (a : ℕ → T 0) (ha : ∀ n, CovariantSobolev.SmoothTensor F₀ (a n)),
            Good W₁ a ha → Approx 1 W₁ (fun n => endFirstTensor E H g S.nativeEnd.val (a n) (ha n)) J₁) →
          ∀ᵐ z ∂(volume : Measure X).restrict U, ∀ j : Fin 4,
            Via i (α z) (L (e j)) fun p v =>
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F → ∀ x,
                let R₁ := matrixRead (∑ l : Fin 4, (L (e j)).ofLp l • r l (α z))
                op (fderiv ℝ Y z (e j) + R₁ * Y z - Y z * R₁) (F x) =
                  F (ASDAdjoint.FrobeniusEnd.toEnd _ (J₁ p (fun _ => v)) x) := by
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
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ rank R Approx ctr hS hν hord γ a₀ Good i ρ r c W hρ hvalid hc hr L U α Reg hU hsub hα Y hY hγ
  have ho : IsOpen {z | Reg (α z)} := by
    have ho' : IsOpen {y | Reg y} := by
      unfold Reg
      cases i with
      | inl a => exact isOpen_univ
      | inr s => exact (C s).offAxis_open
    exact ho'.preimage (show Continuous α from continuous_const.add L.continuous)
  have hcore : (∀ x ∈ U, ∃ (K : Set X) (A : ℕ → X → Matrix2),
          IsCompact K ∧ x ∈ interior K ∧ K ⊆ U ∧
        (∀ n, ContDiff ℝ ∞ (A n)) ∧
        (∀ᵐ z ∂(volume : Measure X).restrict K, Tendsto (fun n => A n z) atTop (𝓝 (Y z)) ∧
          ∀ j : Fin 4, Tendsto (fun n => fderiv ℝ (A n) z (e j)) atTop
            (𝓝 (fderiv ℝ Y z (e j)))) ∧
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
                Tendsto (fun n => eLpNorm (fun z => B n z - u z) 2 ρ) atTop (𝓝 0)) ∧
        ∀ x ∈ interior K, Reg (α x) → ∃ (D₁ : Set X) (W₁ : Set P) (a : ℕ → T 0)
          (ha : ∀ n, CovariantSobolev.SmoothTensor F₀ (a n)),
          IsOpen D₁ ∧ x ∈ D₁ ∧ D₁ ⊆ interior K ∧ (∀ y ∈ D₁, Reg (α y)) ∧ Good W₁ a ha ∧
          ∀ z ∈ D₁, Via i (α z) 0 fun q _ =>
            q ∈ W₁ ∧ (∃ B, Frame i (α z) q B) ∧
            ∀ n B, Frame i (α z) q B → ∀ v,
              op (A n z) (B v) = B (ASDAdjoint.FrobeniusEnd.toEnd _ (a n q Fin.elim0) v)) := by
    intro x hx
    obtain ⟨δ, hδ, hK, A, hA, hAE, _, _, _, hall⟩ :=
      one_matrix_sequence_and_its_true_first_rows_control_all_covariant_limits_in_any_regular_coordinates
        x 3 Y U hU hx (hY x hx)
    let K := Metric.closedBall x δ
    have hslot :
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
                    Tendsto (fun n => eLpNorm (fun z => B n z - u z) 2 ρ) atTop (𝓝 0)) := by
      intro O Q hO hQ hQO hQK f g₁ hf hg C₀ Γ hC hΓ Word d M hM
      obtain ⟨D₂, hzero, hsucc, htest⟩ := hall O Q hO hQ hQO hQK f g₁ hf hg C₀ Γ hC hΓ M hM
      refine ⟨D₂,hzero,hsucc,?_⟩
      intro f₁ hf₁ p hp
      exact htest f₁ hf₁ p (by rw [hord] at hp; exact hp)
    refine ⟨K, A, isCompact_closedBall _ _, interior_maximal Metric.ball_subset_closedBall
      Metric.isOpen_ball (Metric.mem_ball_self hδ), hK, hA, ?_, hslot, ?_⟩
    · filter_upwards [hAE] with z hz
      refine ⟨hz.1, ?_⟩
      intro j
      unfold e
      rw [EuclideanSpace.basisFun_apply]
      exact hz.2 j
    let O := interior K ∩ {z | Reg (α z)}
    have hOK : O ⊆ K := fun _ hz => interior_subset hz.1
    have hOU : O ⊆ U := hOK.trans hK
    intro y hy hreg
    obtain ⟨D₁, W₁, a, ha, hd, hyd, hdo, hgood, hact⟩ :=
      one_matrix_sequence_realizes_every_local_physical_gauge_approximation_and_all_native_jet_tests_on_both_chart_types
        S hS hν γ i W r (Metric.ball_subset_closedBall.trans hvalid) hr c L O
        (isOpen_interior.inter ho) ((Set.image_mono (hOU.trans hsub)).trans hα)
        (fun _ hz => hz.2) K Y A hOK hA (hAE.mono fun _ h => h.1)
        (fun z hz => hγ z (hOU hz)) hslot y ⟨hy,hreg⟩
    exact ⟨D₁,W₁,a,ha,hd,hyd,fun _ hz => (hdo hz).1,fun _ hz => (hdo hz).2,hgood,hact⟩
  constructor
  · intro x hx
    obtain ⟨K,A,hk,hxk,hku,_,_,hslot,hrest⟩ := hcore x hx
    exact ⟨K,A,hk,hxk,hku,hslot,hrest⟩
  intro J₁ hJ
  apply regular_local_ae hU (fun z => Reg (α z)) ho
  · intro z hz j
    unfold Reg at hz
    unfold Via
    cases i with
    | inl a => exact (hz trivial).elim
    | inr s => exact fun h => (hz h).elim
  intro x hx hreg
  obtain ⟨K,A,_,hxk,hku,hA,hAE,_,hrest⟩ := hcore x hx
  obtain ⟨D₁,W₁,a,ha,hd,hxd,hdk,hdr,hgood,hact⟩ := hrest x hxk hreg
  have hdK : D₁ ⊆ K := hdk.trans interior_subset
  obtain ⟨_,_,hm,ht,hl⟩ := hJ W₁ a ha hgood
  let Act := fun (z : X) (q : P) =>
    q ∈ W₁ ∧ (∃ B, Frame i (α z) q B) ∧
      ∀ n B, Frame i (α z) q B → ∀ v,
        op (A n z) (B v) = B (ASDAdjoint.FrobeniusEnd.toEnd _ (a n q Fin.elim0) v)
  let Witness := fun (n : ℕ) (z : X) (q : P) =>
    ∃ B : E.Fiber q ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) q B ∧
      ∀ v, op (A n z) (B v) = B (ASDAdjoint.FrobeniusEnd.toEnd _ (a n q Fin.elim0) v)
  have viaMap (i' : I) (y : X) (M N : P → Prop)
      (h : Via i' y 0 (fun q _ => M q)) (f : ∀ q, M q → N q) :
      Via i' y 0 (fun q _ => N q) := by
    cases i' with
    | inl a => exact f _ h
    | inr s => exact fun h' => f _ (h h')
  refine ⟨D₁,hd,hxd,?_⟩
  refine one_actual_local_approximation_reads_the_first_covariant_jet_in_all_frames_and_each_ordinary_or_punctured_direction
    S hS i ρ r hρ hvalid hc hr L D₁ hd (hdK.trans (hku.trans hsub)) hα hdr
    W₁ a ha J₁ Y A hgood.1.measurableSet ?_ hm ht hl ?_ ?_
  · intro z hz
    exact viaMap i (α z) (Act z) (fun q => q ∈ W₁) (hact z hz) (fun _ h => h.1)
  · intro n
    refine ⟨(hA n).continuous.continuousOn, ?_⟩
    filter_upwards [ae_restrict_mem (μ := (volume : Measure X)) hd.measurableSet] with z hz
    refine viaMap i (α z) (Act z) (Witness n z) (hact z hz) ?_
    intro q h
    obtain ⟨B,hB⟩ := h.2.1
    exact ⟨B,hB,h.2.2 n B hB⟩
  · exact ae_restrict_of_ae_restrict_of_subset hdK hAE

end KnotHolonomy.ProofExecution20261113.OriginalEveryStrongLiftHasAllTruePhysicalGaugeTestsAndTheFirstJetInEveryActualDirection
