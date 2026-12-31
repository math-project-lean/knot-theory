import KnotHolonomy.ProofExecution20261113.OriginalEverySingularFiberFitsOneStrongLiftAndItsOwnLocalPhysicalMeasureComparison
import KnotHolonomy.ProofExecution20261113.OriginalARealStrongLiftSuppliesEveryGaugeTestAndOneSquareBoundAroundEachMissingPoint
import KnotHolonomy.ProofExecution20261113.OriginalACommonSquareBoundOnOneWholeLiftControlsTheGenuineGaugeJetEvenAtTheDeletedAxis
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
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothEndTensorEntersItsActualL2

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
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalEverySingularFiberFitsOneStrongLiftAndItsOwnLocalPhysicalMeasureComparison OriginalARealStrongLiftSuppliesEveryGaugeTestAndOneSquareBoundAroundEachMissingPoint OriginalACommonSquareBoundOnOneWholeLiftControlsTheGenuineGaugeJetEvenAtTheDeletedAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTheEntireGlobalContinuousGaugeHasAllActualLocalJetsAndNeedsOnlyItsTwoExteriorBounds

universe u

theorem every_true_local_strong_matrix_reading_supplies_one_gauge_jet_on_the_whole_complement_with_only_exterior_mass_remaining :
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
    let M := Completion.Ambient disk
    let Jet := ASDWeightedGauge.WeakJets E S.order
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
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
      let Has := fun (i : I) (ρ : ℝ) (r : Fin 4 → X → V)
          (L : X ≃L[ℝ] X) (U : Set X) (Y : X → Matrix2) =>
        let c := ctr i
        let W := Metric.ball c ρ
        let α := fun z => c + L z
        0 < ρ ∧ Metric.closedBall c ρ ⊆ valid i ∧
        (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) ∧
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D.val b a j o l z)
          (fun s => ∃ B : X → X →L[ℝ] V →L[ℝ] V,
            ASDAdjoint.CoverConnectionCondition E (C s) J S.reference.val.val D B ∧
            ∀ j z, z ∈ W → bracket (r j z) = B z (e j)) i ∧
        IsOpen U ∧ U ⊆ Metric.closedBall (0 : X) 1 ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        (∀ x ∈ U, StrongWithRowsAt 3 x (fun _ => Y)) ∧
        (∀ z ∈ U, Via i (α z) 0 fun q _ =>
          ∀ B, Frame i (α z) q B → ∀ v, op (Y z) (B v) = B (γ.map q v))
      let Fits := fun (J : Jet) =>
        ∀ (W : Set P) (a : ℕ → T 0) (ha : ∀ n, CovariantSobolev.SmoothTensor F₀ (a n)),
          Good W a ha → ∀ j : Fin (S.order+1), Approx (rank j.val) W
            (fun n => smoothEndJetTensor E H g S.reference.val.val S.nativeEnd (a n) (ha n) j.val) (J j)
      let Admit := fun (J : Jet) =>
        (∀ j : Fin S.order, CovariantWeakSobolev.WeakCovariantDerivative F₀ g S.nativeEnd.val
          ASDWeightedGauge.endCoefficientBasis (J j.castSucc) (J j.succ)) ∧
        ∀ j : Fin S.order, MemLp (CovariantWeakSobolev.weightedTensor F₀ g
          ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (J j.succ)) 2 μ
      ∀ hm : 0 < S.order,
        (∀ p₀ : M, ∃ (i : I) (ρ : ℝ) (r : Fin 4 → X → V) (L : X ≃L[ℝ] X)
          (Z : Set M) (U : Set X) (Y : X → Matrix2),
          let α := fun z => ctr i + L z
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ U ∧
          Has i ρ r L U Y) →
        ∃ T₁ : Jet, T₁ 0 = a₀ ∧ Fits T₁ ∧
          (∀ j : Fin (S.order+1), Measurable (R (rank j.val) (T₁ j))) ∧
          (∀ j : Fin S.order, ∀ p₀ : M, ∃ Z : Set M, IsOpen Z ∧ p₀ ∈ Z ∧
            MemLp (R (rank j.succ.val) (T₁ j.succ)) 2 (μ.restrict ((Subtype.val : P → M) ⁻¹' Z))) ∧
          ((∀ j : Fin S.order, ∃ K : Set M, IsCompact K ∧
            MemLp (R (rank j.succ.val) (T₁ j.succ)) 2 (μ.restrict ((Subtype.val : P → M) ⁻¹' Kᶜ))) →
            Admit T₁) ∧
          ∀ (i : I) (ρ : ℝ) (r : Fin 4 → X → V) (L : X ≃L[ℝ] X) (U : Set X)
            (Y : X → Matrix2), Has i ρ r L U Y →
            let α := fun z => ctr i + L z
            let J₁ := T₁ (⟨1,Nat.succ_lt_succ hm⟩ : Fin (S.order+1))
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
  intro g μ rank R Approx ctr M Jet proj valid₀ hg hmeas hν horder γ a₀ Good Has Fits Admit hm windows
  let tests := fun (i : I) (ρ : ℝ) (r : Fin 4 → X → V) (L : X ≃L[ℝ] X)
      (U : Set X) (Y : X → Matrix2) (h : Has i ρ r L U Y) =>
    the_same_chart_reads_the_first_derivative_and_contributes_the_full_native_positive_mass_on_the_deleted_fiber
      S hg hν horder γ i ρ r h.1 h.2.1 h.2.2.1 h.2.2.2.1 L U
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 Y h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2
  have cover : ∀ p : P, ∃ (W : Set P) (a : ℕ → T 0)
      (ha : ∀ n, CovariantSobolev.SmoothTensor F₀ (a n)), p ∈ W ∧ Good W a ha := by
    intro p
    obtain ⟨i, ρ, r, L, Z, U, Y, hp, _, he, hu, h⟩ := windows p.val
    have hmz : p.val ∈ Z := interior_subset hp
    rw [← he] at hmz
    obtain ⟨z, hz, hz'⟩ := hmz
    have ht := (tests i ρ r L U Y h).1 z (hu hz)
    cases i with
    | inl a =>
      have eq : (χ a).symm (ctr (.inl a) + L z) = p := Subtype.ext hz'
      rw [← eq]
      exact ht trivial
    | inr s =>
      have hoff : ctr (.inr s) + L z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart := by
        refine ⟨hz.1, ?_⟩
        change proj (.inr s) (ctr (.inr s) + L z) ∉ Set.range (Completion.surfaceMap disk)
        change proj (.inr s) (ctr (.inr s) + L z) = p.val at hz'
        rw [hz']
        exact p.property
      have eq : ASDAdjoint.coverPoint ν (C s).chart ⟨ctr (.inr s) + L z, hoff⟩ = p :=
        Subtype.ext hz'
      rw [← eq]
      exact ht hoff hoff
  obtain ⟨T₁, hzero, hfit, hfirst, hread, hpull, hadmit⟩ :=
    all_passing_native_tests_and_one_integrable_slot_limit_on_the_lift_suffice_even_when_the_chart_meets_the_axis
      S hg hmeas γ hm cover
  have mass : ∀ j : Fin S.order, ∀ p₀ : M, ∃ Z : Set M, IsOpen Z ∧ p₀ ∈ Z ∧
      MemLp (R (rank j.succ.val) (T₁ j.succ)) 2 (μ.restrict ((Subtype.val : P → M) ⁻¹' Z)) := by
    intro j p₀
    by_cases hr : ∃ p : P, p.val = p₀
    · obtain ⟨p, rfl⟩ := hr
      obtain ⟨W, a, ha, hp, hw⟩ := cover p
      obtain ⟨Z, ho, he⟩ := (isOpen_induced_iff (f := (Subtype.val : P → M))).mp hw.1
      refine ⟨Z, ho, ?_, ?_⟩
      · exact (show p ∈ (Subtype.val : P → M) ⁻¹' Z by rw [he]; exact hp)
      · rw [he]
        exact (hfit W a ha hw j.succ).2.2.2.1
    have hsing : ∀ p : P, p.val ≠ p₀ := fun p h => hr ⟨p, h⟩
    obtain ⟨i, ρ, r, L, Z, U, Y, hp, hc, he, hu, h⟩ := windows p₀
    cases i with
    | inl a =>
      have hmz : p₀ ∈ Z := interior_subset hp
      rw [← he] at hmz
      obtain ⟨z, _, hz⟩ := hmz
      exact (hsing ((χ a).symm (ctr (.inl a) + L z)) hz).elim
    | inr s =>
      obtain ⟨x, hx, _, _, hloc⟩ :=
        a_unique_axis_fiber_localizes_the_native_measure_to_any_prescribed_regularized_inverse_neighborhood
          S hg s (ctr (.inr s)) ρ L Z p₀ (h.2.2.1 s rfl) h.1 h.2.1 hp hc he hsing
      obtain ⟨K, _, hxK, hk, htest⟩ :=
        (tests (.inr s) ρ r L U Y h).2.2 s rfl x (hu hx)
      obtain ⟨D₀, Q, q, ho, hpD, _, _, hQ, hq, hac, hdom, hae⟩ :=
        hloc K hxK ((image_mono (hk.trans h.2.2.2.2.2.1)).trans h.2.2.2.2.2.2.1)
      exact ⟨D₀, ho, hpD,
        htest Q q ((Subtype.val : P → M) ⁻¹' D₀) hQ hq hac hdom hae T₁ hpull j⟩
  refine ⟨T₁, hzero, hfit, fun j => (hread j).1, mass, hadmit mass, ?_⟩
  intro i ρ r L U Y h α J₁
  exact (tests i ρ r L U Y h).2.1 J₁ hfirst

end KnotHolonomy.ProofExecution20261113.OriginalTheEntireGlobalContinuousGaugeHasAllActualLocalJetsAndNeedsOnlyItsTwoExteriorBounds
