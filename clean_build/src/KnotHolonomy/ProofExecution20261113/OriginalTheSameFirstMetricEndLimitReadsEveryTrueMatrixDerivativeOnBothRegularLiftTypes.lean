import KnotHolonomy.ProofExecution20261113.OriginalEveryRealMatrixApproximationOnARegularLiftReadsTheSameNativeEndDerivative
import KnotHolonomy.ProofExecution20261113.OriginalFirstMetricEndReadoutsRecoverEveryTrueTangentDerivativeOnTheSameRegularPatch
import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalNullExceptionPullsBackToTheTrueAffineLiftInBothCharts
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
open OriginalEveryRealMatrixApproximationOnARegularLiftReadsTheSameNativeEndDerivative OriginalFirstMetricEndReadoutsRecoverEveryTrueTangentDerivativeOnTheSameRegularPatch OriginalEveryPhysicalNullExceptionPullsBackToTheTrueAffineLiftInBothCharts
open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse EndHigherCovariantJets
set_option maxHeartbeats 1600000000
set_option maxRecDepth 168000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFirstMetricEndLimitReadsEveryTrueMatrixDerivativeOnBothRegularLiftTypes

universe u

theorem one_actual_local_approximation_reads_the_first_covariant_jet_in_all_frames_and_each_ordinary_or_punctured_direction :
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
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    let F₀ := ASDWeightedGauge.EndModel
    let T := fun j : ℕ => CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) j
    let R := fun A : T 1 => globalReadout E H g standardEndBasis A
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    S.GeometryConditions →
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
        α '' Metric.closedBall (0 : X) 1 ⊆ W → (∀ z ∈ U, Reg (α z)) →
        ∀ (D₀ : Set P) (A : ℕ → T 0) (hA : ∀ n, CovariantSobolev.SmoothTensor F₀ (A n))
          (J₁ : T 1) (Y : X → Matrix2) (B₁ : ℕ → X → Matrix2),
          let B := fun n => endFirstTensor E H g S.nativeEnd.val (A n) (hA n)
          let s := fun (n : ℕ) (p : P) => A n p Fin.elim0
          MeasurableSet D₀ → (∀ z ∈ U, Via i (α z) 0 fun p _ => p ∈ D₀) →
          (∀ n, MemLp (R (B n)) 2 (μ.restrict D₀)) →
          MemLp (R J₁) 2 (μ.restrict D₀) →
          Tendsto (fun n => eLpNorm (fun p => R (B n) p - R J₁ p) 2 (μ.restrict D₀))
            atTop (𝓝 0) →
          (∀ n, ContinuousOn (B₁ n) U ∧
            ∀ᵐ z ∂(volume : Measure X).restrict U,
              Via i (α z) 0 fun p _ =>
                ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F ∧
                  ∀ x, op (B₁ n z) (F x) = F (ASDAdjoint.FrobeniusEnd.toEnd _ (s n p) x)) →
          (∀ᵐ z ∂(volume : Measure X).restrict U, Tendsto (fun n => B₁ n z) atTop (𝓝 (Y z)) ∧
            ∀ j : Fin 4, Tendsto (fun n => fderiv ℝ (B₁ n) z (e j)) atTop
              (𝓝 (fderiv ℝ Y z (e j)))) →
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
  intro I C χ valid e op Tr obs Frame Tan Via
  let _ : MeasurableSpace P := borel _
  intro g μ F₀ T R ctr hg i ρ r c W hρ hvalid hcenter hr L U α Reg hU hUB hBW hReg D₀ A hA J₁ Y B₁ B s hm hD hB hJ hlim happ hmat
  obtain ⟨hs, φ, hφ, hjet⟩ :=
    a_local_first_readout_limit_selects_one_subsequence_reading_the_actual_end_derivative_on_every_tangent_and_fiber
      S D₀ A hA J₁ hB hJ hlim
  let Q := fun p : P => p ∈ D₀ → ∀ (v : Tan p) (x : E.Fiber p),
    Tendsto (fun n => ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val (s (φ n)) p v) x)
      atTop (𝓝 (ASDAdjoint.FrobeniusEnd.toEnd _ (J₁ p (fun _ => v)) x))
  have hQ : ∀ᵐ p ∂μ, Q p := (ae_restrict_iff' hm).mp hjet
  obtain ⟨hord, haxis⟩ :=
    every_actual_physical_full_measure_property_holds_on_both_normalized_lifts_with_the_literal_full_cover_points
      S hg Q hQ
  have hqa : ∀ᵐ z ∂(volume : Measure X).restrict U, Via i (α z) 0 (fun p _ => Q p) := by
    cases i with
    | inl a =>
      exact hord a ρ L U (fun _ hz => (hvalid hz).1) hBW hUB
    | inr t =>
      filter_upwards [haxis t c ρ L U (hcenter t rfl) hρ hvalid hBW hUB] with z hz
      obtain ⟨h, hq⟩ := hz
      intro _
      exact hq
  have hw : W ⊆ valid i := Metric.ball_subset_closedBall.trans hvalid
  have hu : α '' U ⊆ W := (Set.image_mono hUB).trans hBW
  have hlaw (n : ℕ) :=
    (a_single_actual_frame_almost_everywhere_recovers_the_entire_first_matrix_law_on_an_affine_regular_lift
      S i W r hw hr c L U hU hu hReg (s n) (B₁ n) (hs n) (happ n).1 (happ n).2).2
  filter_upwards [hqa, hmat, ae_restrict_mem hU.measurableSet] with z hq hzlim hz
  intro j
  let R₁ := matrixRead (∑ l : Fin 4, (L (e j)).ofLp l • r l (α z))
  let M := fun n => fderiv ℝ (B₁ n) z (e j) + R₁ * B₁ n z - B₁ n z * R₁
  let M₀ := fderiv ℝ Y z (e j) + R₁ * Y z - Y z * R₁
  have hconst : Tendsto (fun _ : ℕ => R₁) atTop (𝓝 R₁) := tendsto_const_nhds
  have ht : Tendsto M atTop (𝓝 M₀) :=
    ((hzlim.2 j).add (hconst.mul hzlim.1)).sub (hzlim.1.mul hconst)
  have pass (p : P) (v : Tan p) (hp : Q p) (hd : p ∈ D₀)
      (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (x : E.Fiber p)
      (he : ∀ n, op (M n) (F x) =
        F (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val (s n) p v) x)) :
      op M₀ (F x) = F (ASDAdjoint.FrobeniusEnd.toEnd _ (J₁ p (fun _ => v)) x) := by
    let ev : Matrix2 →ₗ[ℂ] SU2Model :=
      { toFun := fun m => op m (F x)
        map_add' := by
          intro a b
          rw [map_add]
          rfl
        map_smul' := by
          intro a b
          rw [map_smul]
          rfl }
    have hleft : Tendsto (fun n => op (M (φ n)) (F x)) atTop (𝓝 (op M₀ (F x))) :=
      (ev.continuous_of_finiteDimensional.tendsto M₀).comp (ht.comp hφ.tendsto_atTop)
    have hright := (F.continuous.tendsto _).comp (hp hd v x)
    exact tendsto_nhds_unique (hleft.congr' (Eventually.of_forall fun n => he (φ n))) hright
  have hd := hD z hz
  have he (n : ℕ) := hlaw n z hz (e j)
  cases i with
  | inl a =>
    intro F hF x
    exact pass _ _ hq hd F x (fun n => he n F hF x)
  | inr t =>
    intro h F hF x
    exact pass _ _ (hq h) (hd h) F x (fun n => he n h F hF x)

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFirstMetricEndLimitReadsEveryTrueMatrixDerivativeOnBothRegularLiftTypes
