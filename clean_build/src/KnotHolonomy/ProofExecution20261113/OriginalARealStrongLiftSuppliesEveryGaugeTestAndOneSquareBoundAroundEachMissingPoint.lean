import KnotHolonomy.ProofExecution20261113.OriginalEveryStrongLiftHasAllTruePhysicalGaugeTestsAndTheFirstJetInEveryActualDirection
import KnotHolonomy.ProofExecution20261113.OriginalAllChartsNearTheAxisShareOneIntegrableBoundForEverySmoothNativeGaugeSequence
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
open OriginalEveryStrongLiftHasAllTruePhysicalGaugeTestsAndTheFirstJetInEveryActualDirection OriginalAllChartsNearTheAxisShareOneIntegrableBoundForEverySmoothNativeGaugeSequence

namespace KnotHolonomy.ProofExecution20261113.OriginalARealStrongLiftSuppliesEveryGaugeTestAndOneSquareBoundAroundEachMissingPoint

universe u

theorem the_same_chart_reads_the_first_derivative_and_contributes_the_full_native_positive_mass_on_the_deleted_fiber :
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
        (∀ z ∈ U, Reg (α z) → Via i (α z) 0 fun p _ =>
          ∃ (W₁ : Set P) (a : ℕ → T 0) (ha : ∀ n, CovariantSobolev.SmoothTensor F₀ (a n)),
            p ∈ W₁ ∧ Good W₁ a ha) ∧
        (∀ J₁ : T 1,
          (∀ (W₁ : Set P) (a : ℕ → T 0) (ha : ∀ n, CovariantSobolev.SmoothTensor F₀ (a n)),
            Good W₁ a ha → Approx 1 W₁ (fun n => endFirstTensor E H g S.nativeEnd.val (a n) (ha n)) J₁) →
          ∀ᵐ z ∂(volume : Measure X).restrict U, ∀ j : Fin 4,
            Via i (α z) (L (e j)) fun p v =>
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F → ∀ x,
                let R₁ := matrixRead (∑ l : Fin 4, (L (e j)).ofLp l • r l (α z))
                op (fderiv ℝ Y z (e j) + R₁ * Y z - Y z * R₁) (F x) =
                  F (ASDAdjoint.FrobeniusEnd.toEnd _ (J₁ p (fun _ => v)) x)) ∧
        ∀ s : Completion.Surface disk, i = .inr s →
          let Ch := C s
          let U₀ := ASDAdjoint.OffAxisSource (G := G) ν Ch.chart
          ∀ x ∈ U, ∃ K : Set X,
            IsCompact K ∧ x ∈ interior K ∧ K ⊆ U ∧
            ∀ (Q : Set X) (projQ : X → P) (Z : Set P),
              let m := (volume : Measure X).restrict Q
              Q ⊆ interior K →
              AEMeasurable projQ m → Measure.map projQ m ≪ μ →
              (∃ b : ℝ≥0∞, b ≠ ⊤ ∧ μ.restrict Z ≤ b • Measure.map projQ m) →
              (∀ᵐ z ∂m, z ∈ Q ∧ ∃ h : α z ∈ U₀,
                projQ z = ASDAdjoint.coverPoint ν Ch.chart ⟨α z,h⟩) →
              ∀ T₁ : ASDWeightedGauge.WeakJets E S.order,
          (∀ (j : Fin S.order) (ρ : Measure (Model 4)) (projQ : Model 4 → P) (Z : Set P),
            AEMeasurable projQ ρ → Measure.map projQ ρ ≪ μ →
            (∃ c : ℝ≥0∞, c ≠ ⊤ ∧ μ.restrict Z ≤ c • Measure.map projQ ρ) →
            let k := rank j.succ.val
            let Word := Fin k → Fin 4
            ∀ (C : ℝ) (v : Word → ℕ → Model 4 → F₀),
              0 < C →
              (∀ w, (∀ n, MemLp (v w n) 2 ρ) ∧
                ∃ f : Model 4 → F₀, MemLp f 2 ρ ∧
                  Tendsto (fun n => eLpNorm (fun z => v w n z - f z) 2 ρ) atTop (𝓝 0)) →
              (∀ᵐ z ∂ρ, ∃ (D : Set (Model 4)) (W : Set P) (a : ℕ → T 0)
                (ha : ∀ n, CovariantSobolev.SmoothTensor F₀ (a n)),
                IsOpen D ∧ z ∈ D ∧ Good W a ha ∧
                ∀ᵐ y ∂ρ.restrict D, projQ y ∈ W ∧
                  ∀ n,
                    let B := smoothEndJetTensor E H g S.reference.val.val S.nativeEnd (a n) (ha n) j.succ.val
                    ‖R k B (projQ y)‖ ≤ C * ∑ w, ‖v w n y‖) →
              MemLp (R k (T₁ j.succ)) 2 (μ.restrict Z)) →
              ∀ j : Fin S.order, MemLp (R (rank j.succ.val) (T₁ j.succ)) 2 (μ.restrict Z) := by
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
  obtain ⟨hcore,hlaw⟩ :=
    one_local_strong_matrix_and_all_its_regular_branches_supply_the_native_candidates_and_the_exact_first_matrix_action
      S hS hν hord γ i ρ r hρ hvalid hc hr L U hU hsub hα Y hY hγ
  refine ⟨?_, hlaw, ?_⟩
  · intro z hz hreg
    obtain ⟨K,A,_,hzk,_,_,hrest⟩ := hcore z hz
    obtain ⟨D₁,W₁,a,ha,_,hzd,_,_,hgood,hact⟩ := hrest z hzk hreg
    have h := hact z hzd
    cases i with
    | inl b => exact ⟨W₁,a,ha,h.1,hgood⟩
    | inr s => exact fun hy => ⟨W₁,a,ha,(h hy).1,hgood⟩
  intro s hi
  subst i
  intro Ch U₀ x hx
  obtain ⟨K,A,hK,hxK,hKU,hslot,hrest⟩ := hcore x hx
  have hB : ∃ B : X → X →L[ℝ] V →L[ℝ] V,
      ASDAdjoint.CoverConnectionCondition E Ch J S.reference.val.val D B := by
    obtain ⟨B,hB,_⟩ := hr
    exact ⟨B,hB⟩
  have him : α '' K ⊆ ASDGeometry.uniformizingSource G ν Ch.chart :=
    ((Set.image_mono (hKU.trans hsub)).trans hα).trans
      (Metric.ball_subset_closedBall.trans hvalid)
  have hbounds :=
    each_passing_smooth_family_reading_one_and_the_same_lift_is_controlled_by_the_same_finite_slot_limits
      S hS hν s hB K L A hK Ch.uniformizing_open him hslot
  refine ⟨K,hK,hxK,hKU,?_⟩
  intro Q projQ Z m hQ hp hac hdom hbase T₁ htest j
  obtain ⟨C₁,v,hC,hv,hbranch⟩ := hbounds j
  refine htest j m projQ Z hp hac hdom C₁ v hC ?_ ?_
  · have hle : m ≤ (volume : Measure X).restrict K :=
      Measure.restrict_mono (hQ.trans interior_subset) le_rfl
    intro w
    obtain ⟨hm,f,hf,hl⟩ := hv w
    refine ⟨fun n => (hm n).mono_measure hle,f,hf.mono_measure hle,?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hle)
  filter_upwards [hbase] with z hz
  obtain ⟨hzQ,hzreg,_⟩ := hz
  obtain ⟨D₁,W₁,a,ha,hd,hzd,_,hdr,hgood,hact⟩ := hrest z (hQ hzQ) hzreg
  refine ⟨D₁,W₁,a,ha,hd,hzd,hgood,?_⟩
  have hoff : α '' D₁ ⊆ U₀ := by
    rintro _ ⟨y,hy,rfl⟩
    exact hdr y hy
  have hframe (y : X) (h : α y ∈ U₀) :
      let t : U₀ := ⟨α y,h⟩
      Frame (.inr s) (α y) (ASDAdjoint.coverPoint ν Ch.chart t) (Ch.unitaryFrame t) := by
    intro t η x'
    let p := ASDAdjoint.coverPoint ν Ch.chart t
    let B := Ch.unitaryFrame t
    have hobs : obs (.inr s) η (α y) = Ch.fiberIsometry t (η p) := by
      dsimp only [obs, Sum.elim]
      rw [dite_eq_left h]
    rw [hobs,Ch.frame_conjugation t (η p)]
    change B (ASDAdjoint.AdjointFiber.toEnd _ (η p) (B.symm (B x'))) = _
    rw [B.symm_apply_apply]
  have hb := hbranch D₁ a ha hd hoff (fun y hy h n =>
    (hact y hy h).2.2 n (Ch.unitaryFrame ⟨α y,h⟩) (hframe y h))
  filter_upwards [ae_restrict_of_ae hbase (s := D₁), ae_restrict_mem (μ := m) hd.measurableSet]
    with y hy hyd
  obtain ⟨hyQ,hyreg,heq⟩ := hy
  rw [heq]
  exact ⟨(hact y hyd hyreg).1,hb y ⟨interior_subset (hQ hyQ),hyd⟩ hyreg⟩

end KnotHolonomy.ProofExecution20261113.OriginalARealStrongLiftSuppliesEveryGaugeTestAndOneSquareBoundAroundEachMissingPoint
