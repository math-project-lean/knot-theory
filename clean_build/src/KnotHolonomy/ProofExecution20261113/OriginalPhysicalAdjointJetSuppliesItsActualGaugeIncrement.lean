import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMatrixGraphHasItsActualExponentialSeries
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalTracelessSkewMatrixHasItsActualSU2Exponential
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ Jet weakJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative (Closed)
open OriginalUnitBallMatrixGraphHasItsActualExponentialSeries (Operations)
open OriginalPhysicalTracelessSkewMatrixHasItsActualSU2Exponential (expTerms)
open OriginalUnitBallWeakJetsKeepTheirActualLinearReads (mapJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualGaugeRows)
open OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows (FirstJet)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)

abbrev V := ASDAdjoint.AdjointModel
abbrev Sphere := OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Sphere
abbrev σ := OriginalMetricNormalZeroGraphHasItsActualP2Estimate.σ

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance physicalJetNormedSpace : NormedSpace ℝ (Jet V) := Prod.normedSpace
local instance matrixJetNormedSpace : NormedSpace ℝ (Jet Matrix2) := Prod.normedSpace
local instance (X : Submodule ℝ (Jet V)) : NormedSpace ℝ X where
  norm_smul_le c x := by
    change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
    exact norm_smul_le c x.val
local instance (Y : Submodule ℝ (Jet Matrix2)) : NormedSpace ℝ Y where
  norm_smul_le c x := by
    change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
    exact norm_smul_le c x.val


def ExpectedActualPhysicalMatrixWeakJetEmbedding : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet V)) (Y : Submodule ℝ (Jet Matrix2)),
    (X : Set (Jet V)) = {a | weakJet a} →
    (Y : Set (Jet Matrix2)) = {a | weakJet a} →
    ∃ (read : V →L[ℝ] Matrix2) (I : X →L[ℝ] Y),
      (∀ v, read v = matrixRead v) ∧
      (∀ ξ : X, (I ξ).val = mapJet read ξ.val) ∧
      ∀ ξ : X, ∀ᵐ x ∂μ,
        ((I ξ).val.1 x) = matrixRead (ξ.val.1 x) ∧
        star ((I ξ).val.1 x) = -((I ξ).val.1 x) ∧ Matrix.trace ((I ξ).val.1 x) = 0

def ExpectedActualClosedMatrixSeriesGivesSameAERow : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  ∀ (Y : Submodule ℝ (Jet Matrix2)) (B : Operations Y) (F : Y → Y),
    (∀ (ξ : Y) (z : Closed), HasSum (expTerms (B.eval ξ z)) (B.eval (F ξ) z)) →
    ∀ ξ : Y, ∀ᵐ x ∂μ, HasSum (expTerms (ξ.val.1 x)) ((F ξ).val.1 x)

def ExpectedActualNegativeMatrixGaugeExponential : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (Y : Submodule ℝ (Jet Matrix2)) [CompleteSpace Y],
    (Y : Set (Jet Matrix2)) = {a | weakJet a} →
    ∃ (B : Operations Y) (G : Y → Y) (C δ : ℝ), 0 < C ∧ 0 < δ ∧
      ContDiff ℝ ∞ G ∧ G 0 = B.one ∧
      HasFDerivAt G (-(ContinuousLinearMap.id ℝ Y)) 0 ∧
      (∀ ξ : Y, ‖ξ‖ ≤ δ → ‖G ξ - B.one + ξ‖ ≤ C * ‖ξ‖ ^ 2) ∧
      ∀ ξ : Y, (∀ᵐ x ∂μ, star (ξ.val.1 x) = -(ξ.val.1 x) ∧ Matrix.trace (ξ.val.1 x) = 0) →
        ∃ U : E4 → SU2, AEMeasurable U μ ∧
          ((fun x : E4 => (G ξ).val.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
          (∀ᵐ x ∂μ, HasSum (expTerms (ξ.val.1 x)) (((U x)⁻¹ : SU2) : Matrix2))

set_option maxHeartbeats 1900000 in
def ExpectedActualPhysicalIncrementProvidesSameGaugeRows : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet V)) (Y : Submodule ℝ (Jet Matrix2)) [CompleteSpace Y],
    (X : Set (Jet V)) = {a | weakJet a} →
    (Y : Set (Jet Matrix2)) = {a | weakJet a} →
    ∃ (I : X →L[ℝ] Y) (G : X → Y),
      (∀ ξ : X, (fun x : E4 => (I ξ).val.1 x) =ᵐ[μ] fun x => matrixRead (ξ.val.1 x)) ∧
      ContDiff ℝ ∞ G ∧ HasFDerivAt G (-I) 0 ∧
      (∀ᵐ x ∂μ, (G 0).val.1 x = (1 : Matrix2)) ∧
      ∀ ξ : X, ∃ U : E4 → SU2, AEMeasurable U μ ∧
        ((fun x : E4 => (G ξ).val.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
        ∀ (Z : Submodule ℝ FirstJet) (tr : Z →L[ℝ] Lp V 3 σ),
          actualTraceGraph Z tr →
          ∀ A : Fin 4 → E4 → V, (∀ i, ContDiff ℝ ∞ (A i)) →
            ∃ a : Fin 4 → Z, ∀ᵐ x ∂μ, actualGaugeRows (U x)
              (fun i => A i x)
              (fun k i => fderiv ℝ (A i) x (S4StereographicMetric.basis k))
              (fun i => (G ξ).val.2.1 i x)
              (fun k i => (G ξ).val.2.2 i k x)
              (fun i => (a i).val.1 x)
              (fun k i => (a i).val.2 k x)

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (Ball)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative (readClosed)
open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (ClosedBall)
open OriginalUnitBallMatrixGraphHasItsActualExponentialSeries
  (the_same_weak_matrix_graph_has_its_actual_operations the_same_matrix_graph_has_its_actual_exponential
    the_same_matrix_graph_exponential_has_its_actual_quadratic_remainder)
open OriginalPhysicalTracelessSkewMatrixHasItsActualSU2Exponential
  (the_same_measured_matrix_exponential_has_its_actual_su2_lift)

local instance : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)

private theorem readClosed_at_ball (M : C(Closed, Matrix2)) (x : E4) (hx : x ∈ Ball) :
    readClosed M x = M ⟨x, Metric.ball_subset_closedBall hx⟩ := by
  simp only [readClosed, dite_eq_left (Metric.ball_subset_closedBall hx : x ∈ ClosedBall)]

theorem the_same_closed_matrix_series_has_its_actual_ae_read :
    ExpectedActualClosedMatrixSeriesGivesSameAERow := by
  intro Y B F hClosed ξ
  have hBall : ∀ᵐ x ∂μ, x ∈ Ball := ae_restrict_mem Metric.isOpen_ball.measurableSet
  filter_upwards [hBall, B.evalActual ξ, B.evalActual (F ξ)] with x hx hi ho
  let z : Closed := ⟨x, Metric.ball_subset_closedBall hx⟩
  have hIn : B.eval ξ z = ξ.val.1 x := (readClosed_at_ball (B.eval ξ) x hx).symm.trans hi
  have hOut : B.eval (F ξ) z = (F ξ).val.1 x := (readClosed_at_ball (B.eval (F ξ)) x hx).symm.trans ho
  simpa only [hIn, hOut] using hClosed ξ z

theorem the_same_negative_matrix_exponential_has_its_actual_gauge_reads :
    ExpectedActualNegativeMatrixGaugeExponential := by
  intro Y _ hY
  obtain ⟨B, _, _, _⟩ := the_same_weak_matrix_graph_has_its_actual_operations Y hY
  obtain ⟨E, _, _, _, hSmooth, hZero, hDeriv, hWhole, hEval⟩ :=
    the_same_matrix_graph_has_its_actual_exponential Y B
  obtain ⟨C, δ, hC, hδ, hBound⟩ :=
    the_same_matrix_graph_exponential_has_its_actual_quadratic_remainder Y B E hWhole
  let G : Y → Y := fun ξ => E (-ξ)
  have hInputSmooth : ContDiff ℝ ∞ (fun ξ : Y => -ξ) := contDiff_id.neg
  have hSmoothG : ContDiff ℝ ∞ G := hSmooth.comp hInputSmooth
  have hZeroG : G 0 = B.one := by
    change E (-(0 : Y)) = B.one
    rw [neg_zero, hZero]
  have hDerivG : HasFDerivAt G (-(ContinuousLinearMap.id ℝ Y)) 0 := by
    have hNegAt : HasFDerivAt (fun ξ : Y => -ξ) (-(ContinuousLinearMap.id ℝ Y)) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : Y)).neg
    have hEAt : HasFDerivAt E (ContinuousLinearMap.id ℝ Y) (-(0 : Y)) := by
      simpa only [neg_zero] using hDeriv
    have h := hEAt.comp (0 : Y) hNegAt
    rw [ContinuousLinearMap.id_comp] at h
    exact h
  have hBoundG (ξ : Y) (hξ : ‖ξ‖ ≤ δ) :
      ‖G ξ - B.one + ξ‖ ≤ C * ‖ξ‖ ^ 2 := by
    have h := hBound (-ξ) (by simpa only [norm_neg] using hξ)
    simpa only [G, sub_neg_eq_add, norm_neg] using h
  refine ⟨B, G, C, δ, hC, hδ, hSmoothG, hZeroG, hDerivG, hBoundG, ?_⟩
  intro ξ hSkewTrace
  have hAE := the_same_closed_matrix_series_has_its_actual_ae_read Y B E hEval (-ξ)
  have hNegRead : (fun x : E4 => (-ξ).val.1 x) =ᵐ[μ] fun x => -(ξ.val.1 x) :=
    Lp.coeFn_neg ξ.val.1
  have hB1879 : ∀ᵐ x ∂μ,
      star (-(ξ.val.1 x)) = -(-(ξ.val.1 x)) ∧ Matrix.trace (-(ξ.val.1 x)) = 0 ∧
        HasSum (expTerms (-(ξ.val.1 x))) ((G ξ).val.1 x) := by
    filter_upwards [hSkewTrace, hNegRead, hAE] with x hs hn ha
    refine ⟨by rw [star_neg, hs.1], by rw [Matrix.trace_neg, hs.2, neg_zero], ?_⟩
    rw [hn] at ha
    exact ha
  obtain ⟨U, hMeas, hRead, hInv⟩ :=
    the_same_measured_matrix_exponential_has_its_actual_su2_lift
      (fun x : E4 => -(ξ.val.1 x)) (fun x : E4 => (G ξ).val.1 x)
      (Lp.aestronglyMeasurable (G ξ).val.1).aemeasurable hB1879
  refine ⟨U, hMeas, hRead.symm, ?_⟩
  exact hInv.mono fun x hx => by simpa only [neg_neg] using hx


set_option synthInstance.maxHeartbeats 300000

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (L3)
open OriginalUnitBallWeakJetsKeepTheirActualLinearReads
  (mapL3 the_same_actual_linear_read_preserves_the_weak_rows)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
open OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows
  (the_same_actual_weak_gauge_has_its_actual_transformed_rows)

theorem the_same_physical_weak_jet_has_its_actual_matrix_embedding :
    ExpectedActualPhysicalMatrixWeakJetEmbedding := by
  intro X Y hX hY
  obtain ⟨read, _, hRead, _, _, hRange⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  obtain ⟨hReadL3, _, hMapWeak⟩ :=
    the_same_actual_linear_read_preserves_the_weak_rows V Matrix2 read
  let L : L3 V →L[ℝ] L3 Matrix2 := mapL3 read
  let L₁ : (Fin 4 → L3 V) →L[ℝ] (Fin 4 → L3 Matrix2) :=
    ContinuousLinearMap.piMap (fun _ : Fin 4 => L)
  let L₂ : (Fin 4 → Fin 4 → L3 V) →L[ℝ] (Fin 4 → Fin 4 → L3 Matrix2) :=
    ContinuousLinearMap.piMap (fun _ : Fin 4 => L₁)
  let T : Jet V →L[ℝ] Jet Matrix2 := L.prodMap (L₁.prodMap L₂)
  have hMember (ξ : X) : T ξ.val ∈ Y := by
    have hξ : ξ.val ∈ (X : Set (Jet V)) := ξ.property
    rw [hX] at hξ
    change mapJet read ξ.val ∈ (Y : Set (Jet Matrix2))
    rw [hY]
    exact hMapWeak ξ.val hξ
  let I : X →L[ℝ] Y := (T.comp X.subtypeL).codRestrict Y hMember
  refine ⟨read, I, hRead, fun _ => rfl, ?_⟩
  intro ξ
  have hAE : ((fun x : E4 => (I ξ).val.1 x)) =ᵐ[μ] fun x => read (ξ.val.1 x) :=
    hReadL3 ξ.val.1
  filter_upwards [hAE] with x hx
  have hSkewTrace : read (ξ.val.1 x) ∈ Set.range read := ⟨ξ.val.1 x, rfl⟩
  rw [hRange] at hSkewTrace
  refine ⟨hx.trans (hRead _), ?_⟩
  rw [hx]
  exact hSkewTrace

theorem the_same_physical_increment_supplies_its_actual_gauge_rows :
    ExpectedActualPhysicalIncrementProvidesSameGaugeRows := by
  intro X Y _ hX hY
  obtain ⟨_, I, _, _, hEmbedded⟩ :=
    the_same_physical_weak_jet_has_its_actual_matrix_embedding X Y hX hY
  obtain ⟨B, F, _, _, _, _, hSmooth, hZero, hDeriv, _, hGauge⟩ :=
    the_same_negative_matrix_exponential_has_its_actual_gauge_reads Y hY
  let G : X → Y := F ∘ I
  have hValue (ξ : X) :
      (fun x : E4 => (I ξ).val.1 x) =ᵐ[μ] fun x => matrixRead (ξ.val.1 x) :=
    (hEmbedded ξ).mono fun _ hx => hx.1
  have hSmoothG : ContDiff ℝ ∞ G := hSmooth.comp I.contDiff
  have hI0 : I (0 : X) = 0 := I.map_zero
  have hDerivG : HasFDerivAt G (-I) 0 := by
    have hAt : HasFDerivAt F (-(ContinuousLinearMap.id ℝ Y)) (I (0 : X)) := by
      rw [hI0]
      exact hDeriv
    have hComp : (-(ContinuousLinearMap.id ℝ Y)).comp I = -I := by
      apply ContinuousLinearMap.ext
      intro ξ
      rfl
    have h := hAt.comp (0 : X) I.hasFDerivAt
    rw [hComp] at h
    exact h
  have hZeroG : G 0 = B.one := by
    change F (I 0) = B.one
    rw [hI0, hZero]
  have hOne : ∀ᵐ x ∂μ, (G 0).val.1 x = (1 : Matrix2) := by
    rw [hZeroG]
    have hBall : ∀ᵐ x ∂μ, x ∈ Ball := ae_restrict_mem Metric.isOpen_ball.measurableSet
    filter_upwards [hBall, B.evalActual B.one] with x hx hr
    exact (hr.symm.trans (readClosed_at_ball (B.eval B.one) x hx)).trans
      (B.evalOne ⟨x, Metric.ball_subset_closedBall hx⟩)
  refine ⟨I, G, hValue, hSmoothG, hDerivG, hOne, ?_⟩
  intro ξ
  have hSkewTrace : ∀ᵐ x ∂μ,
      star ((I ξ).val.1 x) = -((I ξ).val.1 x) ∧ Matrix.trace ((I ξ).val.1 x) = 0 :=
    (hEmbedded ξ).mono fun _ hx => hx.2
  obtain ⟨U, hMeas, hRead, _⟩ := hGauge (I ξ) hSkewTrace
  refine ⟨U, hMeas, hRead, ?_⟩
  intro Z tr hTrace A hA
  exact the_same_actual_weak_gauge_has_its_actual_transformed_rows Y hY Z tr hTrace
    (G ξ) U A hRead hA

#print axioms the_same_physical_weak_jet_has_its_actual_matrix_embedding
#print axioms the_same_closed_matrix_series_has_its_actual_ae_read
#print axioms the_same_negative_matrix_exponential_has_its_actual_gauge_reads
#print axioms the_same_physical_increment_supplies_its_actual_gauge_rows


scoped instance (priority := 1100) physicalJetGraphNormedSpace : NormedSpace ℝ (Jet V) :=
  physicalJetNormedSpace

scoped instance (priority := 1100) matrixJetGraphNormedSpace : NormedSpace ℝ (Jet Matrix2) :=
  matrixJetNormedSpace

scoped instance (priority := 1100) physicalGraphNormedSpace (X : Submodule ℝ (Jet V)) :
    NormedSpace ℝ X where
  norm_smul_le c x := by
    change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
    exact norm_smul_le c x.val

scoped instance (priority := 1100) matrixGraphNormedSpace (Y : Submodule ℝ (Jet Matrix2)) :
    NormedSpace ℝ Y where
  norm_smul_le c x := by
    change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
    exact norm_smul_le c x.val


end KnotHolonomy.ProofExecution20261113.OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement
