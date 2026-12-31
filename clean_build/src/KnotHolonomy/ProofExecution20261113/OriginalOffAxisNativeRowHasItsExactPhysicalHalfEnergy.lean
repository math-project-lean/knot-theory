import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalSameRawAxisWindowOrderedCurvatureHasItsExactGramEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
open OriginalSameRawAxisWindowOrderedCurvatureHasItsExactGramEnergy
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalOffAxisNativeRowHasItsExactPhysicalHalfEnergy

universe u

open private b2816HalfOriginalClassicalEqNative b2816_actual_two_complete_euclidean_index_dictionaries from
  KnotHolonomy.ProofExecution20261113.OriginalSameRawAxisWindowOrderedCurvatureHasItsExactGramEnergy
open private literalCoverGram from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores
open private model_tangentFrame_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity

set_option synthInstance.maxHeartbeats 20000 in
set_option maxHeartbeats 350000 in
private theorem radius_sixth (R : ℝ) (h : 0 < R) :
    0 < R / 6 ∧ R / 6 < R / 5 := by
  constructor <;> linarith

set_option synthInstance.maxHeartbeats 20000 in
set_option maxHeartbeats 350000 in
private theorem half_identity {ν : ℕ} (hν : 0 < ν) (a b t d : ℝ)
    (he : a ^ 2 = 2 * b) (hd : d = (ν : ℝ)⁻¹ * t) :
    t * Real.sqrt b ^ 2 = (ν : ℝ) * d * (a ^ 2 / 2) := by
  have hb : 0 ≤ b := by linarith only [he, sq_nonneg a]
  have hn : (ν : ℝ) ≠ 0 := by positivity
  rw [Real.sq_sqrt hb, hd, he, ← mul_assoc (ν : ℝ), mul_inv_cancel₀ hn, one_mul]
  ring

set_option synthInstance.maxHeartbeats 20000 in
set_option maxHeartbeats 350000 in
private theorem bundled_density (ν : ℕ) (B : SmoothMetric (n := 2) (Model 2))
    (α : Model 2 → Model 2 →L[ℝ] ℝ) (hα : ContDiff ℝ ∞ α) (y : Model 4) :
    actualNormalizedCoverDensity ν B α y = (ν : ℝ)⁻¹ *
      Real.sqrt (CovariantSobolev.metricGram (actualCoverSmoothMetric ν B α hα) y).det := by
  have hgram : CovariantSobolev.metricGram (actualCoverSmoothMetric ν B α hα) y =
      actualCoverMetricGram ν B α y := by
    ext i j
    unfold CovariantSobolev.metricGram
    rw [model_tangentFrame_value y i, model_tangentFrame_value y j,
      actual_cover_smooth_metric_tensor_value, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    unfold actualCoverMetricGram
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
  unfold actualNormalizedCoverDensity actualCoverDensity
  rw [hgram, div_eq_mul_inv, mul_comm]

set_option synthInstance.maxHeartbeats 20000 in
set_option maxHeartbeats 350000 in
private theorem gram_at_point
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (s : Completion.Surface disk) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let C := S.atlas.charts s
    let α := S.metricData.normalConnections s
    let B := S.metricData.surfaceMetrics s
    let gC := actualCoverSmoothMetric ν B α (hG.metric.2.1.2.1 s)
    ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
      literalCoverGram ν B α z.val = CovariantSobolev.metricGram gC z.val := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro C α B gC z
  let e := S4StereographicMetric.basis
  let phys : Fin 4 → Fin 4 → ℝ := fun i j =>
    S.metricData.metric.tensor (ASDAdjoint.coverPoint ν C.chart z)
      (ASDAdjoint.coverTangent ν C.chart z (e i))
      (ASDAdjoint.coverTangent ν C.chart z (e j))
  have hp (i j : Fin 4) : phys i j = literalCoverGram ν B α z.val i j :=
    (OriginalASDNormalCoverHasItsActualSmoothMetricDensity.the_same_original_normal_cover_metric_extends_with_its_positive_physical_density
      S hG s).2.2.2.2.1 z (e i) (e j)
  have hb (i j : Fin 4) : phys i j = gC.tensor z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm (e i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm (e j)) :=
    actual_raw_original_metric_is_same_bundled_cover_pullback S hG s z (e i) (e j)
  ext i j
  unfold CovariantSobolev.metricGram
  rw [model_tangentFrame_value z.val i, model_tangentFrame_value z.val j]
  exact (hp i j).symm.trans (hb i j)

set_option synthInstance.maxHeartbeats 20000 in
set_option maxHeartbeats 350000 in
private theorem read_norm_native (y : ActualReadVector) :
    ‖y‖ ^ 2 = (letI := Classical.propDecidable; ‖y‖ ^ 2) := by
  exact b2816_actual_two_complete_euclidean_index_dictionaries
    (I := CovariantSobolev.JetIndex (n := 4) (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 2 0)
    _ _ y

set_option synthInstance.maxHeartbeats 20000 in
set_option maxHeartbeats 350000 in
private theorem ordered_native (y : ActualReadVector) (H : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → ASDAdjoint.AdjointModel)
    (h : letI := Classical.propDecidable
         ‖y‖ ^ 2 = 2 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare H⁻¹ T) :
    ‖y‖ ^ 2 = 2 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare H⁻¹ T :=
  (read_norm_native y).trans (h.trans (congrArg (fun t : ℝ => 2 * t)
    (b2816HalfOriginalClassicalEqNative H T)))

set_option synthInstance.maxHeartbeats 20000 in
set_option maxHeartbeats 650000 in
private theorem window_at_point
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (s : Completion.Surface disk) (R : ℝ) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let C := S.atlas.charts s
    let c := C.chart.chart.symm (Completion.surfaceMap disk s)
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    let α := S.metricData.normalConnections s
    let B := S.metricData.surfaceMetrics s
    let e := S4StereographicMetric.basis
    0 < ν → 0 < R → R < Real.pi → Metric.closedBall c R ⊆ U →
    ∀ (F : ASDClosedGraph.TwoForm S.bundle) (z : U₀),
      let q := ASDAdjoint.coverPoint ν C.chart z
      ‖readOriginalFullCurvature S F q‖ ^ 2 =
        2 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (literalCoverGram ν B α z.val)⁻¹
          (fun i j => C.fiberIsometry z (F q ![ASDAdjoint.coverTangent ν C.chart z (e i),
            ASDAdjoint.coverTangent ν C.chart z (e j)])) := by
  classical
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro C c U U₀ α B e hν hR hπ hU F z q
  have hball : Metric.closedBall (0 : Model 4) R ⊆ (fun x => c + x) ⁻¹' U := by
    intro x hx
    apply hU
    change c + x ∈ Metric.closedBall c R
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero, add_sub_cancel_left] using hx
  obtain ⟨q₀, _, _, _, _, henergy, _⟩ :=
    the_same_original_axis_window_has_its_ordered_gram_curvature_mass
      S hν hG s R (R / 6) hR hπ hball (radius_sixth R hR).1 (radius_sixth R hR).2
  let w := z.val - c
  have hw : c + w = z.val := by rw [add_comm, sub_add_cancel]
  have hoff : c + w ∈ U₀ := by rw [hw]; exact z.property
  let x : U₀ := ⟨c + w, hoff⟩
  have hx : x = z := Subtype.ext hw
  let p : U₀ → ASDGeometry.Complement G := ASDAdjoint.coverPoint ν C.chart
  let row : U₀ → Fin 4 → Fin 4 → ASDAdjoint.AdjointModel := fun y i j =>
    C.fiberIsometry y (F (p y) ![ASDAdjoint.coverTangent ν C.chart y (e i),
      ASDAdjoint.coverTangent ν C.chart y (e j)])
  let H := literalCoverGram ν B α (c + w)
  let Q := (letI := Classical.propDecidable; if hz : c + w ∈ U₀ then p ⟨c + w,hz⟩ else q₀)
  let T := (letI := Classical.propDecidable; fun i j : Fin 4 =>
    if hz : c + w ∈ U₀ then row ⟨c + w,hz⟩ i j else 0)
  have hQ : Q = q := by
    have h : Q = p x := dite_eq_left hoff
    exact h.trans (congrArg p hx)
  have hT : T = row z := by
    have h : T = row x := by
      funext i j
      exact dite_eq_left hoff
    exact h.trans (congrArg row hx)
  have hH : H = literalCoverGram ν B α z.val :=
    congrArg (literalCoverGram ν B α) hw
  have donor := henergy F w hoff
  have h : ‖readOriginalFullCurvature S F Q‖ ^ 2 = 2 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare H⁻¹ T := by
    apply ordered_native
    refine Eq.trans ?_ (Eq.trans donor ?_)
    · set_option maxHeartbeats 220000 in rfl
    · refine congrArg (fun v : ℝ => 2 * v) ?_
      refine congrArg₂ _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare ?_ ?_
      · change (letI := Classical.propDecidable; H⁻¹) =
          (letI := Classical.propDecidable; H⁻¹)
        rfl
      · funext i j
        trans row x i j
        · have hz : (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s) + w ∈
              ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart := hoff
          dsimp only
          rw [dite_eq_left hz]
          have hd : (fun a b : Fin 4 => Classical.propDecidable (a = b)) =
              instDecidableEqFin 4 := by
            funext a b
            exact Subsingleton.elim _ _
          have hb (k : Fin 4) :
              (letI : DecidableEq (Fin 4) := fun a b => Classical.propDecidable (a = b)
               EuclideanSpace.single k (1 : ℝ)) = e k :=
            congrArg (fun I : DecidableEq (Fin 4) =>
              (letI := I; EuclideanSpace.single k (1 : ℝ))) hd
          exact congrArg₂ (fun a b : Model 4 =>
            C.fiberIsometry x (F (p x) ![ASDAdjoint.coverTangent ν C.chart x a,
              ASDAdjoint.coverTangent ν C.chart x b])) (hb i) (hb j)
        · exact (show T i j = row x i j from dite_eq_left hoff).symm
  rw [hQ, hH, hT] at h
  exact h

set_option synthInstance.maxHeartbeats 20000 in
set_option maxHeartbeats 350000 in
theorem the_original_off_axis_curvature_row_has_its_exact_physical_half_energy :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let e := S4StereographicMetric.basis
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := S.atlas.charts s
      let c := C.chart.chart.symm (Completion.surfaceMap disk s)
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let α := S.metricData.normalConnections s
      let B := S.metricData.surfaceMetrics s
      let gC := actualCoverSmoothMetric ν B α (hG.metric.2.1.2.1 s)
      let gram := CovariantSobolev.metricGram gC
      let ρ := actualNormalizedCoverDensity ν B α
      0 < ν → 0 < R → R < Real.pi → Metric.closedBall c R ⊆ U →
      ∀ (F : ASDClosedGraph.TwoForm E) (A : Fin 4 → Model 4 → V)
        (D : Fin 4 → Fin 4 → Model 4 → V) (z : U₀),
        let q := ASDAdjoint.coverPoint ν C.chart z
        (∀ i j, curvatureRow (fun i => A i z.val) (fun i j => D i j z.val) i j =
          C.fiberIsometry z (F q ![ASDAdjoint.coverTangent ν C.chart z (e i),
            ASDAdjoint.coverTangent ν C.chart z (e j)])) →
        nativeObservedEnergyDensity gram A D z.val =
          (ν : ℝ) * ρ z.val * (‖readOriginalFullCurvature S F q‖ ^ 2 / 2) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro e hG s R C c U U₀ α B gC gram ρ hν hR hπ hU F A D z q hrow
  have hρ : ρ z.val = (ν : ℝ)⁻¹ * Real.sqrt (gram z.val).det :=
    bundled_density ν B α (hG.metric.2.1.2.1 s) z.val
  have hH : literalCoverGram ν B α z.val = gram z.val := gram_at_point S hG s z
  have hT : curvatureRow (fun i => A i z.val) (fun i j => D i j z.val) =
      (fun i j => C.fiberIsometry z (F q ![ASDAdjoint.coverTangent ν C.chart z (e i),
        ASDAdjoint.coverTangent ν C.chart z (e j)])) :=
    funext fun i => funext fun j => hrow i j
  have he : ‖readOriginalFullCurvature S F q‖ ^ 2 = 2 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (gram z.val)⁻¹
      (curvatureRow (fun i => A i z.val) (fun i j => D i j z.val)) := by
    rw [← hH, hT]
    exact window_at_point S hG s R hν hR hπ hU F z
  unfold nativeObservedEnergyDensity
  exact half_identity hν ‖readOriginalFullCurvature S F q‖ _ _ _ he hρ

end KnotHolonomy.ProofExecution20261113.OriginalOffAxisNativeRowHasItsExactPhysicalHalfEnergy
