import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheActualBallMeanAndGradientDetermineTheWholeClosedSecondJetGraph

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Ball" => Metric.ball (0 : E3) 1
local notation "ClosedBall" => Metric.closedBall (0 : E3) 1
private abbrev ballVolume : Measure E3 := (volume : Measure E3).restrict Ball
local notation "Values" => C(↥ClosedBall, ℝ)

private def extendByZero (v : Values) (p : E3) : ℝ :=
  if h : p ∈ ClosedBall then v ⟨p, h⟩ else 0

private theorem integral_eq_of_restriction (v : Values) (f : E3 → ℝ)
    (h : ∀ p : ↥ClosedBall, v p = f p.val) :
    (∫ p, extendByZero v p ∂ballVolume) = ∫ p, f p ∂ballVolume := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E3)) measurableSet_ball] with p hp
  have hp' : p ∈ ClosedBall := Metric.ball_subset_closedBall hp
  simpa only [extendByZero, dite_eq_left hp'] using h ⟨p, hp'⟩

private theorem ballAverage :
    ∃ m : Values →L[ℝ] ℝ, ‖m‖ ≤ 1 ∧
      (∀ v, m v = (ballVolume.real Set.univ)⁻¹ * ∫ p, extendByZero v p ∂ballVolume) ∧
      ∀ c : ℝ, m (ContinuousMap.const ↥ClosedBall c) = c := by
  let : IsFiniteMeasure ballVolume :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ := (volume : Measure E3))).ne
  let mass := ballVolume.real Set.univ
  have mass_pos : 0 < mass := by
    change 0 < ((volume : Measure E3).restrict Ball Set.univ).toReal
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.toReal_pos (ne_of_gt (Metric.isOpen_ball.measure_pos volume
      ⟨0, Metric.mem_ball_self zero_lt_one⟩))
      (measure_ball_lt_top (μ := (volume : Measure E3))).ne
  have pointBound (v : Values) (p : E3) : ‖extendByZero v p‖ ≤ ‖v‖ := by
    by_cases hp : p ∈ ClosedBall
    · simpa [extendByZero, hp] using v.norm_coe_le_norm ⟨p, hp⟩
    · simp [extendByZero, hp]
  have integrate (v : Values) : Integrable (extendByZero v) ballVolume := by
    have hMeas : Measurable (extendByZero v) := by
      apply measurable_of_restrict_of_restrict_compl
        (Metric.isClosed_closedBall : IsClosed ClosedBall).measurableSet
      · have hEq : (ClosedBall).domRestrict (extendByZero v) = (v : ↥ClosedBall → ℝ) := by
          funext p
          change extendByZero v p.val = v p
          simp only [extendByZero, dite_eq_left p.property]
        rw [hEq]
        exact v.continuous.measurable
      · have hEq : (ClosedBall)ᶜ.domRestrict (extendByZero v) =
            (fun _ : ↥ClosedBallᶜ => (0 : ℝ)) := by
          funext p
          have hp : p.val ∉ ClosedBall := p.property
          change extendByZero v p.val = 0
          simp only [extendByZero, dite_eq_right hp]
        rw [hEq]
        exact measurable_const
    exact Integrable.of_bound hMeas.aestronglyMeasurable ‖v‖
      (Eventually.of_forall (pointBound v))
  let avg : Values →ₗ[ℝ] ℝ :=
    { toFun := fun v => mass⁻¹ * ∫ p, extendByZero v p ∂ballVolume
      map_add' := by
        intro v w
        have hExt : extendByZero (v + w) =
            fun p => extendByZero v p + extendByZero w p := by
          funext p
          by_cases hp : p ∈ ClosedBall <;> simp [extendByZero, hp]
        change mass⁻¹ * (∫ p, extendByZero (v + w) p ∂ballVolume) = _
        rw [hExt, integral_add (integrate v) (integrate w)]
        exact mul_add _ _ _
      map_smul' := by
        intro a v
        have hExt : extendByZero (a • v) = fun p => a • extendByZero v p := by
          funext p
          by_cases hp : p ∈ ClosedBall <;> simp [extendByZero, hp]
        change mass⁻¹ * (∫ p, extendByZero (a • v) p ∂ballVolume) =
          a * (mass⁻¹ * ∫ p, extendByZero v p ∂ballVolume)
        rw [hExt, integral_smul, smul_eq_mul]
        exact mul_left_comm _ _ _ }
  have avg_bound (v : Values) : ‖avg v‖ ≤ 1 * ‖v‖ := by
    have hInt := norm_integral_le_of_norm_le_const (μ := ballVolume)
      (Eventually.of_forall (pointBound v))
    change ‖mass⁻¹ * (∫ p, extendByZero v p ∂ballVolume)‖ ≤ 1 * ‖v‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr mass_pos.le), one_mul]
    calc
      _ ≤ mass⁻¹ * (‖v‖ * mass) :=
        mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr mass_pos.le)
      _ = ‖v‖ := by rw [mul_left_comm, inv_mul_cancel₀ mass_pos.ne', mul_one]
  let m := avg.mkContinuous 1 avg_bound
  refine ⟨m, avg.mkContinuous_norm_le zero_le_one avg_bound, fun _ => rfl, ?_⟩
  intro c
  change mass⁻¹ * (∫ p, extendByZero (ContinuousMap.const ↥ClosedBall c) p ∂ballVolume) = c
  rw [integral_eq_of_restriction _ (fun _ => c) (fun _ => rfl), integral_const, smul_eq_mul]
  change mass⁻¹ * (mass * c) = c
  rw [← mul_assoc, inv_mul_cancel₀ mass_pos.ne', one_mul]

private theorem fderiv_normalized_shift (u : E3 → ℝ) (hu : ContDiff ℝ 2 u) (a c : ℝ) :
    fderiv ℝ (fun p => u p - a + c) = fderiv ℝ u := by
  funext p
  exact (((hu.differentiable (by norm_num) p).hasFDerivAt.sub_const a).add_const c).fderiv

private theorem completeGraph
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : Set H) (S : Set (Values × H)) (L : H →L[ℝ] Values)
    (m : Values →L[ℝ] ℝ)
    (m_const : ∀ c : ℝ, m (ContinuousMap.const ↥ClosedBall c) = c)
    (zero_on_A : ∀ z ∈ A, m (L z) = 0)
    (graph_on_S : ∀ q ∈ S,
      q.2 ∈ A ∧ q.1 = L q.2 + ContinuousMap.const ↥ClosedBall (m q.1))
    (lift_on_A : ∀ z ∈ A, ∀ c : ℝ, (L z + ContinuousMap.const ↥ClosedBall c, z) ∈ S) :
    (∀ z ∈ closure A, m (L z) = 0) ∧
      (∀ q : Values × H, q ∈ closure S ↔
        q.2 ∈ closure A ∧ q.1 = L q.2 + ContinuousMap.const ↥ClosedBall (m q.1)) ∧
      ∀ z ∈ closure A, ∀ c : ℝ, ∃! q : Values × H, q ∈ closure S ∧ q.2 = z ∧ m q.1 = c := by
  have zero_on_closure : ∀ z ∈ closure A, m (L z) = 0 :=
    closure_minimal zero_on_A (isClosed_eq (m.continuous.comp L.continuous) continuous_const)
  have const_continuous : Continuous (ContinuousMap.const ↥ClosedBall : ℝ → Values) := by
    have const_eq : (ContinuousMap.const ↥ClosedBall : ℝ → Values) =
        fun c : ℝ => c • ContinuousMap.const ↥ClosedBall (1 : ℝ) := by
      funext c
      ext p
      simp
    rw [const_eq]
    exact continuous_id.smul continuous_const
  have graph_on_closure :
      ∀ q ∈ closure S, q.2 ∈ closure A ∧
        q.1 = L q.2 + ContinuousMap.const ↥ClosedBall (m q.1) := by
    apply closure_minimal
    · intro q hq
      exact ⟨subset_closure (graph_on_S q hq).1, (graph_on_S q hq).2⟩
    · exact (isClosed_closure.preimage continuous_snd).inter
        (isClosed_eq continuous_fst
          ((L.continuous.comp continuous_snd).add
            (const_continuous.comp (m.continuous.comp continuous_fst))))
  have lift_on_closure (z : H) (hz : z ∈ closure A) (c : ℝ) :
      (L z + ContinuousMap.const ↥ClosedBall c, z) ∈ closure S := by
    let lift : H → Values × H := fun y => (L y + ContinuousMap.const ↥ClosedBall c, y)
    have lift_continuous : Continuous lift :=
      (L.continuous.add continuous_const).prodMk continuous_id
    have lift_subset : lift '' A ⊆ S := by
      rintro _ ⟨y, hy, rfl⟩
      exact lift_on_A y hy c
    exact closure_mono lift_subset
      (image_closure_subset_closure_image lift_continuous ⟨z, hz, rfl⟩)
  refine ⟨zero_on_closure, ?_, ?_⟩
  · intro q
    refine ⟨graph_on_closure q, ?_⟩
    rintro ⟨hz, hq⟩
    have hEq : (L q.2 + ContinuousMap.const ↥ClosedBall (m q.1), q.2) = q :=
      Prod.ext hq.symm rfl
    rw [← hEq]
    exact lift_on_closure q.2 hz (m q.1)
  · intro z hz c
    have lift_mean : m (L z + ContinuousMap.const ↥ClosedBall c) = c := by
      rw [map_add, zero_on_closure z hz, m_const, zero_add]
    refine ⟨(L z + ContinuousMap.const ↥ClosedBall c, z),
      ⟨lift_on_closure z hz c, rfl, lift_mean⟩, ?_⟩
    rintro q ⟨hq, hzq, hcq⟩
    refine Prod.ext ?_ hzq
    exact (graph_on_closure q hq).2.trans (by rw [hzq, hcq])

theorem the_normalized_continuous_primitive_and_the_true_ball_mean_determine_the_entire_completed_second_jet :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let P := fun (u : E → ℝ) (x : E) =>
      u x - (μ.real Set.univ)⁻¹ * ∫ y, u y ∂μ
    let A := {z : H | ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (⇑z =ᵐ[μ] jet (grad u))}
    let X := C(↥K, ℝ)
    let S := {q : X × H | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
      (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
    ∀ L : H →L[ℝ] X,
      (∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ z : H, (⇑z =ᵐ[μ] jet (grad u)) →
        ∀ x : ↥K, L z x = P u x.val) →
      ∃ m : X →L[ℝ] ℝ, ‖m‖ ≤ 1 ∧
        (∀ u : X, m u = (μ.real Set.univ)⁻¹ *
          ∫ p, (if h : p ∈ K then u ⟨p,h⟩ else 0) ∂μ) ∧
        (∀ c : ℝ, m (ContinuousMap.const ↥K c) = c) ∧
        (∀ z ∈ closure A, m (L z) = 0) ∧
        (∀ q : X × H, q ∈ closure S ↔
          q.2 ∈ closure A ∧ q.1 = L q.2 + ContinuousMap.const ↥K (m q.1)) ∧
        (∀ z ∈ closure A, ∀ c : ℝ, ∃! q : X × H, q ∈ closure S ∧ q.2 = z ∧ m q.1 = c) := by
  intro E e d grad V jet B μ H K P A X S L hL
  obtain ⟨m, hNorm, hFormula, hConst⟩ := ballAverage
  have hSmooth (q : X × H) (hq : q ∈ S) :
      q.2 ∈ A ∧ q.1 = L q.2 + ContinuousMap.const ↥K (m q.1) := by
    obtain ⟨f, hf, hValue, hJet⟩ := hq
    have hAvg : m q.1 = (μ.real Set.univ)⁻¹ * ∫ p, f p ∂μ := by
      rw [hFormula, integral_eq_of_restriction q.1 f hValue]
    refine ⟨⟨f, hf, hJet⟩, ?_⟩
    ext p
    change q.1 p = L q.2 p + m q.1
    rw [hL f hf q.2 hJet p, hAvg, hValue p]
    exact (sub_add_cancel _ _).symm
  have hZero (z : H) (hz : z ∈ A) : m (L z) = 0 := by
    obtain ⟨u, hu, hJet⟩ := hz
    let v : X := ⟨fun p => u p.val, hu.continuous.comp continuous_subtype_val⟩
    have hPair : (v, z) ∈ S := ⟨u, hu, fun _ => rfl, hJet⟩
    have hVal : v = L z + ContinuousMap.const ↥K (m v) := (hSmooth (v, z) hPair).2
    have hMean := congrArg (fun v : X => m v) hVal
    change m v = m (L z + ContinuousMap.const ↥K (m v)) at hMean
    rw [map_add, hConst] at hMean
    linarith
  have hLift (z : H) (hz : z ∈ A) (c : ℝ) :
      (L z + ContinuousMap.const ↥K c, z) ∈ S := by
    obtain ⟨u, hu, hJet⟩ := hz
    let a := (μ.real Set.univ)⁻¹ * ∫ p, u p ∂μ
    let shifted : E → ℝ := fun p => u p - a + c
    have hShifted : ContDiff ℝ 2 shifted := (hu.sub contDiff_const).add contDiff_const
    have hGrad : grad shifted = grad u := by
      have hDeriv : fderiv ℝ shifted = fderiv ℝ u := fderiv_normalized_shift u hu a c
      funext p
      change WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ shifted p (e i)) =
        WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ u p (e i))
      rw [hDeriv]
    refine ⟨shifted, hShifted, ?_, ?_⟩
    · intro p
      change L z p + c = shifted p.val
      rw [hL u hu z hJet p]
    · change (⇑z =ᵐ[μ] jet (grad shifted))
      rw [hGrad]
      exact hJet
  exact ⟨m, hNorm, hFormula, hConst, completeGraph A S L m hConst hZero hSmooth hLift⟩

end KnotHolonomy.ProofExecution20261113.TheActualBallMeanAndGradientDetermineTheWholeClosedSecondJetGraph

