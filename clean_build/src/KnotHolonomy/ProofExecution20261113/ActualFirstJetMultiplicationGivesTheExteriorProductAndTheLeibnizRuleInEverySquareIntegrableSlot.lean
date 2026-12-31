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

namespace KnotHolonomy.ProofExecution20261113.ActualFirstJetMultiplicationGivesTheExteriorProductAndTheLeibnizRuleInEverySquareIntegrableSlot

universe u

local notation "JetDomain" => EuclideanSpace ℝ (Fin 3)
local notation "JetValue" => PiLp 2 (fun _ : Fin 4 => JetDomain)
local notation "JetBall" => Metric.ball (0 : JetDomain) 1
local notation "JetClosedBall" => Metric.closedBall (0 : JetDomain) 1
local notation "JetVolume" => Measure.restrict (volume : Measure JetDomain) JetBall
local notation "JetHilbert" => Lp JetValue 2 JetVolume
local notation "ScalarValues" => C(↥JetClosedBall, ℝ)
local notation "SkewValue" => EuclideanSpace ℝ (Fin 3 × Fin 3)
local notation "SkewHilbert" => Lp SkewValue 2 JetVolume

local instance : IsFiniteMeasure JetVolume :=
  isFiniteMeasure_restrict.mpr <|
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : JetDomain) 1).measure_lt_top).ne

local instance : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩

private def valueExtension (u : ScalarValues) (p : JetDomain) : ℝ :=
  if h : p ∈ JetClosedBall then u ⟨p, h⟩ else 0

private theorem valueExtension_memLp (u : ScalarValues) :
    MemLp (valueExtension u) ∞ JetVolume := by
  have hm : Measurable (valueExtension u) := by
    apply measurable_of_restrict_of_restrict_compl (s := JetClosedBall)
      Metric.isClosed_closedBall.measurableSet
    · change Measurable (fun p : ↥JetClosedBall => valueExtension u p.val)
      convert u.continuous.measurable using 1
      funext p
      exact dite_eq_left p.property
    · change Measurable (fun p : ↥JetClosedBallᶜ => valueExtension u p.val)
      convert (measurable_const : Measurable (fun _ : ↥JetClosedBallᶜ => (0 : ℝ))) using 1
      funext p
      exact dite_eq_right p.property
  apply memLp_top_of_bound hm.aestronglyMeasurable ‖u‖
  filter_upwards [] with p
  by_cases hp : p ∈ JetClosedBall
  · simpa [valueExtension, hp] using u.norm_coe_le_norm ⟨p, hp⟩
  · simp [valueExtension, hp]

private def valueLp (u : ScalarValues) : Lp ℝ ∞ JetVolume :=
  (valueExtension_memLp u).toLp (valueExtension u)

private theorem valueLp_ae (u : ScalarValues) :
    ⇑(valueLp u) =ᵐ[JetVolume] valueExtension u :=
  (valueExtension_memLp u).coeFn_toLp

private theorem valueLp_bound (u : ScalarValues) : ‖valueLp u‖ ≤ ‖u‖ := by
  have h : ∀ᵐ p ∂JetVolume, ‖valueLp u p‖ ≤ ‖u‖ := by
    filter_upwards [valueLp_ae u] with p hp
    rw [hp]
    by_cases hx : p ∈ JetClosedBall
    · simpa [valueExtension, hx] using u.norm_coe_le_norm ⟨p, hx⟩
    · simp [valueExtension, hx]
  simpa using Lp.norm_le_of_ae_bound (norm_nonneg u) h

private def valueLift : ScalarValues →L[ℝ] Lp ℝ ∞ JetVolume := by
  let A : ScalarValues →ₗ[ℝ] Lp ℝ ∞ JetVolume :=
    { toFun := valueLp
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [valueLp_ae (u + v), valueLp_ae u, valueLp_ae v,
          Lp.coeFn_add (valueLp u) (valueLp v)] with p huv hu hv hsum
        rw [huv, hsum]
        simp only [Pi.add_apply, hu, hv]
        by_cases hp : p ∈ JetClosedBall <;> simp [valueExtension, hp]
      map_smul' := fun a u => by
        apply Lp.ext
        filter_upwards [valueLp_ae (a • u), valueLp_ae u,
          Lp.coeFn_smul a (valueLp u)] with p hau hu hsmul
        rw [hau]
        change valueExtension (a • u) p = (a • valueLp u) p
        rw [hsmul]
        simp only [Pi.smul_apply, hu]
        by_cases hp : p ∈ JetClosedBall <;> simp [valueExtension, hp] }
  exact A.mkContinuous 1 fun u => by simpa [A] using valueLp_bound u

private def scalarAction : ScalarValues →L[ℝ] SkewHilbert →L[ℝ] SkewHilbert :=
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] SkewValue →L[ℝ] SkewValue).holderL
    JetVolume ∞ 2 2).comp valueLift

private theorem scalarAction_ae (u : ScalarValues) (y : SkewHilbert) :
    ⇑(scalarAction u y) =ᵐ[JetVolume] fun p => valueExtension u p • y p := by
  let L : ℝ →L[ℝ] SkewValue →L[ℝ] SkewValue := ContinuousLinearMap.lsmul ℝ ℝ
  filter_upwards [valueLp_ae u, L.coeFn_holder (r := 2) (valueLp u) y] with p hu hy
  change L.holder 2 (valueLp u) y p = valueExtension u p • y p
  rw [hy]
  change valueLp u p • y p = valueExtension u p • y p
  rw [hu]

private theorem scalarAction_bound (u : ScalarValues) (y : SkewHilbert) :
    ‖scalarAction u y‖ ≤ ‖u‖ * ‖y‖ := by
  let L : ℝ →L[ℝ] SkewValue →L[ℝ] SkewValue := ContinuousLinearMap.lsmul ℝ ℝ
  change ‖L.holder 2 (valueLp u) y‖ ≤ _
  calc
    _ ≤ ‖L‖ * ‖valueLp u‖ * ‖y‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖u‖ * ‖y‖ := by
      gcongr
      · exact ContinuousLinearMap.opNorm_lsmul_le
      · exact valueLp_bound u
    _ = _ := by rw [one_mul]

private theorem scalarAction_laws :
    (∀ y, scalarAction 1 y = y) ∧
      ∀ u v y, scalarAction (u * v) y = scalarAction u (scalarAction v y) := by
  constructor
  · intro y
    apply Lp.ext
    filter_upwards [scalarAction_ae 1 y,
      ae_restrict_mem (μ := (volume : Measure JetDomain)) Metric.isOpen_ball.measurableSet]
      with p hp hBall
    have hClosed : p ∈ JetClosedBall := Metric.ball_subset_closedBall hBall
    rw [hp]
    simp [valueExtension, hClosed]
  · intro u v y
    apply Lp.ext
    filter_upwards [scalarAction_ae (u * v) y, scalarAction_ae u (scalarAction v y),
      scalarAction_ae v y] with p huv hu hv
    rw [huv, hu, hv, smul_smul]
    by_cases hp : p ∈ JetClosedBall <;> simp [valueExtension, hp]

private def mixedJet (g b : JetDomain) : JetValue :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => JetDomain) 0 (fun i => g i • b))

private def skew (v : JetValue) : SkewValue :=
  WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => v ij.1.succ ij.2 - v ij.2.succ ij.1)

private def alternate (v w : JetDomain) : SkewValue :=
  WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => v ij.1 * w ij.2 - v ij.2 * w ij.1)

private theorem skew_product (a : ℝ) (v : JetValue) (g b : JetDomain) :
    skew (a • v + mixedJet g b) = a • skew v + alternate g b := by
  apply PiLp.ext
  intro ij
  simp only [skew, mixedJet, alternate, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply,
    Fin.cases_succ, smul_eq_mul]
  ring

private theorem alternate_skew (v w : JetDomain) : alternate v w = -alternate w v := by
  apply PiLp.ext
  intro ij
  simp only [alternate, PiLp.toLp_apply, PiLp.neg_apply]
  ring

private def exteriorProduct (C : JetHilbert →L[ℝ] SkewHilbert)
    (M : ScalarValues × JetHilbert →L[ℝ] JetHilbert →L[ℝ] JetHilbert) :
    JetHilbert →L[ℝ] JetHilbert →L[ℝ] SkewHilbert :=
  (C.postcomp JetHilbert).comp (M.comp (ContinuousLinearMap.inr ℝ ScalarValues JetHilbert))

private theorem exteriorProduct_ae (C : JetHilbert →L[ℝ] SkewHilbert)
    (J : JetHilbert →L[ℝ] Lp JetDomain 6 JetVolume)
    (M : ScalarValues × JetHilbert →L[ℝ] JetHilbert →L[ℝ] JetHilbert)
    (hC : ∀ z, ⇑(C z) =ᵐ[JetVolume] fun p => skew (z p))
    (hM : ∀ u z w, ⇑(M (u,z) w) =ᵐ[JetVolume] fun p =>
      valueExtension u p • w p + mixedJet (J z p) (J w p)) (z w : JetHilbert) :
    ⇑(exteriorProduct C M z w) =ᵐ[JetVolume] fun p => alternate (J z p) (J w p) := by
  change ⇑(C (M (0,z) w)) =ᵐ[JetVolume] _
  filter_upwards [hC (M (0,z) w), hM 0 z w] with p hc hm
  rw [hc, hm, skew_product]
  by_cases hp : p ∈ JetClosedBall <;> simp [valueExtension, hp]

theorem the_continuous_two_form_action_and_the_true_alternating_product_satisfy_the_complete_leibniz_identity :
  let E := EuclideanSpace ℝ (Fin 3)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    letI : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
    let cross := fun (g b : E) => (WithLp.toLp 2
      (Fin.cases (motive := fun _ : Fin 4 => E) 0 (fun i => g i • b)) : V)
    let Y := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let sk := fun (v : V) => (WithLp.toLp 2
      (fun ij : Fin 3 × Fin 3 => v ij.1.succ ij.2 - v ij.2.succ ij.1) : Y)
    let Y₂ := Lp Y 2 μ
    let wedge := fun (v w : E) => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
      v ij.1 * w ij.2 - v ij.2 * w ij.1) : Y)
    ∀ (C : H →L[ℝ] Y₂) (J : H →L[ℝ] Lp E 6 μ)
      (M : X × H →L[ℝ] H →L[ℝ] H),
      (∀ z, ⇑(C z) =ᵐ[μ] fun p => sk (z p)) →
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) →
      ∃ (U : X →L[ℝ] Y₂ →L[ℝ] Y₂) (Q : H →L[ℝ] H →L[ℝ] Y₂),
        (∀ (u : X) (y : Y₂), (⇑(U u y) =ᵐ[μ] fun p => ext u p • y p) ∧
            ‖U u y‖ ≤ ‖u‖ * ‖y‖) ∧
        (∀ y, U 1 y = y) ∧ (∀ u v y, U (u * v) y = U u (U v y)) ∧
        (∀ z w : H, Q z w = C (M (0,z) w) ∧
          (⇑(Q z w) =ᵐ[μ] fun p => wedge (J z p) (J w p)) ∧ Q z w = -Q w z) ∧
        (∀ q : X × H, ∀ w, C (M q w) = U q.1 (C w) + Q q.2 w) := by
  intro E V B μ H K X ext cross Y sk Y₂ wedge C J M hC hM
  have hQ (z w : JetHilbert) :
      ⇑(exteriorProduct C M z w) =ᵐ[JetVolume] fun p => alternate (J z p) (J w p) :=
    exteriorProduct_ae C J M hC hM z w
  refine ⟨scalarAction, exteriorProduct C M,
    fun u y => ⟨scalarAction_ae u y, scalarAction_bound u y⟩,
    scalarAction_laws.1, scalarAction_laws.2, ?_, ?_⟩
  · intro z w
    refine ⟨rfl, hQ z w, ?_⟩
    apply Lp.ext
    filter_upwards [hQ z w, hQ w z, Lp.coeFn_neg (exteriorProduct C M w z)]
      with p hzw hwz hn
    rw [hzw, hn]
    change alternate (J z p) (J w p) = -exteriorProduct C M w z p
    rw [hwz]
    exact alternate_skew _ _
  · rintro ⟨u,z⟩ w
    apply Lp.ext
    change ⇑(C (M (u,z) w)) =ᵐ[JetVolume] ⇑(scalarAction u (C w) + exteriorProduct C M z w)
    filter_upwards [hC (M (u,z) w), hM u z w, hC w, scalarAction_ae u (C w), hQ z w,
      Lp.coeFn_add (scalarAction u (C w)) (exteriorProduct C M z w)]
      with p hc hm hw hu hq hadd
    rw [hc, hm, hadd]
    change skew (valueExtension u p • w p + mixedJet (J z p) (J w p)) =
      scalarAction u (C w) p + exteriorProduct C M z w p
    rw [hu, hw, hq]
    exact skew_product _ _ _ _

end KnotHolonomy.ProofExecution20261113.ActualFirstJetMultiplicationGivesTheExteriorProductAndTheLeibnizRuleInEverySquareIntegrableSlot
