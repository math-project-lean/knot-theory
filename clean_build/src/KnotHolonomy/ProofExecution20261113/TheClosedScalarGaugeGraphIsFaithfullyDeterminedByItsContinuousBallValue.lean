import KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot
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
open KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot

namespace KnotHolonomy.ProofExecution20261113.TheClosedScalarGaugeGraphIsFaithfullyDeterminedByItsContinuousBallValue

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev JetValue := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev Ball := Metric.ball (0 : Space) 1
private abbrev ClosedBall := Metric.closedBall (0 : Space) 1
private abbrev ballMeasure := (volume : Measure Space).restrict Ball
private abbrev JetLp := Lp JetValue 2 ballMeasure
private abbrev ScalarLp := Lp ℝ 2 ballMeasure
private abbrev BallValues := C(↥ClosedBall, ℝ)

private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)

private abbrev direction (i : Fin 3) (f : Space → ℝ) (p : Space) : ℝ :=
  fderiv ℝ f p (axis i)

private abbrev gradient (f : Space → ℝ) (p : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => direction i f p)

private abbrev firstJet (b : Space → Space) (p : Space) : JetValue :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (b p) (fun i => fderiv ℝ b p (axis i)))

private abbrev smoothJets : Set JetLp :=
  {z | ∃ b : Space → Space, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[ballMeasure] firstJet b)}

private abbrev smoothPairs : Set (BallValues × JetLp) :=
  {q | ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧
    (∀ x : ↥ClosedBall, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[ballMeasure] firstJet (gradient f))}

private abbrev extendValue (u : BallValues) (p : Space) : ℝ :=
  if h : p ∈ ClosedBall then u ⟨p, h⟩ else 0

private instance : CompactSpace ↥ClosedBall :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Space) 1)

private instance : IsFiniteMeasure ballMeasure := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_ball_lt_top

private theorem ae_ball : ∀ᵐ p ∂ballMeasure, p ∈ Ball :=
  ae_restrict_mem (μ := (volume : Measure Space)) (Metric.isOpen_ball : IsOpen Ball).measurableSet

private theorem continuous_reads_into_l2 :
    ∃ T : BallValues →L[ℝ] ScalarLp, ∀ u,
      (⇑(T u) : Space → ℝ) =ᵐ[ballMeasure] extendValue u := by
  have hMem (u : BallValues) : MemLp (extendValue u) 2 ballMeasure := by
    refine MemLp.of_bound ?_ ‖u‖ ?_
    · apply ContinuousOn.aestronglyMeasurable _ (Metric.isOpen_ball : IsOpen Ball).measurableSet
      apply ContinuousOn.mono _ Metric.ball_subset_closedBall
      apply continuousOn_iff_continuous_domRestrict.mpr
      convert u.continuous using 1
      ext x
      simp only [Set.domRestrict_apply, extendValue, dite_eq_left x.property]
    · filter_upwards [ae_ball] with p hp
      have hpK := Metric.ball_subset_closedBall hp
      simpa only [extendValue, dite_eq_left hpK] using u.norm_coe_le_norm ⟨p, hpK⟩
  let read (u : BallValues) : ScalarLp := (hMem u).toLp (extendValue u)
  have hRead (u : BallValues) : (⇑(read u) : Space → ℝ) =ᵐ[ballMeasure] extendValue u :=
    (hMem u).coeFn_toLp
  let L : BallValues →ₗ[ℝ] ScalarLp :=
    { toFun := read
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [hRead (u + v), hRead u, hRead v, Lp.coeFn_add (read u) (read v),
          ae_ball] with p huv hu hv ha hp
        change read (u + v) p = (read u + read v) p
        rw [huv, ha]
        change extendValue (u + v) p = read u p + read v p
        rw [hu, hv]
        simp only [extendValue, dite_eq_left (Metric.ball_subset_closedBall hp), ContinuousMap.add_apply]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [hRead (c • u), hRead u, Lp.coeFn_smul c (read u), ae_ball]
          with p hcu hu hs hp
        change read (c • u) p = (c • read u) p
        rw [hcu, hs]
        change extendValue (c • u) p = c • read u p
        rw [hu]
        simp only [extendValue, dite_eq_left (Metric.ball_subset_closedBall hp), ContinuousMap.smul_apply] }
  have hBound (u : BallValues) :
      ‖L u‖ ≤ (measureUnivNNReal ballMeasure : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ‖u‖ := by
    apply Lp.norm_le_of_ae_bound (norm_nonneg u)
    filter_upwards [hRead u, ae_ball] with p hu hp
    have hpK := Metric.ball_subset_closedBall hp
    change ‖read u p‖ ≤ ‖u‖
    rw [hu]
    simpa only [extendValue, dite_eq_left hpK] using u.norm_coe_le_norm ⟨p, hpK⟩
  exact ⟨L.mkContinuous _ hBound, hRead⟩

private def coordinate (i : Fin 3) : JetValue →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp (PiLp.proj 2 (fun _ : Fin 4 => Space) 0)

private theorem coordinate_ae (i : Fin 3) (z : JetLp) :
    (⇑((coordinate i).compLpL 2 ballMeasure z) : Space → ℝ) =ᵐ[ballMeasure] fun p => z p 0 i :=
  (coordinate i).coeFn_compLpL z

private theorem scalar_test_pair {A : Type*} [TopologicalSpace A]
    {f : A → Space → ℝ} {F : A → ScalarLp} (hF : Continuous F)
    (hRead : ∀ a, (⇑(F a) : Space → ℝ) =ᵐ[ballMeasure] f a)
    {φ : Space → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Continuous (fun a => ∫ p, φ p * f a p ∂ballMeasure) ∧
      ∀ a, Integrable (fun p => φ p * f a p) ballMeasure := by
  have hφLp : MemLp φ 2 ballMeasure := hφ.memLp_of_hasCompactSupport hφc
  let test : ScalarLp := hφLp.toLp φ
  have hInner (a : A) : (fun p : Space => inner ℝ (F a p) (test p)) =ᵐ[ballMeasure]
      fun p => φ p * f a p := by
    filter_upwards [hRead a, hφLp.coeFn_toLp] with p hp hφp
    rw [hp, show test p = φ p from hφp, Real.inner_apply]
    exact mul_comm _ _
  refine ⟨?_, fun a => (L2.integrable_inner (𝕜 := ℝ) (F a) test).congr (hInner a)⟩
  have hTest (a : A) : inner ℝ (F a) test = ∫ p, φ p * f a p ∂ballMeasure := by
    rw [L2.inner_def]
    exact integral_congr_ae (hInner a)
  simp_rw [← hTest]
  exact hF.inner continuous_const

private theorem smooth_scalar_gradient_on_ball (f : Space → ℝ) (hf : ContDiff ℝ 2 f)
    (i : Fin 3) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ Ball) :
    (∫ p, φ p * direction i f p ∂ballMeasure) =
      -(∫ p, direction i φ p * f p ∂ballMeasure) := by
  have hDφ : Continuous (direction i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDf : Continuous (direction i f) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφc : HasCompactSupport (direction i φ) := hφc.fderiv_apply ℝ _
  have hDφB : tsupport (direction i φ) ⊆ Ball :=
    (tsupport_fderiv_apply_subset ℝ _).trans hφB
  have h₁ : Integrable (fun p => direction i φ p • f p) volume :=
    (hDφ.smul hf.continuous).integrable_of_hasCompactSupport hDφc.smul_right
  have h₂ : Integrable (fun p => φ p • direction i f p) volume :=
    (hφ.continuous.smul hDf).integrable_of_hasCompactSupport hφc.smul_right
  have h₃ : Integrable (fun p => φ p • f p) volume :=
    (hφ.continuous.smul hf.continuous).integrable_of_hasCompactSupport hφc.smul_right
  have hLeft : (∫ p, φ p * direction i f p ∂ballMeasure) = ∫ p, φ p * direction i f p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hp (hφB hs)), zero_mul]
  have hRight : (∫ p, direction i φ p * f p ∂ballMeasure) = ∫ p, direction i φ p * f p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hp (hDφB hs)), zero_mul]
  rw [hLeft, hRight]
  simpa only [smul_eq_mul] using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h₁ h₂ h₃
    (fun p _ => hφ.differentiable (by simp) p) (fun p _ => hf.differentiable (by simp) p)

private abbrev ScalarWeakGradient (q : BallValues × JetLp) : Prop :=
  ∀ (i : Fin 3) (φ : Space → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ball →
      (∫ p, φ p * (q.2 p 0 i) ∂ballMeasure) =
        -(∫ p, direction i φ p * extendValue q.1 p ∂ballMeasure)

private theorem closed_pair_has_weak_gradient {q : BallValues × JetLp}
    (hq : q ∈ closure smoothPairs) : q.2 ∈ closure smoothJets ∧ ScalarWeakGradient q := by
  have hSmooth : smoothPairs ⊆ Prod.snd ⁻¹' closure smoothJets := by
    rintro ⟨u, z⟩ ⟨f, hf, _, hJet⟩
    apply subset_closure
    refine ⟨gradient f, ?_, hJet⟩
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiff_const)
  refine ⟨closure_minimal hSmooth (isClosed_closure.preimage continuous_snd) hq, ?_⟩
  intro i φ hφ hφc hφB
  obtain ⟨T, hT⟩ := continuous_reads_into_l2
  let testLeft (v : BallValues × JetLp) := ∫ p, φ p * (v.2 p 0 i) ∂ballMeasure
  let testRight (v : BallValues × JetLp) :=
    -(∫ p, direction i φ p * extendValue v.1 p ∂ballMeasure)
  have hLeftCont : Continuous testLeft :=
    (scalar_test_pair (((coordinate i).compLpL 2 ballMeasure).continuous.comp continuous_snd)
      (fun v : BallValues × JetLp => coordinate_ae i v.2) hφ.continuous hφc).1
  have hDφ : Continuous (direction i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hRightCont : Continuous testRight :=
    (scalar_test_pair (T.continuous.comp continuous_fst)
      (fun v : BallValues × JetLp => hT v.1) hDφ (hφc.fderiv_apply ℝ _)).1.neg
  have hPair : smoothPairs ⊆ {v | testLeft v = testRight v} := by
    rintro v ⟨f, hf, hValue, hJet⟩
    change testLeft v = testRight v
    have hLeft : testLeft v = ∫ p, φ p * direction i f p ∂ballMeasure :=
      integral_congr_ae (hJet.mono fun p hp => congrArg (fun z : JetValue => φ p * z 0 i) hp)
    have hRight : testRight v = -(∫ p, direction i φ p * f p ∂ballMeasure) := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [ae_ball] with p hp
      have hpK := Metric.ball_subset_closedBall hp
      change direction i φ p * extendValue v.1 p = direction i φ p * f p
      simp only [extendValue, dite_eq_left hpK, hValue]
    exact hLeft.trans ((smooth_scalar_gradient_on_ball f hf i hφ hφc hφB).trans hRight.symm)
  exact closure_minimal hPair (isClosed_eq hLeftCont hRightCont) hq

private theorem equal_reads_give_equal_slots {q r : BallValues × JetLp}
    (hq : ScalarWeakGradient q) (hr : ScalarWeakGradient r) (hValue : q.1 = r.1) :
    ∀ᵐ p ∂ballMeasure, q.2 p 0 = r.2 p 0 := by
  have hEach (i : Fin 3) : ∀ᵐ p ∂ballMeasure, q.2 p 0 i = r.2 p 0 i := by
    let diff (p : Space) := q.2 p 0 i - r.2 p 0 i
    have hCoord (z : JetLp) : MemLp (fun p => z p 0 i) 2 ballMeasure :=
      (memLp_congr_ae (coordinate_ae i z)).mp (Lp.memLp ((coordinate i).compLpL 2 ballMeasure z))
    have hDiff : MemLp diff 2 ballMeasure := (hCoord q.2).sub (hCoord r.2)
    have hLocal : LocallyIntegrableOn diff Ball ballMeasure :=
      (hDiff.locallyIntegrable (by norm_num)).locallyIntegrableOn Ball
    have hSep : ∀ (φ : Space → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ball → (∫ p, φ p • diff p ∂ballMeasure) = 0 := by
      intro φ hφ hφc hφB
      have hInt (z : JetLp) : Integrable (fun p => φ p * z p 0 i) ballMeasure :=
        (scalar_test_pair ((coordinate i).compLpL 2 ballMeasure).continuous
          (coordinate_ae i) hφ.continuous hφc).2 z
      simp_rw [smul_eq_mul, diff, mul_sub]
      rw [integral_sub (hInt q.2) (hInt r.2), hq i φ hφ hφc hφB, hr i φ hφ hφc hφB,
        hValue, sub_self]
    have hZero := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLocal hSep
    filter_upwards [hZero, ae_ball] with p hp hpB
    exact sub_eq_zero.mp (hp hpB)
  filter_upwards [ae_all_iff.mpr hEach] with p hp
  exact PiLp.ext hp
theorem the_actual_closed_scalar_pair_has_the_same_weak_gradient_and_equal_continuous_values_force_equal_jets :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let K := Metric.closedBall (0 : E) 1
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let X := C(↥K, ℝ)
    let S := {q : X × H | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
      (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
    let ext := fun (u : X) (p : E) => if h : p ∈ K then u ⟨p,h⟩ else 0
    ∀ q ∈ closure S, ∀ r ∈ closure S,
      q.2 ∈ closure Z ∧ (
      ∀ (i : Fin 3) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ B →
        (∫ p, φ p * (q.2 p 0 i) ∂μ) =
          -∫ p, fderiv ℝ φ p (e i) * ext q.1 p ∂μ) ∧
      (q = r ↔ q.1 = r.1) := by
  dsimp only
  intro q hq r hr
  obtain ⟨hqJet, hqWeak⟩ := closed_pair_has_weak_gradient hq
  obtain ⟨hrJet, hrWeak⟩ := closed_pair_has_weak_gradient hr
  refine ⟨hqJet, hqWeak, ⟨congrArg Prod.fst, ?_⟩⟩
  intro hValue
  apply Prod.ext hValue
  exact (the_true_compactly_supported_weak_derivative_recovers_every_free_first_jet_from_its_value
    q.2 hqJet r.2 hrJet).2.mpr (equal_reads_give_equal_slots hqWeak hrWeak hValue)

end KnotHolonomy.ProofExecution20261113.TheClosedScalarGaugeGraphIsFaithfullyDeterminedByItsContinuousBallValue
