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

namespace KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue

universe u


local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Slot" => PiLp 2 (fun _ : Fin 4 => Space)
local notation "axis" => (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ))

local notation "firstJet" => (fun (b : Space → Space) (p : Space) =>
  (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (b p) (fun i => fderiv ℝ b p (axis i))) : Slot))

local notation "jetEnergy" => (fun (r : ℝ) (b : Space → Space) =>
  ∫ p in Metric.ball (0 : Space) r, ‖b p‖ ^ 2 + ∑ i, ‖fderiv ℝ b p (axis i)‖ ^ 2)

private theorem jet_memLp (r : ℝ) {b : Space → Space} (hb : ContDiff ℝ 1 b) :
    MemLp (firstJet b) 2 ((volume : Measure Space).restrict (Metric.ball 0 r)) := by
  have hDerivative : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by simp)
  have hJet : Continuous (firstJet b) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => Space)).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hb.continuous
    · exact hDerivative.clm_apply continuous_const
  let B := Metric.ball (0 : Space) r
  let K := Metric.closedBall (0 : Space) r
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hK : IsCompact K := isCompact_closedBall 0 r
  let μ := (volume : Measure Space).restrict B
  let : IsFiniteMeasure μ := ⟨by
    rw [show μ = (volume : Measure Space).restrict B from rfl, Measure.restrict_apply_univ]
    exact (measure_mono hBK).trans_lt hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hJet.continuousOn
  apply MemLp.of_bound hJet.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hB] with p hp
  exact hC p (hBK hp)

private theorem jet_ae_of_eqOn_ball (r : ℝ) {b c : Space → Space}
    (h : EqOn b c (Metric.ball (0 : Space) r)) :
    firstJet b =ᵐ[(volume : Measure Space).restrict (Metric.ball 0 r)] firstJet c := by
  have hB : IsOpen (Metric.ball (0 : Space) r) := Metric.isOpen_ball
  filter_upwards [ae_restrict_mem hB.measurableSet] with p hp
  have hGerm : b =ᶠ[𝓝 p] c :=
    Filter.Eventually.mono (hB.mem_nhds hp) (fun _ hq => h hq)
  have hDerivative : fderiv ℝ b p = fderiv ℝ c p := hGerm.fderiv_eq
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h hp
  · exact DFunLike.congr_fun hDerivative (axis j)

private theorem jet_pointwise_algebra {b c : Space → Space}
    (hb : ContDiff ℝ 1 b) (hc : ContDiff ℝ 1 c) (p : Space) :
    firstJet (fun q => b q - c q) p = firstJet b p - firstJet c p ∧
    ∀ t : ℝ, firstJet (fun q => b q + t • c q) p = firstJet b p + t • firstJet c p := by
  have hb' : HasFDerivAt b (fderiv ℝ b p) p :=
    (hb.differentiable (by simp) p).hasFDerivAt
  have hc' : HasFDerivAt c (fderiv ℝ c p) p :=
    (hc.differentiable (by simp) p).hasFDerivAt
  have hSub :
      fderiv ℝ (fun q => b q - c q) p = fderiv ℝ b p - fderiv ℝ c p :=
    (hb'.sub hc').fderiv
  have hAdd (t : ℝ) :
      fderiv ℝ (fun q => b q + t • c q) p = fderiv ℝ b p + t • fderiv ℝ c p :=
    (hb'.add (hc'.const_smul t)).fderiv
  constructor
  · apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change fderiv ℝ (fun q => b q - c q) p (axis j) =
        fderiv ℝ b p (axis j) - fderiv ℝ c p (axis j)
      rw [hSub, sub_apply]
  · intro t
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change fderiv ℝ (fun q => b q + t • c q) p (axis j) =
        fderiv ℝ b p (axis j) + t • fderiv ℝ c p (axis j)
      rw [hAdd, add_apply, smul_apply]

private theorem jet_lp_norm_sq (r : ℝ) {b : Space → Space}
    {z : Lp Slot 2 ((volume : Measure Space).restrict (Metric.ball 0 r))}
    (hz : (⇑z =ᵐ[(volume : Measure Space).restrict (Metric.ball 0 r)] firstJet b)) :
    ‖z‖ ^ 2 = jetEnergy r b := by
  let μ := (volume : Measure Space).restrict (Metric.ball 0 r)
  let integralSq : ℝ := ∫ p, ‖z p‖ ^ 2 ∂μ
  have hI : 0 ≤ integralSq := integral_nonneg (fun p => sq_nonneg ‖z p‖)
  have hExponent : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hNorm : ‖z‖ = Real.sqrt integralSq := by
    have hRpowIntegral : 0 ≤ ∫ p, ‖z p‖ ^ (2 : ℝ) ∂μ :=
      integral_nonneg (fun p => Real.rpow_nonneg (norm_nonneg (z p)) _)
    rw [Lp.norm_def, (Lp.memLp z).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      hExponent, ENNReal.toReal_ofReal (Real.rpow_nonneg hRpowIntegral _), Real.sqrt_eq_rpow,
      one_div]
    exact congrArg (fun s : ℝ => s ^ (2 : ℝ)⁻¹)
      (integral_congr_ae (Eventually.of_forall fun p => Real.rpow_two ‖z p‖))
  have hSlots (p : Space) :
      ‖firstJet b p‖ ^ 2 = ‖b p‖ ^ 2 + ∑ i, ‖fderiv ℝ b p (axis i)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    rfl
  calc
    ‖z‖ ^ 2 = (Real.sqrt integralSq) ^ 2 := congrArg (fun s : ℝ => s ^ 2) hNorm
    _ = integralSq := Real.sq_sqrt hI
    _ = jetEnergy r b := by
      apply integral_congr_ae
      filter_upwards [hz] with p hp
      exact (congrArg (fun v : Slot => ‖v‖ ^ 2) hp).trans (hSlots p)

private theorem jet_faithful (r : ℝ) (hr : 0 < r) {b c : Space → Space}
    (hb : Continuous b) (hc : Continuous c)
    {z w : Lp Slot 2 ((volume : Measure Space).restrict (Metric.ball 0 r))}
    (hz : ⇑z =ᵐ[(volume : Measure Space).restrict (Metric.ball 0 r)] firstJet b)
    (hw : ⇑w =ᵐ[(volume : Measure Space).restrict (Metric.ball 0 r)] firstJet c) :
    z = w ↔ EqOn b c (Metric.closedBall (0 : Space) r) := by
  let B := Metric.ball (0 : Space) r
  let μ := (volume : Measure Space).restrict B
  have hB : IsOpen B := Metric.isOpen_ball
  constructor
  · intro hzw
    have hJet : firstJet b =ᵐ[μ] firstJet c := hz.symm.trans (hzw ▸ hw)
    have hValue : b =ᵐ[μ] c := by
      filter_upwards [hJet] with p hp
      exact congrArg (fun v : Slot => v 0) hp
    have hPointwise : EqOn b c B :=
      Measure.eqOn_of_ae_eq hValue hb.continuousOn hc.continuousOn
        (by rw [hB.interior_eq]; exact subset_closure)
    have hClosure : closure B = Metric.closedBall (0 : Space) r :=
      closure_ball _ hr.ne'
    rw [← hClosure]
    exact hPointwise.closure hb hc
  · intro hEqual
    apply Lp.ext
    exact hz.trans ((jet_ae_of_eqOn_ball r
      (hEqual.mono Metric.ball_subset_closedBall)).trans hw.symm)

theorem the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    ∀ r : ℝ, 0 < r →
    let B := Metric.ball (0 : E) r
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let J := fun (b : E → E) =>
      ∫ p in B, ‖b p‖ ^ 2 + ∑ i, ‖fderiv ℝ b p (e i)‖ ^ 2
    (∀ b : E → E, ContDiff ℝ 1 b → MemLp (jet b) 2 μ) ∧
    (∀ b c : E → E, ContDiff ℝ 1 b → ContDiff ℝ 1 c →
      ∀ z w : H, (⇑z =ᵐ[μ] jet b) → (⇑w =ᵐ[μ] jet c) →
        ‖z - w‖ ^ 2 = J (fun p => b p - c p) ∧
        (z = w ↔ ∀ p ∈ Metric.closedBall (0 : E) r, b p = c p) ∧
        ∀ t : ℝ, (⇑(z + t • w) =ᵐ[μ] jet (fun p => b p + t • c p))) ∧
    ∀ b c : E → E, ContDiff ℝ 1 b → ContDiff ℝ 1 c →
      (∀ p ∈ B, b p = c p) → jet b =ᵐ[μ] jet c := by
  dsimp only
  intro r hr
  refine ⟨fun _ hb => jet_memLp r hb, ?_, ?_⟩
  · intro b c hb hc z w hz hw
    have hSub :
        ⇑(z - w) =ᵐ[(volume : Measure Space).restrict (Metric.ball 0 r)]
          firstJet (fun p => b p - c p) := by
      filter_upwards [Lp.coeFn_sub z w, hz, hw] with p hp hbp hcp
      calc
        (z - w) p = z p - w p := hp
        _ = firstJet b p - firstJet c p := by rw [hbp, hcp]
        _ = firstJet (fun q => b q - c q) p :=
          (jet_pointwise_algebra hb hc p).1.symm
    refine ⟨jet_lp_norm_sq r hSub, jet_faithful r hr hb.continuous hc.continuous hz hw, ?_⟩
    intro t
    filter_upwards [Lp.coeFn_add z (t • w), Lp.coeFn_smul t w, hz, hw] with p hp htp hbp hcp
    calc
      (z + t • w) p = z p + (t • w) p := hp
      _ = firstJet b p + t • firstJet c p := by
        change (t • w) p = t • w p at htp
        rw [htp, hbp, hcp]
      _ = firstJet (fun q => b q + t • c q) p :=
        ((jet_pointwise_algebra hb hc p).2 t).symm
  · intro b c _ _ h
    exact jet_ae_of_eqOn_ball r h

end KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
