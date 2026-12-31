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

namespace KnotHolonomy.ProofExecution20261113.OneActualPolynomialSequenceApproximatesAllValueAndDerivativeSlotsInTheTrueFirstJet

universe u

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Slots" => PiLp 2 (fun _ : Fin 4 => Space)
local notation "axis" => (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ))
local notation "Ball" => Metric.ball (0 : Space) 1
local notation "ClosedBall" => Metric.closedBall (0 : Space) 1
private abbrev ballMeasure : Measure Space := (volume : Measure Space).restrict Ball
local notation "firstJet" => (fun (b : Space → Space) (p : Space) =>
  (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (b p) (fun i => fderiv ℝ b p (axis i))) : Slots))

private theorem norm_le_of_slot_bound {F : Type*} [NormedAddCommGroup F] {n : ℕ}
    (x : PiLp 2 (fun _ : Fin n => F)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i, ‖x i‖ ≤ δ) : ‖x‖ ≤ ((n : ℝ) + 1) * δ := by
  have hsum : ‖x‖ ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      (∑ i : Fin n, ‖x i‖ ^ 2) ≤ ∑ _i : Fin n, δ ^ 2 := by
        exact Finset.sum_le_sum (fun i _ => by
          nlinarith [mul_nonneg (sub_nonneg.mpr (hx i)) (add_nonneg hδ (norm_nonneg (x i)))])
      _ = (n : ℝ) * δ ^ 2 := by simp [nsmul_eq_mul]
  have hfactor : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    nlinarith [sq_nonneg (n : ℝ)]
  have hsq : ‖x‖ ^ 2 ≤ (((n : ℝ) + 1) * δ) ^ 2 := by
    calc
      ‖x‖ ^ 2 ≤ (n : ℝ) * δ ^ 2 := hsum
      _ ≤ ((n : ℝ) + 1) ^ 2 * δ ^ 2 :=
        mul_le_mul_of_nonneg_right hfactor (sq_nonneg δ)
      _ = _ := by ring
  have hnonneg : 0 ≤ ((n : ℝ) + 1) * δ := by positivity
  exact (sq_le_sq₀ (norm_nonneg x) hnonneg).mp hsq

private theorem fderiv_coordinate {v : Space → Space} (hv : ContDiff ℝ 1 v)
    (p : Space) (i : Fin 3) (y : Space) :
    fderiv ℝ (fun x => v x i) p y = fderiv ℝ v p y i := by
  let proj : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have hv' : HasFDerivAt v (fderiv ℝ v p) p :=
    (hv.differentiable (by norm_num) p).hasFDerivAt
  have hp := proj.hasFDerivAt.comp p hv'
  exact DFunLike.congr_fun hp.fderiv y

private theorem lifted_approximation_bounds {b g : Space → Space}
    (hb : ContDiff ℝ 1 b) (hg : ContDiff ℝ 1 g) (p : Space)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hCoord : ∀ i : Fin 3, ‖g p i - b p i‖ ≤ δ ∧
      ‖fderiv ℝ (fun x => g x i) p - fderiv ℝ (fun x => b x i) p‖ ≤ δ) :
    ‖g p - b p‖ ≤ 4 * δ ∧ ‖fderiv ℝ g p - fderiv ℝ b p‖ ≤ 4 * δ := by
  have hValue : ‖g p - b p‖ ≤ 4 * δ := by
    simpa [show (3 : ℝ) + 1 = 4 by norm_num] using norm_le_of_slot_bound (g p - b p) hδ (fun i => (hCoord i).1)
  refine ⟨hValue, ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)⟩
  have hyδ : 0 ≤ δ * ‖y‖ := mul_nonneg hδ (norm_nonneg _)
  have hSlot (i : Fin 3) : ‖((fderiv ℝ g p - fderiv ℝ b p) y) i‖ ≤ δ * ‖y‖ := by
    let d := fderiv ℝ (fun x => g x i) p - fderiv ℝ (fun x => b x i) p
    have hd : ‖d‖ ≤ δ := (hCoord i).2
    have hEval : ((fderiv ℝ g p - fderiv ℝ b p) y) i = d y := by
      change fderiv ℝ g p y i - fderiv ℝ b p y i =
        fderiv ℝ (fun x => g x i) p y - fderiv ℝ (fun x => b x i) p y
      rw [fderiv_coordinate hg, fderiv_coordinate hb]
    rw [hEval]
    exact (d.le_opNorm y).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  calc
    ‖(fderiv ℝ g p - fderiv ℝ b p) y‖ ≤ 4 * (δ * ‖y‖) := by
      simpa [show (3 : ℝ) + 1 = 4 by norm_num] using norm_le_of_slot_bound ((fderiv ℝ g p - fderiv ℝ b p) y) hyδ hSlot
    _ = (4 * δ) * ‖y‖ := by ring

private theorem firstJet_memLp {b : Space → Space} (hb : ContDiff ℝ 1 b) :
    MemLp (firstJet b) 2 ballMeasure := by
  have hDerivative : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by simp)
  have hJet : Continuous (firstJet b) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => Space)).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hb.continuous
    · exact hDerivative.clm_apply continuous_const
  have hK : IsCompact ClosedBall := isCompact_closedBall 0 1
  let : IsFiniteMeasure ballMeasure :=
    isFiniteMeasure_restrict.mpr ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (hK.measure_lt_top (μ := (volume : Measure Space)))).ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hJet.continuousOn
  apply MemLp.of_bound hJet.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
  exact hC p (Metric.ball_subset_closedBall hp)

private theorem firstJet_error_bound {b g : Space → Space} (p : Space)
    {δ : ℝ} (hδ : 0 ≤ δ) (hValue : ‖g p - b p‖ ≤ δ)
    (hDerivative : ‖fderiv ℝ g p - fderiv ℝ b p‖ ≤ δ) :
    ‖firstJet g p - firstJet b p‖ ≤ 5 * δ := by
  have hSlots (i : Fin 4) : ‖(firstJet g p - firstJet b p) i‖ ≤ δ := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hValue
    · change ‖(fderiv ℝ g p - fderiv ℝ b p) (axis j)‖ ≤ δ
      have hUnit : ‖axis j‖ = 1 := by simp
      calc
        _ ≤ ‖fderiv ℝ g p - fderiv ℝ b p‖ * ‖axis j‖ :=
          (fderiv ℝ g p - fderiv ℝ b p).le_opNorm (axis j)
        _ = ‖fderiv ℝ g p - fderiv ℝ b p‖ := by rw [hUnit, mul_one]
        _ ≤ δ := hDerivative
  simpa [show (4 : ℝ) + 1 = 5 by norm_num] using norm_le_of_slot_bound (firstJet g p - firstJet b p) hδ hSlots


theorem the_same_degree_filtered_vector_polynomials_control_uniform_derivatives_and_the_true_hilbert_jet_distance :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let P : ℕ → Submodule ℝ (E → ℝ) :=
      Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
        (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
    Monotone P → (∀ f : E → ℝ, ContDiff ℝ 1 f → ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (g : E → ℝ), g ∈ P n ∧ ContDiff ℝ 1 g ∧
    ∀ x ∈ Metric.closedBall (0 : E) 1, ‖g x - f x‖ < ε ∧
        ‖fderiv ℝ g x - fderiv ℝ f x‖ < ε) →
    ∀ b : E → E, ContDiff ℝ 1 b → ∀ z : H, (⇑z =ᵐ[μ] jet b) →
      ∃ (m : ℕ → ℕ) (g : ℕ → E → E) (w : ℕ → H), StrictMono m ∧
        (∀ j, (∀ i, (fun p => g j p i) ∈ P (m j + 1)) ∧
          ContDiff ℝ 1 (g j) ∧ MemLp (jet (g j)) 2 μ ∧ (⇑(w j) =ᵐ[μ] jet (g j))) ∧
        TendstoUniformlyOn g b atTop (Metric.closedBall (0 : E) 1) ∧
        TendstoUniformlyOn (fun j => fderiv ℝ (g j)) (fderiv ℝ b) atTop
          (Metric.closedBall (0 : E) 1) ∧
        Tendsto w atTop (𝓝 z) := by
  dsimp only
  intro hmono hscalar b hb z hz
  let P : ℕ → Submodule ℝ (Space → ℝ) :=
    Nat.rec (motive := fun _ => Submodule ℝ (Space → ℝ))
      (Submodule.span ℝ ({1} : Set (Space → ℝ)))
      (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (Space → ℝ) (fun x : Space => x i)))
  let δ (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hbCoord (i : Fin 3) : ContDiff ℝ 1 (fun p : Space => b p i) :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ).contDiff.comp hb
  have hApprox (j : ℕ) (i : Fin 3) :=
    hscalar (fun p => b p i) (hbCoord i) (δ j) (hδ j)
  choose n a ha using hApprox
  let g : ℕ → Space → Space := fun j p => WithLp.toLp 2 (fun i => a j i p)
  have hgCoord (j : ℕ) (p : Space) (i : Fin 3) : g j p i = a j i p := rfl
  have hgSmooth (j : ℕ) : ContDiff ℝ 1 (g j) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr (fun i => (ha j i).2.1))

  -- Sum bounds all three chosen degrees, and the recursive maximum keeps them increasing.
  let d (j : ℕ) : ℕ := ∑ i, n j i
  have hdegree (j : ℕ) (i : Fin 3) : n j i ≤ d j :=
    Finset.single_le_sum (f := n j) (fun k _ => Nat.zero_le (n j k)) (Finset.mem_univ i)
  let m : ℕ → ℕ := Nat.rec (d 0) (fun j prev => max (prev + 1) (d (j + 1)))
  have hm : StrictMono m := by
    refine strictMono_nat_of_lt_succ (fun j => ?_)
    change m j < max (m j + 1) (d (j + 1))
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have hd (j : ℕ) : d j ≤ m j := by
    cases j with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hgMember (j : ℕ) (i : Fin 3) : (fun p => g j p i) ∈ P (m j + 1) := by
    change a j i ∈ P (m j + 1)
    exact hmono ((hdegree j i).trans ((hd j).trans (Nat.le_succ _))) (ha j i).1

  have hBounds (j : ℕ) (p : Space) (hp : p ∈ ClosedBall) :
      ‖g j p - b p‖ ≤ 4 * δ j ∧ ‖fderiv ℝ (g j) p - fderiv ℝ b p‖ ≤ 4 * δ j := by
    apply lifted_approximation_bounds hb (hgSmooth j) p (hδ j).le
    intro i
    obtain ⟨hval, hder⟩ := (ha j i).2.2 p hp
    exact ⟨by rw [hgCoord]; exact hval.le, hder.le⟩
  have hScaled : Tendsto (fun j => 4 * δ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul hδlim
  have eventually_small (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, 4 * δ j < ε :=
    hScaled.eventually (gt_mem_nhds hε)
  have hUniformValue : TendstoUniformlyOn g b atTop ClosedBall := by
    refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
    filter_upwards [eventually_small ε hε] with j hj p hp
    rw [dist_comm, dist_eq_norm]
    exact (hBounds j p hp).1.trans_lt hj
  have hUniformDerivative :
      TendstoUniformlyOn (fun j => fderiv ℝ (g j)) (fderiv ℝ b) atTop ClosedBall := by
    refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
    filter_upwards [eventually_small ε hε] with j hj p hp
    rw [dist_comm, dist_eq_norm]
    exact (hBounds j p hp).2.trans_lt hj

  have hgLp (j : ℕ) : MemLp (firstJet (g j)) 2 ballMeasure := firstJet_memLp (hgSmooth j)
  let w (j : ℕ) : Lp Slots 2 ballMeasure := (hgLp j).toLp (firstJet (g j))
  have hw (j : ℕ) : ⇑(w j) =ᵐ[ballMeasure] firstJet (g j) := (hgLp j).coeFn_toLp
  refine ⟨m, g, w, hm, fun j => ⟨hgMember j, hgSmooth j, hgLp j, hw j⟩,
    hUniformValue, hUniformDerivative, ?_⟩

  -- The restricted ball has finite volume, so the common bound on all jet slots
  -- controls the norm of the actual L² difference between the representatives.
  have hK : IsCompact ClosedBall := isCompact_closedBall 0 1
  let : IsFiniteMeasure ballMeasure :=
    isFiniteMeasure_restrict.mpr ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (hK.measure_lt_top (μ := (volume : Measure Space)))).ne
  let C : ℝ≥0∞ := ballMeasure univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hC : C ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hPointwise (j : ℕ) :
      ∀ᵐ p ∂ballMeasure, ‖firstJet (g j) p - firstJet b p‖ ≤ 5 * (4 * δ j) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
    obtain ⟨hValue, hDerivative⟩ := hBounds j p (Metric.ball_subset_closedBall hp)
    exact firstJet_error_bound p (by positivity) hValue hDerivative
  have hbLp : MemLp (firstJet b) 2 ballMeasure := firstJet_memLp hb
  have hDist (j : ℕ) : dist (w j) z ≤ C.toReal * (5 * (4 * δ j)) := by
    have hEst : eLpNorm (firstJet (g j) - firstJet b) 2 ballMeasure ≤
        C * ENNReal.ofReal (5 * (4 * δ j)) :=
      eLpNorm_le_of_ae_bound ((hgLp j).sub hbLp).aestronglyMeasurable (hPointwise j)
    rw [Lp.dist_def, eLpNorm_congr_ae ((hw j).sub hz)]
    calc
      _ ≤ (C * ENNReal.ofReal (5 * (4 * δ j))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hEst
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hFiveScaled : Tendsto (fun j => 5 * (4 * δ j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (5 : ℝ))).mul hScaled
  have hToZero : Tendsto (fun j => C.toReal * (5 * (4 * δ j))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C.toReal)).mul hFiveScaled
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [hToZero.eventually (gt_mem_nhds hε)] with j hj
  exact (hDist j).trans_lt hj

end KnotHolonomy.ProofExecution20261113.OneActualPolynomialSequenceApproximatesAllValueAndDerivativeSlotsInTheTrueFirstJet
