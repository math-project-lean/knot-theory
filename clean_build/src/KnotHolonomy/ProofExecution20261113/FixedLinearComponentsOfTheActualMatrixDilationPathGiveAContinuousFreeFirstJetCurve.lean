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

namespace KnotHolonomy.ProofExecution20261113.FixedLinearComponentsOfTheActualMatrixDilationPathGiveAContinuousFreeFirstJetCurve

universe u


local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Form" => Space →L[ℝ] Matrix2
local notation "Slot" => PiLp 2 (fun _ : Fin 4 => Space)
local notation "axis" => (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ))
local notation "unitBall" => Metric.ball (0 : Space) 1
local notation "unitMeasure" => Measure.restrict (volume : Measure Space) unitBall

local notation "firstJet" => (fun (b : Space → Space) (p : Space) =>
  (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (b p) (fun i => fderiv ℝ b p (axis i))) : Slot))

local notation "jetDensity" => (fun (b : Space → Space) (p : Space) =>
  ‖b p‖ ^ 2 + ∑ i, ‖fderiv ℝ b p (axis i)‖ ^ 2)

local notation "gapDensity" => (fun (a b : Space → Form) (p : Space) =>
  ‖a p - b p‖ ^ 2 + ‖fderiv ℝ a p - fderiv ℝ b p‖ ^ 2)

/-- The derivative of the difference of components acts by the given linear
map on the difference of matrix derivatives. -/
private theorem component_difference_derivative
    (Φ : Form →L[ℝ] Space) {a b : Space → Form}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (p v : Space) :
    fderiv ℝ (fun q => (Φ ∘ a) q - (Φ ∘ b) q) p v =
      Φ ((fderiv ℝ a p - fderiv ℝ b p) v) := by
  have ha' : HasFDerivAt a (fderiv ℝ a p) p :=
    (ha.differentiable (by simp) p).hasFDerivAt
  have hb' : HasFDerivAt b (fderiv ℝ b p) p :=
    (hb.differentiable (by simp) p).hasFDerivAt
  have hLeft : HasFDerivAt (Φ ∘ a) (Φ.comp (fderiv ℝ a p)) p :=
    Φ.hasFDerivAt.comp p ha'
  have hRight : HasFDerivAt (Φ ∘ b) (Φ.comp (fderiv ℝ b p)) p :=
    Φ.hasFDerivAt.comp p hb'
  change fderiv ℝ ((Φ ∘ a) - (Φ ∘ b)) p v = _
  rw [(hLeft.sub hRight).fderiv]
  change Φ (fderiv ℝ a p v) - Φ (fderiv ℝ b p v) =
    Φ (fderiv ℝ a p v - fderiv ℝ b p v)
  rw [map_sub]

set_option synthInstance.maxHeartbeats 220000 in
/-- There is one value slot and exactly three unit-direction derivative slots.
The number of derivative slots is the coefficient needed for both terms. -/
private theorem component_jet_density_bound
    (Φ : Form →L[ℝ] Space) {a b : Space → Form}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (p : Space) :
    jetDensity (fun q => (Φ ∘ a) q - (Φ ∘ b) q) p ≤
      (3 * ‖Φ‖ ^ 2) * gapDensity a b p := by
  have hAxis (i : Fin 3) : ‖axis i‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have square_op_bound (w : Form) : ‖Φ w‖ ^ 2 ≤ ‖Φ‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      (Φ.le_opNorm w)
  have hValue : ‖(Φ ∘ a) p - (Φ ∘ b) p‖ ^ 2 ≤ ‖Φ‖ ^ 2 * ‖a p - b p‖ ^ 2 := by
    change ‖Φ (a p) - Φ (b p)‖ ^ 2 ≤ _
    rw [← map_sub]
    exact square_op_bound (a p - b p)
  let L := fderiv ℝ a p - fderiv ℝ b p
  have hDirection (i : Fin 3) : ‖L (axis i)‖ ≤ ‖L‖ := by
    calc
      ‖L (axis i)‖ ≤ ‖L‖ * ‖axis i‖ := L.le_opNorm (axis i)
      _ = ‖L‖ := by rw [hAxis i, mul_one]
  have hDerivative (i : Fin 3) :
      ‖fderiv ℝ (fun q => (Φ ∘ a) q - (Φ ∘ b) q) p (axis i)‖ ^ 2 ≤
        ‖Φ‖ ^ 2 * ‖L‖ ^ 2 := by
    rw [component_difference_derivative Φ ha hb p (axis i)]
    have hDirectionSq : ‖L (axis i)‖ ^ 2 ≤ ‖L‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg (L (axis i))) (norm_nonneg L)).2 (hDirection i)
    calc
      ‖Φ (L (axis i))‖ ^ 2 ≤ ‖Φ‖ ^ 2 * ‖L (axis i)‖ ^ 2 :=
        square_op_bound (L (axis i))
      _ ≤ ‖Φ‖ ^ 2 * ‖L‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hDirectionSq (sq_nonneg _)
  have hSum :
      (∑ i, ‖fderiv ℝ (fun q => (Φ ∘ a) q - (Φ ∘ b) q) p (axis i)‖ ^ 2) ≤
        3 * (‖Φ‖ ^ 2 * ‖L‖ ^ 2) := by
    calc
      _ ≤ ∑ _i : Fin 3, ‖Φ‖ ^ 2 * ‖L‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => hDerivative i)
      _ = _ := by simp
  calc
    _ ≤ ‖Φ‖ ^ 2 * ‖a p - b p‖ ^ 2 + 3 * (‖Φ‖ ^ 2 * ‖L‖ ^ 2) :=
      add_le_add hValue hSum
    _ ≤ 3 * (‖Φ‖ ^ 2 * ‖a p - b p‖ ^ 2) + 3 * (‖Φ‖ ^ 2 * ‖L‖ ^ 2) := by
      apply add_le_add ?_ le_rfl
      nlinarith [mul_nonneg (sq_nonneg ‖Φ‖) (sq_nonneg ‖a p - b p‖)]
    _ = (3 * ‖Φ‖ ^ 2) * gapDensity a b p := by
      change _ = (3 * ‖Φ‖ ^ 2) * (‖a p - b p‖ ^ 2 + ‖L‖ ^ 2)
      ring

set_option synthInstance.maxHeartbeats 220000 in
/-- Continuity of the densities on the compact closed ball justifies the
integral comparison on the open unit ball. -/
private theorem component_jet_integral_bound
    (Φ : Form →L[ℝ] Space) {a b : Space → Form}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hDiff : ContDiff ℝ 1 (fun q => (Φ ∘ a) q - (Φ ∘ b) q)) :
    (∫ p in unitBall, jetDensity (fun q => (Φ ∘ a) q - (Φ ∘ b) q) p) ≤
      (3 * ‖Φ‖ ^ 2) * (∫ p in unitBall, gapDensity a b p) := by
  let c : Space → Space := fun q => (Φ ∘ a) q - (Φ ∘ b) q
  have hDiffDerivative : Continuous (fderiv ℝ c) := hDiff.continuous_fderiv (by simp)
  have hSlot (i : Fin 3) : Continuous (fun p : Space => ‖fderiv ℝ c p (axis i)‖ ^ 2) :=
    (hDiffDerivative.clm_apply continuous_const).norm.pow 2
  have hSum : Continuous (fun p : Space => ∑ i, ‖fderiv ℝ c p (axis i)‖ ^ 2) :=
    continuous_finsetSum _ (fun i _ => hSlot i)
  have hJetContinuous : Continuous (jetDensity c) :=
    (hDiff.continuous.norm.pow 2).add hSum
  have hMatrixValue : Continuous (fun p : Space => a p - b p) :=
    ha.continuous.sub hb.continuous
  have hMatrixDerivative : Continuous (fun p : Space => fderiv ℝ a p - fderiv ℝ b p) :=
    (ha.continuous_fderiv (by simp)).sub (hb.continuous_fderiv (by simp))
  have hOperatorNorm := continuous_norm (E := Space →L[ℝ] Form)
  have hDerivativeNorm : Continuous (fun p : Space => ‖fderiv ℝ a p - fderiv ℝ b p‖) :=
    hOperatorNorm.comp hMatrixDerivative
  have hDerivativeSq : Continuous (fun p : Space => ‖fderiv ℝ a p - fderiv ℝ b p‖ ^ 2) :=
    hDerivativeNorm.pow 2
  have hGapContinuous : Continuous (gapDensity a b) :=
    (hMatrixValue.norm.pow 2).add hDerivativeSq
  let C : ℝ := 3 * ‖Φ‖ ^ 2
  have hUpperContinuous : Continuous (fun p : Space => C * gapDensity a b p) :=
    continuous_const.mul hGapContinuous
  have hCompact : IsCompact (Metric.closedBall (0 : Space) 1) := isCompact_closedBall _ _
  have hJetIntegrable : IntegrableOn (jetDensity c) unitBall :=
    (hJetContinuous.continuousOn.integrableOn_compact hCompact).mono_set
      Metric.ball_subset_closedBall
  have hUpperIntegrable : IntegrableOn (fun p : Space => C * gapDensity a b p) unitBall :=
    (hUpperContinuous.continuousOn.integrableOn_compact hCompact).mono_set
      Metric.ball_subset_closedBall
  calc
    _ ≤ ∫ p in unitBall, C * gapDensity a b p :=
      setIntegral_mono_on hJetIntegrable hUpperIntegrable Metric.isOpen_ball.measurableSet
        (fun p _ => component_jet_density_bound Φ ha hb p)
    _ = _ := integral_const_mul C _

/-- The zero spatial component has four zero slots, including its derivative. -/
private theorem zero_component_jet :
    firstJet (0 : Space → Space) = (0 : Space → Slot) := by
  funext p
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change fderiv ℝ (0 : Space → Space) p (axis j) = 0
    have hZero : fderiv ℝ (0 : Space → Space) p = 0 := by
      rw [fderiv_zero, Pi.zero_apply]
    rw [hZero, zero_apply]

/-- The squared-distance estimate gives strong continuity in the actual Lp
norm by squeezing its square and then taking the continuous square root. -/
private theorem component_continuous_from_gap
    (x : ℝ → Lp Slot 2 unitMeasure) (gap : ℝ → ℝ → ℝ) (C : ℝ)
    (hGap : ∀ t, Tendsto (fun s => gap s t) (𝓝 t) (𝓝 0))
    (hBound : ∀ s t, ‖x s - x t‖ ^ 2 ≤ C * gap s t) :
    Continuous x := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hUpper : Tendsto (fun s => C * gap s t) (𝓝 t) (𝓝 0) := by
    simpa only [mul_zero] using (hGap t).const_mul C
  have hSquares : Tendsto (fun s => ‖x s - x t‖ ^ 2) (𝓝 t) (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun s => hBound s t) hUpper
  have hRoot := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hSquares
  change Tendsto (fun s => Real.sqrt (‖x s - x t‖ ^ 2)) (𝓝 t) (𝓝 (Real.sqrt 0)) at hRoot
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hRoot


set_option synthInstance.maxHeartbeats 220000 in
theorem the_actual_first_jet_curve_of_each_linear_matrix_component_is_continuous_with_quantitative_gap :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let W := E →L[ℝ] Matrix2
    let gap := fun (A B : E → W) =>
      ∫ p in Metric.ball (0 : E) 1, ‖A p - B p‖ ^ 2 +
        ‖fderiv ℝ A p - fderiv ℝ B p‖ ^ 2
    let J := fun (b : E → E) =>
      ∫ p in B, ‖b p‖ ^ 2 + ∑ i, ‖fderiv ℝ b p (e i)‖ ^ 2
    (∀ b : E → E, ContDiff ℝ 1 b → MemLp (jet b) 2 μ) →
    (∀ b c : E → E, ContDiff ℝ 1 b → ContDiff ℝ 1 c →
      ∀ z w : H, (⇑z =ᵐ[μ] jet b) → (⇑w =ᵐ[μ] jet c) →
        ‖z - w‖ ^ 2 = J (fun p => b p - c p)) →
    ∀ (a : ℝ → E → W) (Φ : W →L[ℝ] E), a 0 = 0 →
      (∀ t, ContDiff ℝ 1 (a t)) →
      (∀ t, Tendsto (fun s => gap (a s) (a t)) (𝓝 t) (𝓝 0)) →
      ∃ x : ℝ → H, Continuous x ∧ x 0 = 0 ∧
        (∀ t, ContDiff ℝ 1 (Φ ∘ a t) ∧ (⇑(x t) =ᵐ[μ] jet (Φ ∘ a t))) ∧
        ∀ s t, ‖x s - x t‖ ^ 2 ≤ 3 * ‖Φ‖ ^ 2 * gap (a s) (a t) := by
  dsimp only
  intro hMem hDistance a Φ haZero ha hGap
  let b : ℝ → Space → Space := fun t => Φ ∘ a t
  have hb (t : ℝ) : ContDiff ℝ 1 (b t) := Φ.contDiff.comp (ha t)
  let x : ℝ → Lp Slot 2 unitMeasure := fun t =>
    (hMem (b t) (hb t)).toLp (firstJet (b t))
  have hRepresentative (t : ℝ) : ⇑(x t) =ᵐ[unitMeasure] firstJet (b t) :=
    (hMem (b t) (hb t)).coeFn_toLp
  have hAtZero : x 0 = 0 := by
    have hbZero : b 0 = 0 := by
      funext p
      change Φ (a 0 p) = 0
      rw [haZero]
      exact Φ.map_zero
    apply Lp.ext
    exact (hRepresentative 0).trans (by
      rw [hbZero, zero_component_jet]
      exact (Lp.coeFn_zero Slot 2 unitMeasure).symm)
  have hBound (s t : ℝ) :
      ‖x s - x t‖ ^ 2 ≤ (3 * ‖Φ‖ ^ 2) * (∫ p in unitBall, gapDensity (a s) (a t) p) := by
    calc
      ‖x s - x t‖ ^ 2 =
          ∫ p in unitBall, jetDensity (fun q => b s q - b t q) p :=
        hDistance (b s) (b t) (hb s) (hb t) (x s) (x t)
          (hRepresentative s) (hRepresentative t)
      _ ≤ _ := component_jet_integral_bound Φ (ha s) (ha t) ((hb s).sub (hb t))
  have hContinuous : Continuous x :=
    component_continuous_from_gap x
      (fun s t => ∫ p in unitBall, gapDensity (a s) (a t) p)
      (3 * ‖Φ‖ ^ 2) hGap hBound
  exact ⟨x, hContinuous, hAtZero, fun t => ⟨hb t, hRepresentative t⟩, hBound⟩

end KnotHolonomy.ProofExecution20261113.FixedLinearComponentsOfTheActualMatrixDilationPathGiveAContinuousFreeFirstJetCurve

