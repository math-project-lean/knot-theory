import KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed
import KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationBranchIsActuallyOpen
import KnotHolonomy.ProofExecution20261113.OriginalWholeDilationHasItsActualUniformNeumannInverse
import KnotHolonomy.ProofExecution20261113.OriginalOrthogonalPullbackKeepsItsActualWeakJets

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationReturnsItsActualUnitGauge

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (weakJet)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
  (BoundaryTrace traceNormal metricDelta sameTraceRead)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd actualGaugeRows curvatureRow)
open OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed (GaugeJet)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (originalCurvature originalBallCurvatureEnergy)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)

def ExpectedActualSmallEnergyCoulombDilationReturnsItsUnitGauge : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ (X₂ : Submodule ℝ (Jet 2)) (tr₂ : BoundaryTrace 2 X₂)
    (X : Submodule ℝ (Jet 3)) (tr : BoundaryTrace 3 X) (I : X →L[ℝ] X₂)
    (η δ : ℝ),
    actualTraceGraph X₂ tr₂ ∧ actualTraceGraph X tr ∧
    IsClosed (X₂ : Set (Jet 2)) ∧ IsClosed (X : Set (Jet 3)) ∧
    CompleteSpace X₂ ∧ CompleteSpace X ∧ sameTraceRead tr₂ tr I ∧ 0 < η ∧ 0 < δ ∧
    ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
      (∀ x ∈ ClosedBall, (g x).PosDef) → physicalCoefficientRows g ρ G n →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η) →
      (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
        |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η) →
      ∃ (ε C : ℝ), 0 < ε ∧ 0 < C ∧
        ∀ (Γ : Type u) [Finite Γ] (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2),
          (∀ (γ : Γ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
            G (rot γ x) i j = ∑ a : Fin 4, ∑ b : Fin 4,
              rotationEntry (rot γ) i a * G x a b * rotationEntry (rot γ) j b) →
          ∀ (A : Fin 4 → E4 → V), (∀ i, ContDiff ℝ ∞ (A i)) →
            (∀ (γ : Γ) x, x ∈ ClosedBall → ∀ i : Fin 4, A i x =
              ∑ j : Fin 4, rotationEntry (rot γ) j i • actualAd (τ γ)⁻¹ (A j (rot γ x))) →
            originalBallCurvatureEnergy g ρ A 1 < ENNReal.ofReal (ε ^ 2) →
            ∃ (v : GaugeJet) (U : E4 → SU2) (a : Fin 4 → X)
              (a₄ : Fin 4 → Lp V 4 μ) (a₁₂ : Fin 4 → Lp V 12 μ),
              weakJet v ∧ Measurable U ∧
              ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
              (∀ γ, (fun x : E4 => U (rot γ x)) =ᵐ[μ] fun x => τ γ * U x * (τ γ)⁻¹) ∧
              (∀ᵐ x ∂μ, actualGaugeRows (U x) (fun i => A i x)
                (fun k i => direction (A i) k x) (fun i => v.2.1 i x) (fun k i => v.2.2 i k x)
                (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x)) ∧
              traceNormal tr n a =ᵐ[σ] (0 : Sphere → V) ∧
              traceNormal tr₂ n (fun j => I (a j)) =ᵐ[σ] (0 : Sphere → V) ∧
              metricDelta ρ G (fun j => (a j).val) =ᵐ[μ] (0 : E4 → V) ∧
              (∀ i, ((fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
                ((fun x : E4 => a₁₂ i x) =ᵐ[μ] fun x => (a i).val.1 x)) ∧
              ‖a₄‖ < δ ∧
              ‖(fun j => (I (a j)).val)‖ + ‖a₄‖ ≤
                C * Real.sqrt (originalBallCurvatureEnergy g ρ A 1).toReal ∧
              ∀ᵐ x ∂μ,
                let F := curvatureRow (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x)
                (∀ i j, F i j = actualAd (U x) (originalCurvature A i j x)) ∧
                metricTwoSquare (g x)⁻¹ F = metricTwoSquare (g x)⁻¹ (fun i j => originalCurvature A i j x)


set_option Elab.async false
set_option maxRecDepth 8192

open OriginalUnitBallGaugeResidualHasItsActualSignedRows
  (Value TraceJet SameTraceGraph derivative the_same_metric_dilation_has_its_operator_continuous_signed_residual)
open OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues (ResidualRows)
open OriginalDilationCurvatureHasItsActualCriticalSlots
  (Radius radiusZero Curvature readsCurvature originalMeasureAt physicalSizeAt)
open OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed
  (DilationWitness branchRadii the_same_small_energy_coulomb_branch_is_closed_and_contains_zero)
open OriginalBallMetricChoicesShareTheirActualFirstRows (normalFromGram)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (dilatedConnection weightedBallVolume curvatureSize)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (bracket the_same_actual_gauge_jet_has_its_conjugate_curvature)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
  (the_same_actual_second_weak_graph_is_closed_and_complete)
open private inverse_entries_continuous_on_closed_ball curvature_size_with_original_weight
  two_norm_sq_on_same_measure from
  KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots
open private metricTwoSquare_conjugate from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev PhysicalSecondJet := OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.Jet V
private abbrev radiusOne : Radius := ⟨1, by norm_num⟩

private theorem connection_at_one (A : Fin 4 → E4 → V) :
    dilatedConnection (1 : ℝ) A = A := by
  funext i x
  simp [dilatedConnection]

private theorem one_from_open_closed {s : Set Radius}
    (hOpen : IsOpen s) (hClosed : IsClosed s) (hZero : radiusZero ∈ s) : radiusOne ∈ s := by
  let _ : PreconnectedSpace Radius :=
    Subtype.preconnectedSpace (isPreconnected_Icc : IsPreconnected (Icc (0 : ℝ) 1))
  rw [IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨radiusZero, hZero⟩]
  exact mem_univ _

private theorem absorption_at_same_cutoff {L η : ℝ} (hL : 0 < L)
    (hη : η ≤ 1 / (4 * L)) : L * (η + η) ≤ 1 / 2 := by
  have h := (le_div_iff₀ (mul_pos (by norm_num) hL)).mp hη
  nlinarith only [h]

private theorem density_lower_before_connection (ρ : E4 → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hPos : ∀ x ∈ ClosedBall, 0 < ρ x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ ClosedBall, m ≤ ρ x := by
  have hK : IsCompact ClosedBall := isCompact_closedBall _ _
  have hKne : ClosedBall.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨x, hx, hLower⟩ := hK.exists_isMinOn hKne hρ.continuous.continuousOn
  exact ⟨ρ x, hPos x hx, fun y hy => hLower hy⟩

private theorem unit_substitution {P : Type} (f : E4 → P) :
    (fun x : E4 => f ((radiusOne : ℝ) • x)) = f := by
  funext x
  exact congrArg f (one_smul ℝ x)

private theorem original_measure_at_one (ρ : E4 → ℝ) :
    originalMeasureAt ρ radiusOne = weightedBallVolume ρ 1 := by
  unfold originalMeasureAt
  rw [unit_substitution]

private theorem physical_size_at_one (g : MetricField) (A : Fin 4 → E4 → V) :
    physicalSizeAt g A radiusOne = curvatureSize g A := by
  funext x
  unfold physicalSizeAt
  rw [unit_substitution, connection_at_one]

private theorem same_actual_energy_bounds_curvature_at_one
    (g : MetricField) (ρ : E4 → ℝ) (A : Fin 4 → E4 → V)
    (hρ : ContDiff ℝ ∞ ρ) (m : ℝ) (hm : 0 < m) (hMin : ∀ x ∈ ClosedBall, m ≤ ρ x)
    (hInv : ContinuousOn (fun x => (g x)⁻¹) ClosedBall)
    (hNear : ∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ))
    (F : Curvature 2) (hF : readsCurvature A radiusOne F) :
    ‖F‖ ≤ 2 * m⁻¹ ^ (1 / 2 : ℝ) * Real.sqrt (originalBallCurvatureEnergy g ρ A 1).toReal := by
  obtain ⟨s, hRead, hBound⟩ :=
    curvature_size_with_original_weight (p := 2) (Or.inl rfl) A g ρ hρ m hm hMin hInv hNear
      radiusOne F hF
  have hNormSq : ENNReal.ofReal (‖s‖ ^ 2) = originalBallCurvatureEnergy g ρ A 1 := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal (physicalSizeAt g A radiusOne x ^ 2) ∂(originalMeasureAt ρ radiusOne) :=
        two_norm_sq_on_same_measure s hRead
      _ = _ := by rw [physical_size_at_one, original_measure_at_one]; rfl
  have hNorm : Real.sqrt (originalBallCurvatureEnergy g ρ A 1).toReal = ‖s‖ := by
    rw [← hNormSq, ENNReal.toReal_ofReal (sq_nonneg ‖s‖), Real.sqrt_sq (norm_nonneg s)]
  simpa only [hNorm, ENNReal.toReal_ofNat, one_div] using hBound

private theorem same_physical_rows_give_original_curvature (g : MetricField)
    (A : Fin 4 → E4 → V) (U : E4 → SU2) (v : GaugeJet)
    {X : Submodule ℝ (Jet 3)} (a : Fin 4 → X)
    (h : ∀ᵐ x ∂μ, actualGaugeRows (U x) (fun i => A i x)
      (fun k i => direction (A i) k x) (fun i => v.2.1 i x) (fun k i => v.2.2 i k x)
      (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x)) :
    ∀ᵐ x ∂μ,
      let F := curvatureRow (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x)
      (∀ i j, F i j = actualAd (U x) (originalCurvature A i j x)) ∧
      metricTwoSquare (g x)⁻¹ F = metricTwoSquare (g x)⁻¹ (fun i j => originalCurvature A i j x) := by
  filter_upwards [h] with x hx
  have hCov := the_same_actual_gauge_jet_has_its_conjugate_curvature (U x)
    (fun i => A i x) (fun k i => direction (A i) k x)
    (fun i => v.2.1 i x) (fun k i => v.2.2 i k x)
    (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x) hx
  have hPair : curvatureRow (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x) =
      fun i j => actualAd (U x) (originalCurvature A i j x) :=
    funext fun i => funext (hCov i)
  refine ⟨hCov, ?_⟩
  exact (congrArg (metricTwoSquare (g x)⁻¹) hPair).trans
    (metricTwoSquare_conjugate (U x) (g x)⁻¹ (fun i j => originalCurvature A i j x))

private abbrev MeanZero {W : Submodule ℝ PhysicalSecondJet} (avg : W →L[ℝ] V) :=
  LinearMap.ker avg.toLinearMap

private abbrev Compatible {Tr : Submodule ℝ TraceJet} (defect : (Value × Tr) →L[ℝ] V) :=
  LinearMap.ker defect.toLinearMap

private def InverseRows {W : Submodule ℝ PhysicalSecondJet} {Tr : Submodule ℝ TraceJet}
    {X : Submodule ℝ (Jet 3)} (avg : W →L[ℝ] V) (defect : (Value × Tr) →L[ℝ] V)
    (tr : BoundaryTrace 3 X) (grad : MeanZero avg →L[ℝ] (Fin 4 → X))
    (G : MetricField) (a : Fin 4 → X) : Prop :=
  ∃ (c : Fin 4 → Lp V 4 μ) (L : MeanZero avg →L[ℝ] Compatible defect)
    (K : Compatible defect →L[ℝ] MeanZero avg),
    (∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x) ∧
    L.comp K = ContinuousLinearMap.id ℝ (Compatible defect) ∧
    K.comp L = ContinuousLinearMap.id ℝ (MeanZero avg) ∧
    ∀ w : MeanZero avg,
      ((fun x : E4 => (L w).val.1 x) =ᵐ[μ] fun x =>
        (∑ i : Fin 4, ∑ j : Fin 4,
          (derivative (fun y : E4 => G y i j) i x • w.val.val.2.1 j x +
            G x i j • w.val.val.2.2 j i x)) +
          ∑ i : Fin 4, bracket (c i x) (w.val.val.2.1 i x)) ∧
      ((fun θ : Sphere => (L w).val.2.val.1 θ) =ᵐ[σ] fun θ =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((θ : E4) i * G (θ : E4) i j) • tr (grad w j) θ))

private structure NeumannInputs (X : Submodule ℝ (Jet 3)) (tr : BoundaryTrace 3 X) where
  W : Submodule ℝ PhysicalSecondJet
  Tr : Submodule ℝ TraceJet
  avg : W →L[ℝ] V
  defect : (Value × Tr) →L[ℝ] V
  grad : MeanZero avg →L[ℝ] (Fin 4 → X)
  weakRows : (W : Set PhysicalSecondJet) = {a | weakJet a}
  traceRows : SameTraceGraph Tr
  completeTrace : CompleteSpace Tr
  completeZero : CompleteSpace (MeanZero avg)
  avgRead : ∀ w : W, avg w = (μ Set.univ).toReal⁻¹ • (∫ x : E4, w.val.1 x ∂μ)
  defectRead : ∀ y : Value × Tr, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ θ : Sphere, y.2.val.1 θ ∂σ)
  gradRead : ∀ (w : MeanZero avg) i, (grad w i).val = (w.val.val.2.1 i, w.val.val.2.2 i)
  κ : ℝ
  ε : ℝ
  κ_pos : 0 < κ
  ε_pos : 0 < ε
  inverse :
    ∀ (g G : MetricField) (ρ : E4 → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → ContDiff ℝ ∞ ρ →
      (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
      (∀ x ∈ ClosedBall,
        (g x).PosDef ∧ ρ x = Real.sqrt (g x).det ∧ 0 < ρ x ∧ G x = ρ x • (g x)⁻¹) →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ κ) →
      (∀ x ∈ ClosedBall, ∀ i j k : Fin 4, |derivative (fun z => G z i j) k x| ≤ κ) →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        let gᵣ : MetricField := fun x => g (r • x)
        let Gᵣ : MetricField := fun x => G (r • x)
        let ρᵣ : E4 → ℝ := fun x => ρ (r • x)
        ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
          (∀ j, (fun x : E4 => a₄ j x) =ᵐ[μ] fun x => (a j).val.1 x) →
          ‖a₄‖ < ε →
          metricDelta ρᵣ Gᵣ (fun j => (a j).val) =ᵐ[μ] (0 : E4 → V) →
          traceNormal tr (normalFromGram gᵣ) a =ᵐ[σ] (0 : Sphere → V) →
          InverseRows avg defect tr grad Gᵣ a

private theorem inverse_for_same_witness
    {Γ : Type u} (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    {X : Submodule ℝ (Jet 3)} {tr : BoundaryTrace 3 X} (N : NeumannInputs X tr)
    (Y : Submodule ℝ GaugeJet) (R : ℝ → (Fin 4 → X) →L[ℝ] Compatible N.defect)
    (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef)
    (hCoeff : physicalCoefficientRows g ρ G n)
    (hNear : ∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ N.κ)
    (hDeriv : ∀ x ∈ ClosedBall, ∀ i j k : Fin 4, |derivative (fun y => G y i j) k x| ≤ N.κ)
    (A : Fin 4 → E4 → V) (δ : ℝ) (hCut : δ ≤ N.ε)
    (t : Radius) (b : DilationWitness rot τ Y R A δ t)
    (hNormal : traceNormal tr (normalFromGram (fun x => g ((t : ℝ) • x))) b.physical =ᵐ[σ]
      (0 : Sphere → V))
    (hDelta : metricDelta (fun x => ρ ((t : ℝ) • x)) (fun x => G ((t : ℝ) • x))
      (fun j => (b.physical j).val) =ᵐ[μ] (0 : E4 → V))
    (hSmall : ‖b.critical‖ < δ) :
    InverseRows N.avg N.defect tr N.grad (fun x => G ((t : ℝ) • x)) b.physical := by
  have hGeom (x : E4) (hx : x ∈ ClosedBall) :
      (g x).PosDef ∧ ρ x = Real.sqrt (g x).det ∧ 0 < ρ x ∧ G x = ρ x • (g x)⁻¹ := by
    obtain ⟨hρ, hDet, hG⟩ := hCoeff.2.2.1 x hx
    exact ⟨hPos x hx, hDet, hρ, hG⟩
  exact N.inverse g G ρ hg hCoeff.1 hCoeff.2.1 hGeom hNear hDeriv t t.property.1 t.property.2
    b.physical b.critical b.criticalRead (hSmall.trans_le hCut) hDelta hNormal

open OriginalWholeDilationHasItsActualUniformNeumannInverse
  (the_same_whole_dilation_has_its_actual_uniform_neumann_inverse)

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem actual_neumann_inputs
    (X : Submodule ℝ (Jet 3)) (tr : BoundaryTrace 3 X) (hX : actualTraceGraph X tr) :
    Nonempty (NeumannInputs X tr) := by
  have supplied := the_same_whole_dilation_has_its_actual_uniform_neumann_inverse X tr hX
  refine Exists.elim supplied (fun W hStructure => ?_)
  refine Exists.elim hStructure (fun Tr hCarrier => ?_)
  let W' : Submodule ℝ PhysicalSecondJet := W
  have hW : (W' : Set PhysicalSecondJet) = {a | weakJet a} := hCarrier.1
  have hTr : SameTraceGraph Tr := hCarrier.2.1
  have hCTr := hCarrier.2.2.2.2.2.1
  have hMaps := hCarrier.2.2.2.2.2.2
  clear hCarrier hStructure supplied
  refine Exists.elim hMaps (fun avg hDefectData => ?_)
  refine Exists.elim hDefectData (fun defect hCompatible => ?_)
  have hAvg := hCompatible.1
  have hDef := hCompatible.2.1
  have hCW₀ := hCompatible.2.2.2.1
  have hGradData := hCompatible.2.2.2.2.2.2
  clear hCompatible hDefectData hMaps
  refine Exists.elim hGradData (fun grad hMetricData => ?_)
  have hGrad := hMetricData.1
  refine Exists.elim hMetricData.2 (fun κ hεData => ?_)
  refine Exists.elim hεData (fun ε hCData => ?_)
  refine Exists.elim hCData (fun Cinv hUniform => ?_)
  have hκ := hUniform.1
  have hε := hUniform.2.1
  have hCall := hUniform.2.2.2
  refine ⟨{ W := W', Tr := Tr, avg := avg, defect := defect, grad := grad,
            weakRows := hW, traceRows := hTr, completeTrace := hCTr, completeZero := hCW₀,
            avgRead := hAvg, defectRead := hDef, gradRead := hGrad, κ := κ, ε := ε,
            κ_pos := hκ, ε_pos := hε, inverse := ?_ }⟩
  intro g G ρ hg hρ hG hPos hNear hDeriv r hr hr'
  dsimp only
  intro a a₄ hRead hSmall hDelta hNormal
  have h := hCall g G ρ hg hρ hG hPos hNear hDeriv r hr hr' a a₄ hRead hSmall hDelta hNormal
  refine Exists.elim h (fun c hL => ?_)
  refine Exists.elim hL (fun L hK => ?_)
  refine Exists.elim hK (fun K hRows => ?_)
  exact ⟨c, L, K, hRows.1, hRows.2.1, hRows.2.2.1, hRows.2.2.2.2⟩

private def WitnessEstimates {Γ : Type u} (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    {X₂ : Submodule ℝ (Jet 2)} {X : Submodule ℝ (Jet 3)} (tr : BoundaryTrace 3 X)
    (I : X →L[ℝ] X₂) (Y : Submodule ℝ GaugeJet) {Tr : Submodule ℝ TraceJet}
    {defect : (Value × Tr) →L[ℝ] V} (R : ℝ → (Fin 4 → X) →L[ℝ] Compatible defect)
    (g G : MetricField) (ρ : E4 → ℝ) (A : Fin 4 → E4 → V) (δ C₄ N : ℝ)
    (F₂ : Radius → Curvature 2) (F₃ : Radius → Curvature 3) : Prop :=
  ∀ (t : Radius), readsCurvature A t (F₂ t) ∧ readsCurvature A t (F₃ t) ∧
    ∀ b : DilationWitness rot τ Y R A δ t,
      let gₜ : MetricField := fun x => g ((t : ℝ) • x)
      let Gₜ : MetricField := fun x => G ((t : ℝ) • x)
      let ρₜ : E4 → ℝ := fun x => ρ ((t : ℝ) • x)
      (traceNormal tr (normalFromGram gₜ) b.physical =ᵐ[σ] (0 : Sphere → V)) ∧
      (metricDelta ρₜ Gₜ (fun j => (b.physical j).val) =ᵐ[μ] (0 : E4 → V)) ∧
      ‖b.critical‖ < δ ∧
      ‖(fun j => (I (b.physical j)).val)‖ + ‖b.critical‖ ≤ (96 * (1 + C₄) ^ 2) * ‖F₂ t‖ ∧
      ∃ a₁₂ : Fin 4 → Lp V 12 μ,
        (∀ j, (fun x : E4 => a₁₂ j x) =ᵐ[μ] fun x => (b.physical j).val.1 x) ∧
        ‖b.physical‖ + ‖a₁₂‖ ≤ N

private def UnitGaugeRows {Γ : Type u} (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    {X₂ : Submodule ℝ (Jet 2)} {X : Submodule ℝ (Jet 3)}
    (tr₂ : BoundaryTrace 2 X₂) (tr : BoundaryTrace 3 X) (I : X →L[ℝ] X₂)
    (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (A : Fin 4 → E4 → V) (δ C : ℝ) : Prop :=
  ∃ (v : GaugeJet) (U : E4 → SU2) (a : Fin 4 → X)
    (a₄ : Fin 4 → Lp V 4 μ) (a₁₂ : Fin 4 → Lp V 12 μ),
    weakJet v ∧ Measurable U ∧
    ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
    (∀ γ, (fun x : E4 => U (rot γ x)) =ᵐ[μ] fun x => τ γ * U x * (τ γ)⁻¹) ∧
    (∀ᵐ x ∂μ, actualGaugeRows (U x) (fun i => A i x)
      (fun k i => direction (A i) k x) (fun i => v.2.1 i x) (fun k i => v.2.2 i k x)
      (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x)) ∧
    traceNormal tr n a =ᵐ[σ] (0 : Sphere → V) ∧
    traceNormal tr₂ n (fun j => I (a j)) =ᵐ[σ] (0 : Sphere → V) ∧
    metricDelta ρ G (fun j => (a j).val) =ᵐ[μ] (0 : E4 → V) ∧
    (∀ i, ((fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
      ((fun x : E4 => a₁₂ i x) =ᵐ[μ] fun x => (a i).val.1 x)) ∧
    ‖a₄‖ < δ ∧
    ‖(fun j => (I (a j)).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (originalBallCurvatureEnergy g ρ A 1).toReal ∧
    ∀ᵐ x ∂μ,
      let F := curvatureRow (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x)
      (∀ i j, F i j = actualAd (U x) (originalCurvature A i j x)) ∧
      metricTwoSquare (g x)⁻¹ F = metricTwoSquare (g x)⁻¹ (fun i j => originalCurvature A i j x)

private def energyMultiple (C₄ m : ℝ) : ℝ :=
  (96 * (1 + C₄) ^ 2) * (2 * m⁻¹ ^ (1 / 2 : ℝ))

private theorem unit_rows_from_same_dilation_witness {Γ : Type u}
    (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    {X₂ : Submodule ℝ (Jet 2)} {X : Submodule ℝ (Jet 3)}
    (tr₂ : BoundaryTrace 2 X₂) (tr : BoundaryTrace 3 X) (I : X →L[ℝ] X₂)
    (hTrace : sameTraceRead tr₂ tr I) (Y : Submodule ℝ GaugeJet)
    (hY : (Y : Set GaugeJet) = {a | weakJet a}) {Tr : Submodule ℝ TraceJet}
    {defect : (Value × Tr) →L[ℝ] V} (R : ℝ → (Fin 4 → X) →L[ℝ] Compatible defect)
    (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (hCoeff : physicalCoefficientRows g ρ G n)
    (m : ℝ) (hm : 0 < m) (hMin : ∀ x ∈ ClosedBall, m ≤ ρ x)
    (hInv : ContinuousOn (fun x => (g x)⁻¹) ClosedBall)
    (hNear : ∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ))
    (A : Fin 4 → E4 → V) (δ C₄ N : ℝ) (F₂ : Radius → Curvature 2) (F₃ : Radius → Curvature 3)
    (hRows : WitnessEstimates rot τ tr I Y R g G ρ A δ C₄ N F₂ F₃)
    (b : DilationWitness rot τ Y R A δ radiusOne) :
    UnitGaugeRows rot τ tr₂ tr I g G ρ n A δ (energyMultiple C₄ m) := by
  obtain ⟨hNormal, hDelta, hSmall, hBound, a₁₂, hRep₁₂, _⟩ := (hRows radiusOne).2.2 b
  have hGaugeRows : ∀ᵐ x ∂μ, actualGaugeRows (b.gauge x) (fun i => A i x)
      (fun k i => direction (A i) k x)
      (fun i => b.gaugeJet.val.2.1 i x) (fun k i => b.gaugeJet.val.2.2 i k x)
      (fun i => (b.physical i).val.1 x) (fun k i => (b.physical i).val.2 k x) := by
    simpa only [connection_at_one] using b.physicalRead
  have hn : n = normalFromGram g := funext hCoeff.2.2.2
  have hNormal₃ : traceNormal tr n b.physical =ᵐ[σ] (0 : Sphere → V) := by
    rw [hn]
    simpa only [radiusOne, Subtype.coe_mk, one_smul] using hNormal
  have hNormal₂ : traceNormal tr₂ n (fun j => I (b.physical j)) =ᵐ[σ] (0 : Sphere → V) :=
    (hTrace.2.2.2 b.physical n).trans hNormal₃
  have hDeltaOne : metricDelta ρ G (fun j => (b.physical j).val) =ᵐ[μ] (0 : E4 → V) := by
    simpa only [radiusOne, Subtype.coe_mk, one_smul] using hDelta
  have hWeak : weakJet b.gaugeJet.val := by
    have hw := b.gaugeJet.property
    change b.gaugeJet.val ∈ (Y : Set GaugeJet) at hw
    rwa [hY] at hw
  have hF₂ := same_actual_energy_bounds_curvature_at_one g ρ A hCoeff.1 m hm hMin hInv hNear
    (F₂ radiusOne) (hRows radiusOne).1
  have hNorm : ‖(fun j => (I (b.physical j)).val)‖ + ‖b.critical‖ ≤
      energyMultiple C₄ m * Real.sqrt (originalBallCurvatureEnergy g ρ A 1).toReal := by
    rw [energyMultiple, mul_assoc]
    exact hBound.trans (mul_le_mul_of_nonneg_left hF₂ (by positivity))
  exact ⟨b.gaugeJet.val, b.gauge, b.physical, b.critical, a₁₂, hWeak, b.gaugeMeasurable,
    b.gaugeRead, b.deckRead, hGaugeRows, hNormal₃, hNormal₂, hDeltaOne,
    fun i => ⟨b.criticalRead i, hRep₁₂ i⟩, hSmall, hNorm,
    same_physical_rows_give_original_curvature g A b.gauge b.gaugeJet.val b.physical hGaugeRows⟩

set_option maxHeartbeats 5000000 in
private theorem branch_open_with_same_inverse (hOpen : OriginalSmallEnergyCoulombDilationBranchIsActuallyOpen.ExpectedActualSmallEnergyCoulombBranchIsOpen.{u})
    (Γ : Type u) [Finite Γ] (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    {X₂ : Submodule ℝ (Jet 2)} (X : Submodule ℝ (Jet 3)) (tr : BoundaryTrace 3 X)
    (I : X →L[ℝ] X₂) (hX : actualTraceGraph X tr) (inv : NeumannInputs X tr)
    (Y : Submodule ℝ GaugeJet) [CompleteSpace Y]
    (hY : (Y : Set GaugeJet) = {a | weakJet a})
    (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef)
    (hCoeff : physicalCoefficientRows g ρ G n)
    (hNear : ∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ inv.κ)
    (hDeriv : ∀ x ∈ ClosedBall, ∀ i j k : Fin 4, |derivative (fun y => G y i j) k x| ≤ inv.κ)
    (R : ℝ → (Fin 4 → X) →L[ℝ] Compatible inv.defect)
    (hR : ResidualRows X tr inv.Tr inv.defect G R)
    (hCont : ∀ r ∈ Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∃ ζ > (0 : ℝ),
      ∀ s ∈ Icc (0 : ℝ) 1, |s - r| < ζ → ∀ a : Fin 4 → X, ‖R s a - R r a‖ ≤ ε * ‖a‖)
    (hDeck : ∀ (γ : Γ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
      G (rot γ x) i j = ∑ a : Fin 4, ∑ b : Fin 4,
        rotationEntry (rot γ) i a * G x a b * rotationEntry (rot γ) j b)
    (A : Fin 4 → E4 → V) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hDeckA : ∀ (γ : Γ) x, x ∈ ClosedBall → ∀ i : Fin 4,
      A i x = ∑ j : Fin 4, rotationEntry (rot γ) j i • actualAd (τ γ)⁻¹ (A j (rot γ x)))
    (δ C₄ N : ℝ) (hδ : 0 < δ) (hCut : δ ≤ inv.ε)
    (F₂ : Radius → Curvature 2) (F₃ : Radius → Curvature 3)
    (hWitness : WitnessEstimates rot τ tr I Y R g G ρ A δ C₄ N F₂ F₃) :
    IsOpen (branchRadii rot τ Y R A δ) := by
  let _ : CompleteSpace inv.Tr := inv.completeTrace
  let _ : CompleteSpace (MeanZero inv.avg) := inv.completeZero
  have hStrict (t : Radius) (b : DilationWitness rot τ Y R A δ t) : ‖b.critical‖ < δ :=
    ((hWitness t).2.2 b).2.2.1
  have hInverse (t : Radius) (b : DilationWitness rot τ Y R A δ t) :
      InverseRows inv.avg inv.defect tr inv.grad (fun x => G ((t : ℝ) • x)) b.physical := by
    have h := (hWitness t).2.2 b
    exact inverse_for_same_witness rot τ inv Y R g G ρ n hg hPos hCoeff
      hNear hDeriv A δ hCut t b h.1 h.2.1 (hStrict t b)
  exact hOpen Γ rot τ X tr inv.W inv.avg Y hX inv.weakRows hY inv.avgRead inv.grad
    inv.gradRead inv.Tr inv.defect G R inv.traceRows inv.defectRead hCoeff.2.1 hR hCont hDeck
    A hA hDeckA δ hδ hStrict hInverse

set_option maxHeartbeats 14000000 in
private theorem assemble_from_actual_branches
    (hOpen : OriginalSmallEnergyCoulombDilationBranchIsActuallyOpen.ExpectedActualSmallEnergyCoulombBranchIsOpen.{u})
    (getInverse : ∀ (X : Submodule ℝ (Jet 3)) (tr : BoundaryTrace 3 X),
      actualTraceGraph X tr → Nonempty (NeumannInputs X tr)) :
    ExpectedActualSmallEnergyCoulombDilationReturnsItsUnitGauge.{u} := by
  let provider := the_same_small_energy_coulomb_branch_is_closed_and_contains_zero.{u}
  refine Exists.elim provider (fun X₂ hTrace₂ => ?_)
  refine Exists.elim hTrace₂ (fun tr₂ hX₃ => ?_)
  refine Exists.elim hX₃ (fun X hTrace₃ => ?_)
  refine Exists.elim hTrace₃ (fun tr hInclusion => ?_)
  refine Exists.elim hInclusion (fun I hConstants => ?_)
  refine Exists.elim hConstants (fun A₂ hA₃Data => ?_)
  refine Exists.elim hA₃Data (fun A₃ hC₃Data => ?_)
  refine Exists.elim hC₃Data (fun C₃ hC₄Data => ?_)
  refine Exists.elim hC₄Data (fun C₄ hC₁₂Data => ?_)
  refine Exists.elim hC₁₂Data (fun C₁₂ hCut => ?_)
  refine Exists.elim hCut (fun cut h => ?_)
  have hGraph₂ := h.1
  have hGraph := h.2.1
  have hClosed₂ := h.2.2.1
  have hClosed := h.2.2.2.1
  have hComplete₂ := h.2.2.2.2.1
  have hComplete := h.2.2.2.2.2.1
  have hTrace := h.2.2.2.2.2.2.1
  have hA₂ := h.2.2.2.2.2.2.2.1
  have hA₃ := h.2.2.2.2.2.2.2.2.1
  have hC₃ := h.2.2.2.2.2.2.2.2.2.1
  have hC₄ := h.2.2.2.2.2.2.2.2.2.2.1
  have hCutPos := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCloseAt := h.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨inv⟩ := getInverse X tr hGraph
  obtain ⟨Y, hY, _, hCompleteY, _, _, _⟩ := the_same_actual_second_weak_graph_is_closed_and_complete Matrix2
  let _ : CompleteSpace Y := hCompleteY
  let _ : CompleteSpace inv.Tr := inv.completeTrace
  let B₂ : ℝ := 49 * A₂
  let B₃ : ℝ := (1 + 3 * C₃) * A₃
  have hB₂ : 0 < B₂ := by dsimp only [B₂]; positivity
  have hB₃ : 0 < B₃ := by dsimp only [B₃]; positivity
  let η : ℝ := min inv.κ (min (1 / (4 * B₂)) (1 / (4 * B₃)))
  have hη : 0 < η :=
    lt_min inv.κ_pos (lt_min (div_pos one_pos (mul_pos (by norm_num) hB₂))
      (div_pos one_pos (mul_pos (by norm_num) hB₃)))
  let δ : ℝ := min cut inv.ε
  have hδ : 0 < δ := lt_min hCutPos inv.ε_pos
  have hSmall₂ : B₂ * (η + η) ≤ 1 / 2 :=
    absorption_at_same_cutoff hB₂ ((min_le_right _ _).trans (min_le_left _ _))
  have hSmall₃ : B₃ * (η + η) ≤ 1 / 2 :=
    absorption_at_same_cutoff hB₃ ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨X₂, tr₂, X, tr, I, η, δ, hGraph₂, hGraph, hClosed₂, hClosed, hComplete₂, hComplete,
    hTrace, hη, hδ, ?_⟩
  intro g G ρ n hg hPos hCoeff hNearInv hNear hDeriv
  obtain ⟨m, hm, hMin⟩ := density_lower_before_connection ρ hCoeff.1 (fun x hx => (hCoeff.2.2.1 x hx).1)
  have hInv := inverse_entries_continuous_on_closed_ball g hg hPos
  obtain ⟨R, hContinuousR, hRowsR⟩ :=
    the_same_metric_dilation_has_its_operator_continuous_signed_residual X tr inv.Tr inv.defect
      hGraph inv.traceRows inv.defectRead G hCoeff.2.1
  have hR : ResidualRows X tr inv.Tr inv.defect G R := hRowsR
  obtain ⟨ε, hε, hClosedEnergy⟩ :=
    hCloseAt inv.Tr inv.defect g G ρ n R η η inv.traceRows hCoeff hR hg hPos hNearInv hη.le hη.le
      hSmall₂ hSmall₃ hNear hDeriv δ hδ (min_le_left _ _)
  refine ⟨ε, energyMultiple C₄ m, hε, ?_, ?_⟩
  · unfold energyMultiple
    positivity
  intro Γ _ rot τ hDeck A hA hDeckA hEnergy
  obtain ⟨F₂, F₃, N, _, _, _, hClosedRadii, hStart, hWitness⟩ :=
    hClosedEnergy A hA hEnergy Γ rot τ Y hY
  have hNearκ (x : E4) (hx : x ∈ ClosedBall) (i j : Fin 4) :
      |(G x - 1) i j| ≤ inv.κ := (hNear x hx i j).trans (min_le_left _ _)
  have hDerivκ (x : E4) (hx : x ∈ ClosedBall) (i j k : Fin 4) :
      |derivative (fun y => G y i j) k x| ≤ inv.κ := (hDeriv x hx i j k).trans (min_le_left _ _)
  have hOpenRadii := branch_open_with_same_inverse hOpen Γ rot τ X tr I hGraph inv Y hY
    g G ρ n hg hPos hCoeff hNearκ hDerivκ R hR hContinuousR hDeck A hA hDeckA
    δ C₄ N hδ (min_le_right _ _) F₂ F₃ hWitness
  have hUnit := one_from_open_closed hOpenRadii hClosedRadii hStart
  change Nonempty (DilationWitness rot τ Y R A δ radiusOne) at hUnit
  obtain ⟨b⟩ := hUnit
  exact unit_rows_from_same_dilation_witness rot τ tr₂ tr I hTrace Y hY R
    g G ρ n hCoeff m hm hMin hInv hNearInv A δ C₄ N F₂ F₃ hWitness b

theorem the_same_small_energy_coulomb_dilation_returns_its_actual_unit_gauge :
    ExpectedActualSmallEnergyCoulombDilationReturnsItsUnitGauge.{u} :=
  assemble_from_actual_branches
    OriginalSmallEnergyCoulombDilationBranchIsActuallyOpen.the_same_small_energy_coulomb_dilation_branch_is_actually_open.{u} actual_neumann_inputs

#print axioms the_same_small_energy_coulomb_dilation_returns_its_actual_unit_gauge

end KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationReturnsItsActualUnitGauge
