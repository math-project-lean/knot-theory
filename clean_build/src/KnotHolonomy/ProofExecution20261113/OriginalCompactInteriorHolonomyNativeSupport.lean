import Lean
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.Dots.Development.HolonomyPerturbation.CurveGauge
import KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue
import KnotHolonomy.Dots.Development.HolonomyPerturbation.CurveHolonomy
import KnotHolonomy.Dots.Development.HolonomyPerturbation.SmoothVariation
import KnotHolonomy.ProofExecution20261113.OriginalSmoothMatrixTransportHasItsActualParametricTimePath

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

section B2853OwnedNativeBlock1

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113 PhysicalTangentMetric PhysicalTangent
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
open scoped _root_.Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 4096
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.B2853ActualPhysicalSelfDualAtom
open Bundle Manifold
open scoped Manifold Bundle

universe u
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private positiveMetricBasis double_pair_sum from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private actual_hodge_at_smul from
  KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω : ℝ}

private theorem actualHodgeAt_smulRight
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    letI := G.ambientCharts
    ∀ (c : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (j : F),
      ASDGeometry.hodgeAt G g q (c.smulRight j) =
        (ASDGeometry.hodgeAt G g q c).smulRight j := by
  letI := G.ambientCharts
  intro c j
  have hRaised (i k : Fin 4) :
      ASDGeometry.raisedCoefficient G g q (c.smulRight j) i k =
        ASDGeometry.raisedCoefficient G g q c i k • j := by
    simp only [ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.smulRight_apply,
      Finset.sum_smul, smul_smul, smul_eq_mul]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ASDGeometry.hodgeAt, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smulRight_apply, hRaised, Finset.sum_smul, smul_smul, smul_eq_mul]

abbrev Base (S : ASDSetup.Raw.{u} d ν ω) := ASDGeometry.Complement S.completion

def localBodyAtom (S : ASDSetup.Raw.{u} d ν ω) (ζ : Base S → ℝ)
    (η : ASDGeometry.TwoForm S.completion) (j : ASDAdjoint.Section S.bundle) :
    ASDClosedGraph.TwoForm S.bundle := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact fun q => ζ q • (η q).smulRight (j q)

theorem actualInChartAtom_zero (S : ASDSetup.Raw.{u} d ν ω) (ζ : Base S → ℝ)
    (η : ASDGeometry.TwoForm S.completion) (j : ASDAdjoint.Section S.bundle)
    (q : Base S) (hz : ζ q = 0) :
    localBodyAtom S ζ η j q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply ContinuousAlternatingMap.ext
  intro v
  simp [localBodyAtom,hz,ContinuousAlternatingMap.smul_apply]

set_option synthInstance.maxHeartbeats 500000 in
theorem actualInChartAtom_selfDual (S : ASDSetup.Raw.{u} d ν ω)
    (ζ : Base S → ℝ) (η : ASDGeometry.TwoForm S.completion)
    (j : ASDAdjoint.Section S.bundle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (η q) = η q) →
    ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (localBodyAtom S ζ η j) =
      localBodyAtom S ζ η j := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hη
  funext q
  change (1 / 2 : ℝ) •
    (ζ q • (η q).smulRight (j q) +
      ASDGeometry.hodgeAt S.completion S.metricData.metric q (ζ q • (η q).smulRight (j q))) =
      ζ q • (η q).smulRight (j q)
  rw [actual_hodge_at_smul S q (ζ q) (fun p => (η p).smulRight (j p)),
    actualHodgeAt_smulRight, hη]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.add_apply]
  rw [← two_smul ℝ,smul_smul]
  norm_num

/-- The actual old ordered physical read has the exact factor two for an
alternating tensor. The scalar row and the original adjoint fiber use the
same physical metric and actual trace normalization. -/
theorem the_actual_native_atom_has_the_same_exact_half_square_in_its_physical_read
    (S : ASDSetup.Raw.{u} d ν ω)
    (ζ : Base S → ℝ) (η : ASDGeometry.TwoForm S.completion)
    (j : ASDAdjoint.Section S.bundle) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : ∀ q : Base S, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
    letI : ∀ q : Base S, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
    letI : ∀ q : Base S, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
    letI : ∀ q : Base S, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
    letI : ∀ q : Base S, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : Base S, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : Base S, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : Base S, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : Base S, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    ∀ q : Base S,
      let g := S.metricData.metric
      let b := (positiveMetricBasis G g q).val
      let v := fun i : Fin 4 => toNative g q (b i)
      ‖readOriginalFullCurvature S (localBodyAtom S ζ η j) q‖ ^ 2 / 2 =
        ((ζ q) ^ 2 * ∑ l : Fin 6,
          ‖η q ![v (ASDGeometry.pairFirst l), v (ASDGeometry.pairSecond l)]‖ ^ 2) * ‖j q‖ ^ 2 := by
  classical
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : Base S, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : Base S, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : Base S, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : Base S, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : Base S, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : Base S, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : Base S, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : Base S, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : Base S, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro q g b v
  let F := localBodyAtom S ζ η j
  have hRead : readOriginalFullCurvature S F q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (F q).toContinuousMultilinearMap :=
    unweighted_tensor_readout ASDDomains.coefficientBasis g
      (fun z => (F z).toContinuousMultilinearMap) q
  have hNorm : ‖readOriginalFullCurvature S F q‖ ^ 2 =
      2 * ∑ l : Fin 6, ‖F q ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)]‖ ^ 2 := by
    calc
      _ = ∑ a : Fin 2 → Fin 4, ‖F q (v ∘ a)‖ ^ 2 := by
        rw [hRead]
        exact CFCMetricReadout.originalTensorReadout_norm_sq ASDAdjoint.AdjointModel g q
          ASDDomains.coefficientBasis b (F q).toContinuousMultilinearMap
      _ = _ := double_pair_sum (F q) v
  change ‖readOriginalFullCurvature S F q‖ ^ 2 / 2 = _
  rw [hNorm]
  calc
    _ = ∑ l : Fin 6, ‖F q ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)]‖ ^ 2 := by ring
    _ = ∑ l : Fin 6, (ζ q)^2 *
        ‖η q ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)]‖^2 * ‖j q‖^2 := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [F,localBodyAtom,ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.smulRight_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- This is the exact old physical L² read of the compact smooth two-form.
The original selected-frame and metric/volume donors supply admission. -/
theorem actualCompactInteriorAtom_has_its_old_native_L2
    (S : ASDSetup.Raw.{u} d ν ω) (hG : S.GeometryConditions) (hF : ActualSourceFrameReads S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (Base S) := borel _
    ∀ (T : ASDClosedGraph.TwoForm S.bundle) (L : Set (Base S)),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (fun q => (T q).toContinuousMultilinearMap) →
      IsCompact L → (∀ q ∉ L, T q = 0) →
      MemLp (readOriginalFullCurvature S T) 2 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (Base S) := borel _
  intro T L hT hL hOff
  let B := fun q => (T q).toContinuousMultilinearMap
  have hZero (q : Base S) (hq : q ∉ L) : B q = 0 := by simp [B,hOff q hq]
  have h := OriginalASDMeasuredPRO002JetMeasurabilityAndDensity.actual_source_frames_admit_the_same_compact_smooth_jets
    S hF hG 2 0 B hT L hL hZero
  have hRead : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) B 0 =
      readOriginalFullCurvature S T := by
    funext q
    apply WithLp.ofLp_injective 2
    funext ix
    simp only [readOriginalFullCurvature, CovariantSobolev.weightedJet,
      CovariantWeakSobolev.weightedTensor, CovariantSobolev.jetAt,
      CovariantSobolev.iteratedCovariantJet, FiberBundle.extend_apply_self, B] <;> rfl
  rwa [hRead] at h




def ExpectedPhysicalB2853Zero : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω : ℝ},
∀ (S : ASDSetup.Raw.{u} d ν ω) (ζ : Base S → ℝ)
    (η : ASDGeometry.TwoForm S.completion) (j : ASDAdjoint.Section S.bundle)
    (q : Base S) (hz : ζ q = 0),
      localBodyAtom S ζ η j q = 0

def ExpectedPhysicalB2853Selfdual : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω : ℝ},
∀ (S : ASDSetup.Raw.{u} d ν ω)
    (ζ : Base S → ℝ) (η : ASDGeometry.TwoForm S.completion)
    (j : ASDAdjoint.Section S.bundle),
      letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (η q) = η q) →
    ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (localBodyAtom S ζ η j) =
      localBodyAtom S ζ η j

def ExpectedPhysicalB2853Halfnorm : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω : ℝ},
∀ (S : ASDSetup.Raw.{u} d ν ω)
    (ζ : Base S → ℝ) (η : ASDGeometry.TwoForm S.completion)
    (j : ASDAdjoint.Section S.bundle),
      let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : ∀ q : Base S, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
    letI : ∀ q : Base S, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
    letI : ∀ q : Base S, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
    letI : ∀ q : Base S, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
    letI : ∀ q : Base S, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : Base S, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : Base S, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : Base S, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : Base S, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    ∀ q : Base S,
      let g := S.metricData.metric
      let b := (positiveMetricBasis G g q).val
      let v := fun i : Fin 4 => toNative g q (b i)
      ‖readOriginalFullCurvature S (localBodyAtom S ζ η j) q‖ ^ 2 / 2 =
        ((ζ q) ^ 2 * ∑ l : Fin 6,
          ‖η q ![v (ASDGeometry.pairFirst l), v (ASDGeometry.pairSecond l)]‖ ^ 2) * ‖j q‖ ^ 2

def ExpectedPhysicalB2853NativeL2 : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω : ℝ},
∀ (S : ASDSetup.Raw.{u} d ν ω) (hG : S.GeometryConditions) (hF : ActualSourceFrameReads S),
      letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (Base S) := borel _
    ∀ (T : ASDClosedGraph.TwoForm S.bundle) (L : Set (Base S)),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (fun q => (T q).toContinuousMultilinearMap) →
      IsCompact L → (∀ q ∉ L, T q = 0) →
      MemLp (readOriginalFullCurvature S T) 2 S.measure

end KnotHolonomy.ProofExecution20261113.B2853ActualPhysicalSelfDualAtom

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.B2853PhysicalInteriorBudget

abbrev Coefficients := lp (fun _ : ℕ => ℝ) 1

def fixedDivisor (value : ℕ → ℝ≥0) (tame : ℕ → ℕ → ℝ≥0) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ (i + 1) * (1 + (value i : ℝ) +
     ((Finset.range (i + 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
       (fun j => (tame i j : ℝ))))

private theorem fixed_prefix_tame_nonneg (tame : ℕ → ℕ → ℝ≥0) (i : ℕ) :
    0 ≤ (Finset.range (i + 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
      (fun j => (tame i j : ℝ)) := by
  have h0 : (0 : ℕ) ∈ Finset.range (i + 1) := Finset.mem_range.mpr (by omega)
  exact (NNReal.coe_nonneg (tame i 0)).trans (Finset.le_sup' (fun j => (tame i j : ℝ)) h0)

private theorem fixedDivisor_pos (value : ℕ → ℝ≥0) (tame : ℕ → ℕ → ℝ≥0) (i : ℕ) :
    0 < fixedDivisor value tame i := by
  unfold fixedDivisor
  have hb := fixed_prefix_tame_nonneg tame i
  positivity

/-- A fixed analytic value slot is eventually in the original growing maxima.
The actual finite prefix is kept; no fixed coefficient is replaced. -/
theorem same_fixed_body_divisor_has_its_physical_value_budget
    (B : ℕ → ℝ) (value : ℕ → ℝ≥0) (tame : ℕ → ℕ → ℝ≥0) (j₀ : ℕ)
    (hB : ∀ i, 0 ≤ B i) (hSlot : ∀ i, B i ≤ (tame i j₀ : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ i, 0 < fixedDivisor value tame i) ∧
      ∀ i, B i / fixedDivisor value tame i ≤ C := by
  let c := fixedDivisor value tame
  let C := 1 + ∑ i ∈ Finset.range j₀, B i / c i
  have hpos (i : ℕ) : 0 < c i := fixedDivisor_pos value tame i
  have hdiv0 (i : ℕ) : 0 ≤ B i / c i := div_nonneg (hB i) (hpos i).le
  have hsum : 0 ≤ ∑ i ∈ Finset.range j₀, B i / c i :=
    Finset.sum_nonneg (fun i _ => hdiv0 i)
  refine ⟨C,(zero_le_one : (0 : ℝ) ≤ 1).trans (le_add_of_nonneg_right hsum),hpos,?_⟩
  intro i
  change B i / c i ≤ C
  by_cases hi : i < j₀
  · have hh := Finset.single_le_sum (f := fun j => B j / c j)
      (fun j _ => hdiv0 j) (Finset.mem_range.mpr hi)
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  · have hmem : j₀ ∈ Finset.range (i + 1) := Finset.mem_range.mpr (by omega)
    have hsup := Finset.le_sup' (s := Finset.range (i + 1))
      (fun j => (tame i j : ℝ)) hmem
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (i+1) := one_le_pow₀ (by norm_num)
    have hci : B i ≤ c i := by
      have hv := NNReal.coe_nonneg (value i)
      have hs := fixed_prefix_tame_nonneg tame i
      calc
        B i ≤ (tame i j₀ : ℝ) := hSlot i
        _ ≤ _ := hsup
        _ ≤ 1 + (value i : ℝ) +
          (Finset.range (i+1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
            (fun j => (tame i j : ℝ)) := by linarith
        _ ≤ c i := by
          unfold c fixedDivisor
          nlinarith [mul_nonneg (sub_nonneg.mpr hone)
            (show 0 ≤ 1 + (value i : ℝ) +
              (Finset.range (i+1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
                (fun j => (tame i j : ℝ)) by positivity)]
    have hh : B i / c i ≤ 1 := (div_le_iff₀ (hpos i)).2 (by simpa only [one_mul] using hci)
    exact hh.trans (le_add_of_nonneg_right hsum)

private theorem coordinate_norm_sum (b : Coefficients) : HasSum (fun i => ‖b i‖) ‖b‖ := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (1 : ℝ≥0∞).toReal) b

theorem same_body_coefficients_sum_in_the_normalized_exterior_energy
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (B c : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ i, 0 ≤ B i)
    (hc : ∀ i, 0 < c i) (hRatio : ∀ i, B i / c i ≤ C)
    (H : ℕ → V) (hH : ∀ i, ‖H i‖ ^ 2 / (2 : ℝ) ≤ B i ^ 2)
    (b : Coefficients) :
    ∃ Ω : V, HasSum (fun i => (b i / c i) • H i) Ω ∧
      ‖Ω‖^2 / (2 : ℝ) ≤ C^2 * ‖b‖^2 := by
  have hS : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hS₂ : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hHi (i : ℕ) : ‖H i‖ ≤ Real.sqrt 2 * B i := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hS (hB i))).mp
    rw [mul_pow,hS₂]
    linarith [hH i]
  let D := Real.sqrt 2 * C
  have hD : 0 ≤ D := mul_nonneg hS hC
  have hTerm (i : ℕ) : ‖(b i / c i) • H i‖ ≤ D * ‖b i‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (hc i)]
    calc
      _ ≤ (|b i| / c i) * (Real.sqrt 2 * B i) :=
        mul_le_mul_of_nonneg_left (hHi i) (div_nonneg (abs_nonneg _) (hc i).le)
      _ = |b i| * (Real.sqrt 2 * (B i / c i)) := by ring
      _ ≤ |b i| * (Real.sqrt 2 * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hRatio i) hS) (abs_nonneg _)
      _ = D * ‖b i‖ := by rw [Real.norm_eq_abs]; dsimp [D]; ring
  have hs : Summable (fun i => (b i / c i) • H i) :=
    Summable.of_norm_bounded ((coordinate_norm_sum b).mul_left D).summable hTerm
  refine ⟨∑' i, (b i / c i) • H i,hs.hasSum,?_⟩
  have hComb := hs.hasSum.norm_le_of_bounded ((coordinate_norm_sum b).mul_left D) hTerm
  have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).mpr hComb
  change ‖(∑' i, (b i / c i) • H i)‖ ^ 2 ≤ (Real.sqrt 2 * C * ‖b‖) ^ 2 at hh
  rw [mul_pow,mul_pow,hS₂] at hh
  linarith

private def supportedRead {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V]
    (μ : Measure P) (K : Set P) (f : Lp V 2 μ) : Prop :=
  ∀ᵐ q ∂μ, q ∉ K → f q = 0

theorem same_compact_body_sum_keeps_its_actual_zero_off_body
    {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (μ : Measure P) (K : Set P)
    (r : ℕ → ℝ) (H : ℕ → Lp V 2 μ) (Ω : Lp V 2 μ)
    (hK : ∀ i, supportedRead μ K (H i))
    (hSum : HasSum (fun i => r i • H i) Ω) :
    supportedRead μ K Ω := by
  let f (N : ℕ) := ∑ i ∈ Finset.range N, r i • H i
  have hFin : ∀ N, supportedRead μ K (f N) := by
    intro N
    change supportedRead μ K (∑ i ∈ Finset.range N, r i • H i)
    induction Finset.range N using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero V 2 μ] with q hq _
      exact hq
    | @insert i F hi hind =>
      rw [Finset.sum_insert hi]
      let X := r i • H i
      let Y := ∑ j ∈ F, r j • H j
      filter_upwards [Lp.coeFn_add X Y,Lp.coeFn_smul (r i) (H i),hK i,hind]
        with q hAdd hSm hX hY hq
      change (X + Y) q = 0
      rw [hAdd]
      change X q + Y q = 0
      rw [show X q = r i • (H i) q from hSm, hX hq]
      dsimp [Y]
      rw [hY hq,smul_zero,add_zero]
  have hLim : Tendsto f atTop (𝓝 Ω) := hSum.tendsto_sum_nat
  obtain ⟨s,_,hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hLim).exists_seq_tendsto_ae
  filter_upwards [hAE,ae_all_iff.2 hFin] with q hq hf hqK
  have hz : Tendsto (fun n => f (s n) q) atTop (𝓝 (0 : V)) :=
    tendsto_const_nhds.congr (fun n => (hf (s n) hqK).symm)
  exact tendsto_nhds_unique hq hz


/-- New catalogues put the actual computed native L² value in row zero.
   It is selected before any connection, so this estimate is uniform in A.
   Legacy fixed c uses same_fixed_body_divisor_has_its_physical_value_budget. -/
def withActualGeometricValue
    (B : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0) : ℕ → ℕ → ℝ≥0 :=
  fun i j => Nat.casesOn j (B i) (further i)

theorem new_actual_body_table_retains_its_geometric_value_slot
    (B : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0) (value : ℕ → ℝ≥0) :
    ∀ i, 0 < fixedDivisor value (withActualGeometricValue B further) i ∧
      (B i : ℝ) / fixedDivisor value (withActualGeometricValue B further) i ≤ 1/2 := by
  intro i
  let T := withActualGeometricValue B further
  let c := fixedDivisor value T
  have hc : 0 < c i := fixedDivisor_pos value T i
  have h0 : (0 : ℕ) ∈ Finset.range (i+1) := Finset.mem_range.mpr (by omega)
  have hB : (B i : ℝ) ≤ (Finset.range (i+1)).sup'
      (Finset.nonempty_range_iff.mpr (by omega)) (fun j => (T i j : ℝ)) := by
    exact Finset.le_sup' (fun j => (T i j : ℝ)) h0
  have hA : 0 ≤ (B i : ℝ) := (B i).coe_nonneg
  have hval : 0 ≤ (value i : ℝ) := (value i).coe_nonneg
  have hp₂ : (2 : ℝ) ≤ (2 : ℝ) ^ (i+1) := by
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ)^i := one_le_pow₀ (by norm_num)
    linarith
  have hC : 2 * (B i : ℝ) ≤ c i := by
    unfold c fixedDivisor
    apply mul_le_mul hp₂ (by linarith) hA (by positivity)
  refine ⟨hc,(div_le_iff₀ hc).2 ?_⟩
  linarith

/-- K is the actual interior body window; the two hypotheses have opposite
   complements and refer to ONE physical measure and ONE ordered native read. -/
theorem same_disjoint_native_interior_and_end_loads_have_exact_energy_sum
    {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (μ : Measure P) (K : Set P)
    (Ω Z : Lp V 2 μ)
    (hΩ : ∀ᵐ q ∂μ, q ∉ K → Ω q = 0)
    (hZ : ∀ᵐ q ∂μ, q ∈ K → Z q = 0) :
    ⟪Ω,Z⟫_ℝ = 0 ∧
      ‖Ω + Z‖^2 / (2 : ℝ) = ‖Ω‖^2 / (2 : ℝ) + ‖Z‖^2 / (2 : ℝ) := by
  have hz : ⟪Ω,Z⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have ha : (fun q => ⟪Ω q,Z q⟫_ℝ) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hΩ,hZ] with q hqΩ hqZ
      by_cases hq : q ∈ K
      · rw [hqZ hq,inner_zero_right]
      · rw [hqΩ hq,inner_zero_left]
    simpa using integral_congr_ae ha
  refine ⟨hz,?_⟩
  rw [norm_add_sq_real,hz]
  ring



def ExpectedPhysicalB2853Divisor : Prop :=
∀ (B : ℕ → ℝ) (value : ℕ → ℝ≥0) (tame : ℕ → ℕ → ℝ≥0) (j₀ : ℕ)
    (hB : ∀ i, 0 ≤ B i) (hSlot : ∀ i, B i ≤ (tame i j₀ : ℝ)),
      ∃ C : ℝ, 0 ≤ C ∧ (∀ i, 0 < fixedDivisor value tame i) ∧
      ∀ i, B i / fixedDivisor value tame i ≤ C

def ExpectedPhysicalB2853L1Energy : Prop :=
∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (B c : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ i, 0 ≤ B i)
    (hc : ∀ i, 0 < c i) (hRatio : ∀ i, B i / c i ≤ C)
    (H : ℕ → V) (hH : ∀ i, ‖H i‖ ^ 2 / (2 : ℝ) ≤ B i ^ 2)
    (b : Coefficients),
      ∃ Ω : V, HasSum (fun i => (b i / c i) • H i) Ω ∧
      ‖Ω‖^2 / (2 : ℝ) ≤ C^2 * ‖b‖^2

def ExpectedPhysicalB2853L2Support : Prop :=
∀ {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (μ : Measure P) (K : Set P)
    (r : ℕ → ℝ) (H : ℕ → Lp V 2 μ) (Ω : Lp V 2 μ)
    (hK : ∀ i, supportedRead μ K (H i))
    (hSum : HasSum (fun i => r i • H i) Ω),
      supportedRead μ K Ω

def ExpectedPhysicalB2853NativeSlotZero : Prop :=
∀ (B : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0) (value : ℕ → ℝ≥0),
      ∀ i, 0 < fixedDivisor value (withActualGeometricValue B further) i ∧
      (B i : ℝ) / fixedDivisor value (withActualGeometricValue B further) i ≤ 1/2

def ExpectedPhysicalB2853Orthogonality : Prop :=
∀ {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (μ : Measure P) (K : Set P)
    (Ω Z : Lp V 2 μ)
    (hΩ : ∀ᵐ q ∂μ, q ∉ K → Ω q = 0)
    (hZ : ∀ᵐ q ∂μ, q ∈ K → Z q = 0),
      ⟪Ω,Z⟫_ℝ = 0 ∧
      ‖Ω + Z‖^2 / (2 : ℝ) = ‖Ω‖^2 / (2 : ℝ) + ‖Z‖^2 / (2 : ℝ)

end KnotHolonomy.ProofExecution20261113.B2853PhysicalInteriorBudget

end
end
end B2853OwnedNativeBlock1

section B2853OwnedNativeBlock2

noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold Bundle Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

namespace KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame

universe u
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

open private restrictedFrame complementFrameDomain complementFrameDomain_open
  restrictedFrame_inverse_smoothAt normalizedFrame_determinant originalFiberSmooth
  from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

local notation "P" => ASDGeometry.Complement G

def cutColumn (a : P) (χ : P → ℝ) (j : Fin 2) : ASDConfiguration.Section E :=
  fun q => χ q • ((restrictedFrame E a q).symm (EuclideanSpace.basisFun (Fin 2) ℂ j))

theorem original_normalized_cut_column_smooth (a : P) (χ : P → ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ →
      tsupport χ ⊆ complementFrameDomain E a →
      ∀ j : Fin 2, ASDConfiguration.SmoothSection E (cutColumn E a χ j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  intro hχ hSupp j
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
    (fun q => (⟨q,cutColumn E a χ j q⟩ : TotalSpace SU2Model E.Fiber))
  intro q
  by_cases hq : q ∈ tsupport χ
  · have h := restrictedFrame_inverse_smoothAt E a q (hSupp hq)
      (fun _ => EuclideanSpace.basisFun (Fin 2) ℂ j) contMDiffAt_const
    simpa [cutColumn] using (hχ.contMDiffAt (x := q)).smul_section h
  · have hzero : ∀ᶠ q' in 𝓝 q, χ q' = 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with q' hq'
      have h : q' ∉ support χ := fun hs => hq' (subset_closure hs)
      simpa [Function.mem_support] using h
    apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := SU2Model)
      (E := E.Fiber) (n := ∞) ℝ).congr_of_eventuallyEq
    filter_upwards [hzero] with q' hq'
    simp [cutColumn,hq',Bundle.zeroSection]

private theorem actual_normalized_frame_det (a q : P) (z w : SU2Model) :
    E.Determinant q ((restrictedFrame E a q).symm z) ((restrictedFrame E a q).symm w) =
      z 0 * w 1 - z 1 * w 0 :=
  normalizedFrame_determinant E a.val q.val z w

private theorem chart_columns_read_at_one (a q : P) (χ : P → ℝ)
    (hq : χ q = 1) (i : Fin 2) :
    cutColumn E a χ i q =
      (restrictedFrame E a q).symm (EuclideanSpace.basisFun (Fin 2) ℂ i) := by
  simp [cutColumn,hq]

/-- Literal connection matrix in the prescribed determinant-normalized local
columns; this is not a free smooth matrix on a model coordinate space. -/
def cutColumnMatrix (a : P) (χ : P → ℝ) (A : ASDConfiguration.SmoothSU2Connection E) :
    letI := G.ambientCharts
    TangentMatrixForm (𝓡 4) (M := ASDGeometry.Complement G) := by
  letI := G.ambientCharts
  intro q
  refine LinearMap.toContinuousLinearMap
    { toFun := fun v i j => (restrictedFrame E a q (A.val.val (cutColumn E a χ j) q v)) i
      map_add' := ?_
      map_smul' := ?_ }
  · intro v w
    ext i j
    simp [map_add]
  · intro t v
    ext i j
    change (restrictedFrame E a q (A.val.val (cutColumn E a χ j) q (t • v))) i =
      t • (restrictedFrame E a q (A.val.val (cutColumn E a χ j) q v)) i
    rw [map_smul]
    exact congrArg (fun z : SU2Model => z i)
      (((restrictedFrame E a q).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul t _)

private theorem model_inner_basis_first (i : Fin 2) (z : SU2Model) :
    inner ℂ (EuclideanSpace.basisFun (Fin 2) ℂ i) z = z i := by
  simp [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

private theorem model_inner_basis_second (i : Fin 2) (z : SU2Model) :
    inner ℂ z (EuclideanSpace.basisFun (Fin 2) ℂ i) = star (z i) := by
  rw [← inner_conj_symm, model_inner_basis_first]
  rfl

/-- The unitary and determinant equations on the actual fixed connection give
both independent matrix rows; trace zero is not inferred only from unitarity. -/
theorem the_actual_cut_column_matrix_is_su2_on_its_normalized_plateau
    (a : P) (χ : P → ℝ) (A : ASDConfiguration.SmoothSU2Connection E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ i, ASDConfiguration.SmoothSection E (cutColumn E a χ i)) →
    ∀ (q : P) (v : TangentSpace (𝓡 4) q),
      χ =ᶠ[𝓝 q] (fun _ => 1) →
      cutColumnMatrix E a χ A q v ∈ su2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hcols q v hχ
  let e (i : Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ i
  let col := cutColumn E a χ
  let f := restrictedFrame E a
  let M := cutColumnMatrix E a χ A q v
  have hc (i : Fin 2) : col i q = (f q).symm (e i) :=
    chart_columns_read_at_one E a q χ hχ.self_of_nhds i
  have hMv (i j : Fin 2) : M i j = (f q (A.val.val (col j) q v)) i := rfl
  have hPair (i j : Fin 2) :
      (fun p => E.Hermitian p (col i p) (col j p)) =ᶠ[𝓝 q] fun _ => inner ℂ (e i) (e j) := by
    filter_upwards [hχ] with p hp
    rw [show col i p = (f p).symm (e i) from chart_columns_read_at_one E a p χ hp i,
      show col j p = (f p).symm (e j) from chart_columns_read_at_one E a p χ hp j]
    exact (f p).symm.inner_map_map _ _
  have hDet : (fun p => E.Determinant p (col 0 p) (col 1 p)) =ᶠ[𝓝 q] fun _ => (1 : ℂ) := by
    filter_upwards [hχ] with p hp
    rw [show col 0 p = (f p).symm (e 0) from chart_columns_read_at_one E a p χ hp 0,
      show col 1 p = (f p).symm (e 1) from chart_columns_read_at_one E a p χ hp 1,
      actual_normalized_frame_det]
    simp [e,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  have hPairD (i j : Fin 2) :
      mvfderiv (𝓡 4) (fun p => E.Hermitian p (col i p) (col j p)) q v = 0 := by
    have hd := (hPair i j).mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℂ))
    simp [mvfderiv,hd]
  have hDetD :
      mvfderiv (𝓡 4) (fun p => E.Determinant p (col 0 p) (col 1 p)) q v = 0 := by
    have hd := hDet.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℂ))
    simp [mvfderiv,hd]
  change Mᴴ = -M ∧ Matrix.trace M = 0
  constructor
  · ext i j
    have h := A.property.2.1 (col i) (col j) (hcols i) (hcols j) q v
    rw [hPairD, hc i, hc j] at h
    have hi := (f q).inner_map_map (A.val.val (col i) q v) ((f q).symm (e j))
    have hj := (f q).inner_map_map ((f q).symm (e i)) (A.val.val (col j) q v)
    change 0 = inner ℂ (A.val.val (col i) q v) ((f q).symm (e j)) +
      inner ℂ ((f q).symm (e i)) (A.val.val (col j) q v) at h
    rw [← hi, ← hj, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply,model_inner_basis_first,model_inner_basis_second,← hMv,← hMv] at h
    change star (M j i) = - M i j
    exact eq_neg_of_add_eq_zero_left h.symm
  · have h := A.property.2.2 (col 0) (col 1) (hcols 0) (hcols 1) q v
    rw [hDetD,hc 0,hc 1] at h
    let x := f q (A.val.val (col 0) q v)
    let y := f q (A.val.val (col 1) q v)
    have hx : A.val.val (col 0) q v = (f q).symm x := ((f q).symm_apply_apply _).symm
    have hy : A.val.val (col 1) q v = (f q).symm y := ((f q).symm_apply_apply _).symm
    rw [hx,hy,actual_normalized_frame_det,actual_normalized_frame_det] at h
    simp only [e,EuclideanSpace.basisFun_apply,PiLp.single_apply] at h
    simpa [Matrix.trace_fin_two,hMv,x,y] using h.symm


open KnotHolonomy.Dots.Development.HolonomyPerturbation
open unitInterval

/-- Changing only the compact cutoff extension cannot change any genuinely
used coefficient, hence cannot change the actual closed-loop endpoint. -/
theorem the_original_compact_extension_does_not_change_its_native_loop_holonomy
    {G : Completion.Geometry d} :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A B : TangentMatrixForm (𝓡 4) (M := ASDGeometry.Complement G))
      (hA : ∀ q v, A q v ∈ su2) (hB : ∀ q v, B q v ∈ su2)
      (hAs : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => A z.proj z.snd))
      (hBs : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => B z.proj z.snd))
      (Q : ℝ → ASDGeometry.Complement G) (hQ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ Q),
      (∀ t ∈ Icc (0 : ℝ) 1, A (Q t) (realCurveTangent (𝓡 4) Q t) =
        B (Q t) (realCurveTangent (𝓡 4) Q t)) →
      curveHolonomy (𝓡 4) A hA hAs Q hQ = curveHolonomy (𝓡 4) B hB hBs Q hQ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro A B hA hB hAs hBs Q hQ hAgree
  have hPath : curveCoefficientPath (𝓡 4) A hAs Q hQ =
      curveCoefficientPath (𝓡 4) B hBs Q hQ := by
    apply ContinuousMap.ext
    intro t
    exact hAgree t.val t.property
  let LiePath := {C : KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixTimePath //
    ∀ t, C t ∈ su2}
  let H : LiePath → SU2 := fun C => nonflatMatrixHolonomy C.val C.property
  let ca : LiePath := ⟨curveCoefficientPath (𝓡 4) A hAs Q hQ, fun t => hA _ _⟩
  let cb : LiePath := ⟨curveCoefficientPath (𝓡 4) B hBs Q hQ, fun t => hB _ _⟩
  have he : ca = cb := Subtype.ext hPath
  change H ca = H cb
  exact congrArg H he


open KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame
open private normalizedFrame_joint_smooth normalizedFrame from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private originalConnection_contMDiffOn_of_global from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

private theorem original_normalized_forward_total_smoothOn (a : P) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := originalFiberSmooth E
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : TotalSpace SU2Model E.Fiber => (p.proj,restrictedFrame E a p.proj p.snd))
      ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.Fiber → P) ⁻¹' complementFrameDomain E a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  let e := trivializationAt SU2Model E.AmbientFiber p.proj.val
  letI : MemTrivializationAtlas (e.pullback (FramedLine.complementInclusion G)) :=
    ⟨⟨e,inferInstance,rfl⟩⟩
  let ep := e.pullback (FramedLine.complementInclusion G)
  have he : p.proj.val ∈ e.baseSet :=
    mem_baseSet_trivializationAt SU2Model E.AmbientFiber p.proj.val
  have hep : p ∈ ep.source := ep.mem_source.mpr he
  have hcoord := (ep.contMDiffOn (IB := 𝓡 4) (n := ∞) p hep).contMDiffAt
    (ep.open_source.mem_nhds hep)
  have hproj : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, SU2Model)) (𝓡 4) ∞
      (fun t : TotalSpace SU2Model E.Fiber => t.proj.val) p :=
    contMDiff_subtype_val.contMDiffAt.comp p (Bundle.contMDiffAt_proj E.Fiber)
  have hlift : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun t : TotalSpace SU2Model E.Fiber =>
        (⟨t.proj.val, t.snd⟩ : TotalSpace SU2Model E.AmbientFiber)) p := by
    apply (e.contMDiffAt_iff (e.mem_source.mpr he)).mpr
    exact ⟨hproj,hcoord.snd⟩
  have hopen : IsOpen ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber →
      Completion.Ambient d) ⁻¹' HermitianLocalUnitaryFrame.frameDomain E a.val) :=
    (HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a.val).1.preimage
      (FiberBundle.continuous_proj SU2Model E.AmbientFiber)
  have hp' : (⟨p.proj.val,p.snd⟩ : TotalSpace SU2Model E.AmbientFiber) ∈
      (Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d) ⁻¹'
        HermitianLocalUnitaryFrame.frameDomain E a.val := hp
  have hF := (normalizedFrame_joint_smooth E a.val _ hp').contMDiffAt (hopen.mem_nhds hp')
  have hvalue := (hF.comp p hlift).snd
  exact (Bundle.contMDiffAt_proj E.Fiber).prodMk hvalue

private def matrixFromColumns : (Fin 2 → SU2Model) →L[ℝ] Matrix2 :=
  ({ toFun := fun c i j => c j i
     map_add' := fun x y => by ext i j; rfl
     map_smul' := fun r x => by ext i j; rfl } :
    (Fin 2 → SU2Model) →ₗ[ℝ] Matrix2).toContinuousLinearMap

theorem originalCutColumnMatrix_smoothOn (a : P) (χ : P → ℝ)
    (A : ASDConfiguration.SmoothSU2Connection E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ i, ASDConfiguration.SmoothSection E (cutColumn E a χ i)) →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
        cutColumnMatrix E a χ A z.proj z.snd)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) (ASDGeometry.Complement G) → P) ⁻¹'
        complementFrameDomain E a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  intro hCols z hz
  apply ContMDiffAt.contMDiffWithinAt
  have hA := originalConnection_contMDiffOn_of_global E A.val.val A.val.property
    (complementFrameDomain E a) (complementFrameDomain_open E a)
  have hF := original_normalized_forward_total_smoothOn E a
  have hcolumns : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, Fin 2 → SU2Model) ∞
      (fun t i => restrictedFrame E a t.proj (A.val.val (cutColumn E a χ i) t.proj t.snd)) z := by
    apply contMDiffAt_pi_space.mpr
    intro i
    have hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) (∞ + 1)
        (fun q => (⟨q,cutColumn E a χ i q⟩ : TotalSpace SU2Model E.Fiber))
        (complementFrameDomain E a) := by
      have hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun q => (⟨q,cutColumn E a χ i q⟩ : TotalSpace SU2Model E.Fiber)) := hCols i
      simpa using hs.contMDiffOn
    have hform := (hA.contMDiff hσ z.proj hz).contMDiffAt
      ((complementFrameDomain_open E a).mem_nhds hz)
    have hp : ContMDiffAt (𝓡 4).tangent (𝓡 4) ∞
        (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => t.proj) z :=
      Bundle.contMDiffAt_proj (TangentSpace (𝓡 4))
    have hEval := (hform.comp z hp).clm_bundle_apply contMDiffAt_id
    have hm : (⟨z.proj,A.val.val (cutColumn E a χ i) z.proj z.snd⟩ : TotalSpace SU2Model E.Fiber) ∈
        (Bundle.TotalSpace.proj : TotalSpace SU2Model E.Fiber → P) ⁻¹' complementFrameDomain E a := hz
    have hF' := (hF _ hm).contMDiffAt
      (((complementFrameDomain_open E a).preimage
        (FiberBundle.continuous_proj SU2Model E.Fiber)).mem_nhds hm)
    exact (hF'.comp z hEval).snd
  have hh := matrixFromColumns.contMDiff.contMDiffAt.comp z hcolumns
  exact hh

/-- The auxiliary path coefficient is extended by zero only outside the
native chart. The cutoff acts on a Lie-algebra valued one-form, not a gauge. -/
def plateauMatrix (a : P) (χ ψ : P → ℝ) (A : ASDConfiguration.SmoothSU2Connection E) :
    letI := G.ambientCharts
    TangentMatrixForm (𝓡 4) (M := ASDGeometry.Complement G) := by
  letI := G.ambientCharts
  exact fun q => ψ q • cutColumnMatrix E a χ A q

theorem the_actual_native_su2_curve_coefficient_has_a_smooth_cutoff_extension
    (a : P) (χ ψ : P → ℝ) (A : ASDConfiguration.SmoothSU2Connection E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ i, ASDConfiguration.SmoothSection E (cutColumn E a χ i)) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ →
    tsupport ψ ⊆ (complementFrameDomain E a) ∩ interior {q | χ q = 1} →
    (∀ q v, plateauMatrix E a χ ψ A q v ∈ su2) ∧
    (ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
        plateauMatrix E a χ ψ A z.proj z.snd)) ∧
    ∀ q v, ψ q = 1 → plateauMatrix E a χ ψ A q v = cutColumnMatrix E a χ A q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hCols hψ hK
  have hOff (q : P) (hq : q ∉ tsupport ψ) : ψ q = 0 := by
    have h : q ∉ support ψ := fun hq' => hq (subset_closure hq')
    simpa [Function.mem_support] using h
  refine ⟨?_,?_,?_⟩
  · intro q v
    by_cases hq : q ∈ tsupport ψ
    · have hq' := (hK hq).2
      have hχ : χ =ᶠ[𝓝 q] (fun _ => 1) := by
        filter_upwards [isOpen_interior.mem_nhds hq'] with p hp
        have hp' : p ∈ {q : P | χ q = 1} := interior_subset hp
        exact hp'
      exact su2.smul_mem (ψ q) (the_actual_cut_column_matrix_is_su2_on_its_normalized_plateau E a χ A hCols q v hχ)
    · simp only [plateauMatrix,hOff q hq,ContinuousLinearMap.smul_apply,zero_smul]
      exact su2.zero_mem
  · intro z
    by_cases hz : z.proj ∈ tsupport ψ
    · have hu := (hK hz).1
      have hp : ContMDiffAt (𝓡 4).tangent (𝓡 4) ∞
          (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => t.proj) z :=
        Bundle.contMDiffAt_proj (TangentSpace (𝓡 4))
      have ho : IsOpen ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) (ASDGeometry.Complement G) → P) ⁻¹'
          complementFrameDomain E a) :=
        (complementFrameDomain_open E a).preimage (FiberBundle.continuous_proj _ _)
      have hM := (originalCutColumnMatrix_smoothOn E a χ A hCols z hu).contMDiffAt (ho.mem_nhds hu)
      exact ((hψ.contMDiffAt.comp z hp).smul hM)
    · apply (contMDiffAt_const (c := (0 : Matrix2))).congr_of_eventuallyEq
      have he := (FiberBundle.continuous_proj (Model 4) (TangentSpace (𝓡 4))).continuousAt
        (x := z) (isClosed_closure.isOpen_compl.mem_nhds hz)
      filter_upwards [he] with w hw
      simp [plateauMatrix,hOff w.proj hw]
  · intro q v h
    simp [plateauMatrix,h]

-- Independent kernel agreement with separately frozen literals.

theorem independently_frozen_cut_column :
    ∀ (a : P) (χ : P → ℝ),
      letI := G.ambientCharts
      letI := G.ambientManifold
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ →
        tsupport χ ⊆ complementFrameDomain E a →
        ∀ j : Fin 2, ASDConfiguration.SmoothSection E (cutColumn E a χ j) :=
  original_normalized_cut_column_smooth E

#print axioms original_normalized_cut_column_smooth
#print axioms independently_frozen_cut_column

theorem independently_frozen_true_unitary :
    ∀ (a : P) (χ : P → ℝ) (A : ASDConfiguration.SmoothSU2Connection E),
      letI := G.ambientCharts
      letI := G.ambientManifold
      (∀ i, ASDConfiguration.SmoothSection E (cutColumn E a χ i)) →
      ∀ (q : P) (v : TangentSpace (𝓡 4) q),
        χ =ᶠ[𝓝 q] (fun _ => 1) →
        cutColumnMatrix E a χ A q v ∈ su2 :=
  the_actual_cut_column_matrix_is_su2_on_its_normalized_plateau E

#print axioms the_actual_cut_column_matrix_is_su2_on_its_normalized_plateau
#print axioms independently_frozen_true_unitary

theorem independently_frozen_unchanged_holonomy {G : Completion.Geometry d} :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A B : TangentMatrixForm (𝓡 4) (M := ASDGeometry.Complement G))
      (hA : ∀ q v, A q v ∈ su2) (hB : ∀ q v, B q v ∈ su2)
      (hAs : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => A z.proj z.snd))
      (hBs : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => B z.proj z.snd))
      (Q : ℝ → ASDGeometry.Complement G) (hQ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ Q),
      (∀ t ∈ Icc (0 : ℝ) 1, A (Q t) (realCurveTangent (𝓡 4) Q t) =
        B (Q t) (realCurveTangent (𝓡 4) Q t)) →
      curveHolonomy (𝓡 4) A hA hAs Q hQ = curveHolonomy (𝓡 4) B hB hBs Q hQ :=
  the_original_compact_extension_does_not_change_its_native_loop_holonomy (d := d) (G := G)

#print axioms the_original_compact_extension_does_not_change_its_native_loop_holonomy
#print axioms independently_frozen_unchanged_holonomy

theorem independently_frozen_lie_extension :
    ∀ (a : P) (χ ψ : P → ℝ) (A : ASDConfiguration.SmoothSU2Connection E),
      letI := G.ambientCharts
      letI := G.ambientManifold
      (∀ i, ASDConfiguration.SmoothSection E (cutColumn E a χ i)) →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ →
      tsupport ψ ⊆ (complementFrameDomain E a) ∩ interior {q | χ q = 1} →
      (∀ q v, plateauMatrix E a χ ψ A q v ∈ su2) ∧
      (ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
          plateauMatrix E a χ ψ A z.proj z.snd)) ∧
      ∀ q v, ψ q = 1 → plateauMatrix E a χ ψ A q v = cutColumnMatrix E a χ A q v :=
  the_actual_native_su2_curve_coefficient_has_a_smooth_cutoff_extension E

#print axioms the_actual_native_su2_curve_coefficient_has_a_smooth_cutoff_extension
#print axioms independently_frozen_lie_extension

open Lean Elab Command

private partial def b2853NativeProofArity (target : Name) (e : Expr) : Nat :=
  let here := if e.getAppFn.isConstOf target then e.getAppNumArgs else 0
  match e with
  | .app f x => max here (max (b2853NativeProofArity target f) (b2853NativeProofArity target x))
  | .lam _ t b _ | .forallE _ t b _ =>
      max here (max (b2853NativeProofArity target t) (b2853NativeProofArity target b))
  | .letE _ t v b _ =>
      max here (max (b2853NativeProofArity target t)
        (max (b2853NativeProofArity target v) (b2853NativeProofArity target b)))
  | .mdata _ b | .proj _ _ b => max here (b2853NativeProofArity target b)
  | _ => here

run_cmd do
  let rows : List (Name × Name) :=
    [(``original_normalized_cut_column_smooth, ``restrictedFrame_inverse_smoothAt),
     (``actual_normalized_frame_det, ``normalizedFrame_determinant),
     (``original_normalized_forward_total_smoothOn, ``normalizedFrame_joint_smooth),
     (``originalCutColumnMatrix_smoothOn, ``originalConnection_contMDiffOn_of_global),
     (``the_original_compact_extension_does_not_change_its_native_loop_holonomy,
        ``curveCoefficientPath)]
  for (actual, parent) in rows do
    let some ci := (← getEnv).find? actual | throwError "missing B2853 actual proof {actual}"
    let some core := ci.value? (allowOpaque := true) | throwError "opaque proof value absent {actual}"
    let argc := b2853NativeProofArity parent core
    -- Exact observed arities will be independently frozen after this bounded return.
    unless argc > 0 do throwError "missing genuine B2853 call {actual} → {parent}"
    logInfo m!"B2853_NATIVE_ACTUAL {actual} → {parent} maxargc={argc}"


/-- Independently preserved original B2853 expected proposition. -/
def ExpectedOriginalB2853FrameCutColumn : Prop :=
  ∀ (a : P) (χ : P → ℝ),
      letI := G.ambientCharts
      letI := G.ambientManifold
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ →
        tsupport χ ⊆ complementFrameDomain E a →
        ∀ j : Fin 2, ASDConfiguration.SmoothSection E (cutColumn E a χ j)

/-- Independently preserved original B2853 expected proposition. -/
def ExpectedOriginalB2853FrameActualSu2 : Prop :=
  ∀ (a : P) (χ : P → ℝ) (A : ASDConfiguration.SmoothSU2Connection E),
      letI := G.ambientCharts
      letI := G.ambientManifold
      (∀ i, ASDConfiguration.SmoothSection E (cutColumn E a χ i)) →
      ∀ (q : P) (v : TangentSpace (𝓡 4) q),
        χ =ᶠ[𝓝 q] (fun _ => 1) →
        cutColumnMatrix E a χ A q v ∈ su2

/-- Independently preserved original B2853 expected proposition. -/
def ExpectedOriginalB2853FrameExactNativeLoop : Prop :=
  ∀ {G : Completion.Geometry d},
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A B : TangentMatrixForm (𝓡 4) (M := ASDGeometry.Complement G))
      (hA : ∀ q v, A q v ∈ su2) (hB : ∀ q v, B q v ∈ su2)
      (hAs : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => A z.proj z.snd))
      (hBs : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => B z.proj z.snd))
      (Q : ℝ → ASDGeometry.Complement G) (hQ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ Q),
      (∀ t ∈ Icc (0 : ℝ) 1, A (Q t) (realCurveTangent (𝓡 4) Q t) =
        B (Q t) (realCurveTangent (𝓡 4) Q t)) →
      curveHolonomy (𝓡 4) A hA hAs Q hQ = curveHolonomy (𝓡 4) B hB hBs Q hQ

/-- Independently preserved original B2853 expected proposition. -/
def ExpectedOriginalB2853FrameSmoothLieExtension : Prop :=
  ∀ (a : P) (χ ψ : P → ℝ) (A : ASDConfiguration.SmoothSU2Connection E),
      letI := G.ambientCharts
      letI := G.ambientManifold
      (∀ i, ASDConfiguration.SmoothSection E (cutColumn E a χ i)) →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ →
      tsupport ψ ⊆ (complementFrameDomain E a) ∩ interior {q | χ q = 1} →
      (∀ q v, plateauMatrix E a χ ψ A q v ∈ su2) ∧
      (ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
          plateauMatrix E a χ ψ A z.proj z.snd)) ∧
      ∀ q v, ψ q = 1 → plateauMatrix E a χ ψ A q v = cutColumnMatrix E a χ A q v
end KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame

namespace KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame
open Lean Elab Command
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule
  boundaryMatrixTopology LieRing.ofAssociativeRing
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open scoped _root_.Topology ContDiff Manifold Bundle Matrix Matrix.Norms.Elementwise
universe v5
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{v5} d G)
local notation "P" => ASDGeometry.Complement G
open private restrictedFrame complementFrameDomain complementFrameDomain_open
  restrictedFrame_inverse_smoothAt originalFiberSmooth from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private constantCLM_mvfderiv complex_smul_section_at from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

-- Append to B2853NativeDeterminantFrame after its prior exact proofs, before namespace end.
open scoped Matrix Matrix.Norms.Elementwise

private def coordinateBasis₂ := EuclideanSpace.basisFun (Fin 2) ℂ

private theorem basis₂_linear_read (x : SU2Model) :
    (∑ i : Fin 2, x i • coordinateBasis₂ i) = x := by
  simpa only [coordinateBasis₂,EuclideanSpace.basisFun_repr] using coordinateBasis₂.sum_repr x

private theorem normalized_frame_matrix_mulVec (T : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (x : SU2Model) (i : Fin 2) :
    (T x) i = ∑ k : Fin 2, (T (coordinateBasis₂ k)) i * x k := by
  let l : SU2Model →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 2 => ℂ) i
  calc
    (T x) i = (T (∑ k : Fin 2, x k • coordinateBasis₂ k)) i :=
      congrArg (fun y : SU2Model => (T y) i) (basis₂_linear_read x).symm
    _ = _ := by
      change l (T (∑ k : Fin 2, x k • coordinateBasis₂ k)) = _
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [map_smul,map_smul]
      change x k * (T (coordinateBasis₂ k)) i = _
      exact mul_comm _ _

def actualNormTransition (a b q : P) : Matrix2 :=
  fun i j => (restrictedFrame E b q ((restrictedFrame E a q).symm (coordinateBasis₂ j))) i

private theorem actualNormTransition_SU2 (a b q : P) :
    actualNormTransition E a b q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  let T := (restrictedFrame E a q).symm.trans (restrictedFrame E b q)
  let g := actualNormTransition E a b q
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    have h := T.inner_map_map (coordinateBasis₂ i) (coordinateBasis₂ j)
    change (gᴴ * g) i j = (1 : Matrix2) i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, g, actualNormTransition]
    change (∑ k : Fin 2, star ((T (coordinateBasis₂ i)) k) * (T (coordinateBasis₂ j)) k) = _
    calc
      _ = inner ℂ (T (coordinateBasis₂ i)) (T (coordinateBasis₂ j)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      _ = inner ℂ (coordinateBasis₂ i) (coordinateBasis₂ j) := h
      _ = _ := by
        unfold coordinateBasis₂
        rw [model_inner_basis_first]
        simp [Matrix.one_apply,EuclideanSpace.basisFun_apply,eq_comm]
  · let u := T (coordinateBasis₂ 0)
    let w := T (coordinateBasis₂ 1)
    have h0 : (restrictedFrame E b q).symm u =
        (restrictedFrame E a q).symm (coordinateBasis₂ 0) :=
      (restrictedFrame E b q).symm_apply_apply _
    have h1 : (restrictedFrame E b q).symm w =
        (restrictedFrame E a q).symm (coordinateBasis₂ 1) :=
      (restrictedFrame E b q).symm_apply_apply _
    have h := actual_normalized_frame_det E b q u w
    rw [h0, h1, actual_normalized_frame_det E a q] at h
    change g.det = 1
    rw [Matrix.det_fin_two]
    have huwd : u 0 * w 1 - u 1 * w 0 = (1 : ℂ) := by
      simpa [coordinateBasis₂,EuclideanSpace.basisFun_apply,PiLp.single_apply] using h.symm
    change u 0 * w 1 - w 0 * u 1 = (1 : ℂ)
    rwa [mul_comm (w 0) (u 1)]

def actualNormTransitionGroup (a b q : P) : SU2 :=
  ⟨actualNormTransition E a b q, actualNormTransition_SU2 E a b q⟩

private theorem actualNormTransition_pointwise_smooth (a b : P) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Matrix2) ∞ (actualNormTransition E a b)
      (complementFrameDomain E a ∩ complementFrameDomain E b) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hcol : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 2 → SU2Model) ∞
      (fun p j => restrictedFrame E b p ((restrictedFrame E a p).symm (coordinateBasis₂ j))) q := by
    apply contMDiffAt_pi_space.mpr
    intro j
    have h1 := restrictedFrame_inverse_smoothAt E a q hq.1
      (fun _ => coordinateBasis₂ j) contMDiffAt_const
    let z : TotalSpace SU2Model E.Fiber := ⟨q,(restrictedFrame E a q).symm (coordinateBasis₂ j)⟩
    let W := (Bundle.TotalSpace.proj : TotalSpace SU2Model E.Fiber → P) ⁻¹' complementFrameDomain E b
    have hW : IsOpen W := (complementFrameDomain_open E b).preimage
      (FiberBundle.continuous_proj SU2Model E.Fiber)
    have hz : z ∈ W := hq.2
    have h2 := ((original_normalized_forward_total_smoothOn E b) z hz).contMDiffAt (hW.mem_nhds hz)
    exact (h2.comp q h1).snd
  exact matrixFromColumns.contMDiff.contMDiffAt.comp q hcol

private def matrixEntry₂ (i j : Fin 2) : Matrix2 →L[ℝ] ℂ :=
  ({ toFun := fun m => m i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
    Matrix2 →ₗ[ℝ] ℂ).toContinuousLinearMap

private theorem actual_frame_read_matrix_derivative (a b : P) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : P), q ∈ complementFrameDomain E a ∩ complementFrameDomain E b →
      ∀ (i j : Fin 2) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun p => actualNormTransition E a b p i j) q v =
        mvfderiv (𝓡 4) (actualNormTransition E a b) q v i j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q hq i j v
  have hs := ((actualNormTransition_pointwise_smooth E a b) q hq).contMDiffAt
    (((complementFrameDomain_open E a).inter (complementFrameDomain_open E b)).mem_nhds hq)
  have h := constantCLM_mvfderiv (G := G) (matrixEntry₂ i j)
    (actualNormTransition E a b) q (hs.mdifferentiableAt (by simp))
  exact congrFun (congrArg DFunLike.coe h) v

-- Append after actual normalized transition, before the same namespace end.
private theorem normalizedTransition_mulVec_value (a b q : P) (x : SU2Model) (i : Fin 2) :
    (restrictedFrame E b q ((restrictedFrame E a q).symm x)) i =
      ∑ k : Fin 2, actualNormTransition E a b q i k * x k :=
  normalized_frame_matrix_mulVec
    ((restrictedFrame E a q).symm.trans (restrictedFrame E b q)) x i

/-- The same covariant derivative is read in the two actual normalized frames.
The minus sign in the resulting gauge formula is forced by this product rule. -/
theorem the_same_native_connection_has_the_actual_normalized_overlap_product_rule
    (A : ASDConfiguration.SmoothSU2Connection E) (a b : P) (χa χb : P → ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χa j)) →
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E b χb j)) →
    ∀ (q : P), q ∈ complementFrameDomain E a ∩ complementFrameDomain E b →
      χa =ᶠ[𝓝 q] (fun _ => 1) → χb =ᶠ[𝓝 q] (fun _ => 1) →
      ∀ v : TangentSpace (𝓡 4) q,
        let g := actualNormTransition E a b q
        g * cutColumnMatrix E a χa A q v =
          cutColumnMatrix E b χb A q v * g +
            mvfderiv (𝓡 4) (actualNormTransition E a b) q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := originalFiberSmooth E
  intro hA hB q hq hχa hχb v g
  classical
  let W := complementFrameDomain E a ∩ complementFrameDomain E b
  have hW : IsOpen W := (complementFrameDomain_open E a).inter (complementFrameDomain_open E b)
  have hn := hW.mem_nhds hq
  have hb := SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q
  obtain ⟨θ, -, hθW⟩ := hb.mem_iff.mp hn
  ext i j
  let f (k : Fin 2) (y : P) : ℂ := θ y • actualNormTransition E a b y k j
  let c (k : Fin 2) := cutColumn E b χb k
  let σ := cutColumn E a χa j
  let T : ASDConfiguration.Section E := ∑ k : Fin 2, f k • c k
  have hf (k : Fin 2) : ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (f k) := by
    intro y
    by_cases hy : y ∈ tsupport (θ : P → ℝ)
    · have hw := hθW hy
      have hM := ((actualNormTransition_pointwise_smooth E a b) y hw).contMDiffAt (hW.mem_nhds hw)
      have hm := (matrixEntry₂ k j).contMDiff.contMDiffAt.comp y hM
      exact θ.contMDiffAt.smul hm
    · have h0 : ∀ᶠ z in 𝓝 y, θ z = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
        exact Function.notMem_support.mp fun hm => hz (subset_closure hm)
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [h0] with z hz
      simp [f,hz]
  have hterm (k : Fin 2) : ASDConfiguration.SmoothSection E (f k • c k) := by
    intro p
    exact complex_smul_section_at E (f k) (c k) p
      (hf k).contMDiffAt (hB k).contMDiffAt
  have hsum : ASDConfiguration.SmoothSection E T := by
    rw [show T = f 0 • c 0 + f 1 • c 1 by simp [T,Fin.sum_univ_two]]
    exact (hterm 0).add_section (hterm 1)
  have hGerm : ∀ᶠ p in 𝓝 q, σ p = T p := by
    filter_upwards [hχa,hχb,θ.eventuallyEq_one] with p ha hb hp
    apply (restrictedFrame E b p).injective
    rw [show σ p = (restrictedFrame E a p).symm (coordinateBasis₂ j) from
      chart_columns_read_at_one E a p χa ha j]
    have hc (k : Fin 2) : restrictedFrame E b p (c k p) = coordinateBasis₂ k := by
      rw [show c k p = (restrictedFrame E b p).symm (coordinateBasis₂ k) from
        chart_columns_read_at_one E b p χb hb k]
      exact (restrictedFrame E b p).apply_symm_apply _
    have hcoeff (k : Fin 2) : f k p =
        (restrictedFrame E b p ((restrictedFrame E a p).symm (coordinateBasis₂ j))) k := by
      simp [f,hp,actualNormTransition]
    rw [show T = f 0 • c 0 + f 1 • c 1 by simp [T,Fin.sum_univ_two]]
    change (restrictedFrame E b p) ((restrictedFrame E a p).symm (coordinateBasis₂ j)) =
      restrictedFrame E b p (f 0 p • c 0 p + f 1 p • c 1 p)
    rw [map_add,map_smul,map_smul,hc 0,hc 1,hcoeff 0,hcoeff 1]
    simpa only [Fin.sum_univ_two] using (basis₂_linear_read _).symm
  have hAt : A.val.val σ q = A.val.val T q :=
    A.val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hA j).contMDiffAt.mdifferentiableAt (by simp))
      (hsum.contMDiffAt.mdifferentiableAt (by simp)) Filter.univ_mem hGerm
  have hadd : A.val.val T q = ∑ k : Fin 2, A.val.val (f k • c k) q := by
    rw [show T = f 0 • c 0 + f 1 • c 1 by simp [T,Fin.sum_univ_two],
      Fin.sum_univ_two]
    exact A.val.val.isCovariantDerivativeOnUniv.add
      ((hterm 0).contMDiffAt.mdifferentiableAt (by simp))
      ((hterm 1).contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ q)
  have hActualDerivative (k : Fin 2) :
      mvfderiv (𝓡 4) (f k) q v = mvfderiv (𝓡 4) (actualNormTransition E a b) q v k j := by
    have he : f k =ᶠ[𝓝 q] fun p => actualNormTransition E a b p k j := by
      filter_upwards [θ.eventuallyEq_one] with p hp
      simp [f,hp]
    have hCast : mvfderiv (𝓡 4) (f k) q =
        mvfderiv (𝓡 4) (fun p => actualNormTransition E a b p k j) q := by
      unfold mvfderiv
      rw [he.mfderiv_eq]
      ext z
      rfl
    rw [hCast]
    exact actual_frame_read_matrix_derivative E a b q hq k j v
  have hl (k : Fin 2) := A.property.1 (f k) (c k) (hf k) (hB k) q v
  have h0 (k : Fin 2) : f k q = g k j := by simp [f,g,θ.eventuallyEq_one.self_of_nhds]
  have hδ (k : Fin 2) : (restrictedFrame E b q (c k q)) i = if i = k then 1 else 0 := by
    rw [show c k q = (restrictedFrame E b q).symm (coordinateBasis₂ k) from
      chart_columns_read_at_one E b q χb hχb.self_of_nhds k,
      LinearIsometryEquiv.apply_symm_apply]
    simp [coordinateBasis₂,EuclideanSpace.basisFun_apply,PiLp.single_apply,eq_comm]
  calc
    (g * cutColumnMatrix E a χa A q v) i j =
        (restrictedFrame E b q (A.val.val σ q v)) i := by
      let x : SU2Model := restrictedFrame E a q (A.val.val σ q v)
      change (∑ k : Fin 2, actualNormTransition E a b q i k * x k) =
        (restrictedFrame E b q (A.val.val σ q v)) i
      simpa only [x,LinearIsometryEquiv.symm_apply_apply] using
        (normalizedTransition_mulVec_value E a b q x i).symm
    _ = ∑ k : Fin 2, (g k j * (cutColumnMatrix E b χb A q v) i k +
          mvfderiv (𝓡 4) (actualNormTransition E a b) q v k j * (if i=k then 1 else 0)) := by
      rw [hAt,hadd, ContinuousLinearMap.sum_apply,map_sum]
      let l : SU2Model →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 2 => ℂ) i
      change l (∑ k : Fin 2, restrictedFrame E b q (A.val.val (f k • c k) q v)) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      change (restrictedFrame E b q (A.val.val (fun p => f k p • c k p) q v)) i = _
      rw [hl k,h0 k,hActualDerivative k,map_add,map_smul,map_smul,PiLp.add_apply,PiLp.smul_apply,
        PiLp.smul_apply,hδ k] <;> rfl
    _ = (cutColumnMatrix E b χb A q v * g +
        mvfderiv (𝓡 4) (actualNormTransition E a b) q v) i j := by
      rw [Matrix.add_apply, Matrix.mul_apply,Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro k _
        exact mul_comm _ _
      · simp [mul_ite,Finset.sum_ite_eq,eq_comm]

/-- Original normalized frame product law read on genuine real loops. Only
their actual geometric frame overlap on [0,1] is used by the transport. -/
theorem the_same_closed_native_loop_has_the_literal_normalized_frame_covariance
    (A : ASDConfiguration.SmoothSU2Connection E) (a b : P) (χa χb ψa ψb : P → ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χa j)) →
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E b χb j)) →
    ∀ (hA : ∀ q v, plateauMatrix E a χa ψa A q v ∈ su2)
      (hB : ∀ q v, plateauMatrix E b χb ψb A q v ∈ su2)
      (hAs : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
          plateauMatrix E a χa ψa A z.proj z.snd))
      (hBs : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
          plateauMatrix E b χb ψb A z.proj z.snd))
      (Q : ℝ → P) (hQ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ Q),
      (∀ t ∈ Icc (0 : ℝ) 1,
        Q t ∈ complementFrameDomain E a ∩ complementFrameDomain E b ∧
        χa =ᶠ[𝓝 (Q t)] (fun _ => 1) ∧ χb =ᶠ[𝓝 (Q t)] (fun _ => 1) ∧
        ψa (Q t) = 1 ∧ ψb (Q t) = 1) →
      Q 1 = Q 0 →
      let g := actualNormTransitionGroup E a b (Q 0)
      curveHolonomy (𝓡 4) (plateauMatrix E b χb ψb A) hB hBs Q hQ =
        g * curveHolonomy (𝓡 4) (plateauMatrix E a χa ψa A) hA hAs Q hQ * g⁻¹ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hColA hColB hA hB hAs hBs Q hQ hQW hClosed g
  let U := plateauMatrix E a χa ψa A
  let V := plateauMatrix E b χb ψb A
  let Γ (t : ℝ) := actualNormTransitionGroup E a b (Q t)
  let dΓ (t : ℝ) :=
    mvfderiv (𝓡 4) (actualNormTransition E a b) (Q t) (realCurveTangent (𝓡 4) Q t)
  have hΓ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => (Γ s : Matrix2)) (dΓ t) (Icc (0 : ℝ) 1) t := by
    have hw := (hQW t ht).1
    have hs := ((actualNormTransition_pointwise_smooth E a b) (Q t) hw).contMDiffAt
      (((complementFrameDomain_open E a).inter (complementFrameDomain_open E b)).mem_nhds hw)
    exact (matrixAlongCurve_hasDerivAt (𝓡 4) (actualNormTransition E a b) Q
      (hs.mdifferentiableAt (by simp)) (hQ.mdifferentiableAt (by simp))).hasDerivWithinAt
  have hRow (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      matrixTimeExtend (curveCoefficientPath (𝓡 4) V hBs Q hQ) t =
        (Γ t : Matrix2) * matrixTimeExtend (curveCoefficientPath (𝓡 4) U hAs Q hQ) t *
          ((Γ t)⁻¹ : SU2) - dΓ t * ((Γ t)⁻¹ : SU2) := by
    obtain ⟨hW,ha,hb,hua,hvb⟩ := hQW t ht
    let v := realCurveTangent (𝓡 4) Q t
    have hProd := the_same_native_connection_has_the_actual_normalized_overlap_product_rule
      E A a b χa χb hColA hColB (Q t) hW ha hb v
    have hInv : (Γ t : Matrix2) * (((Γ t)⁻¹ : SU2) : Matrix2) = 1 := by
      change ((Γ t * (Γ t)⁻¹ : SU2) : Matrix2) = 1
      simp
    let t' : ↥(Icc (0 : ℝ) 1) := ⟨t,ht⟩
    have hU₀ : matrixTimeExtend (curveCoefficientPath (𝓡 4) U hAs Q hQ) t = U (Q t) v := by
      change matrixTimeExtend (curveCoefficientPath (𝓡 4) U hAs Q hQ) (t' : ℝ) = _
      rw [matrixTimeExtend_coe]
      rfl
    have hV₀ : matrixTimeExtend (curveCoefficientPath (𝓡 4) V hBs Q hQ) t = V (Q t) v := by
      change matrixTimeExtend (curveCoefficientPath (𝓡 4) V hBs Q hQ) (t' : ℝ) = _
      rw [matrixTimeExtend_coe]
      rfl
    rw [hU₀,hV₀]
    simp only [U,V,plateauMatrix,ContinuousLinearMap.smul_apply,hua,hvb,one_smul]
    have hSub : cutColumnMatrix E b χb A (Q t) v * (Γ t : Matrix2) =
        (Γ t : Matrix2) * cutColumnMatrix E a χa A (Q t) v - dΓ t :=
      eq_sub_of_add_eq hProd.symm
    calc
      cutColumnMatrix E b χb A (Q t) v =
        (cutColumnMatrix E b χb A (Q t) v * (Γ t : Matrix2)) * ((Γ t)⁻¹ : SU2) := by
          rw [mul_assoc,hInv,mul_one]
      _ = _ := by rw [hSub,sub_mul]
  have he := nonflatMatrixHolonomy_gauge
    (curveCoefficientPath (𝓡 4) U hAs Q hQ) (curveCoefficientPath (𝓡 4) V hBs Q hQ)
    (fun t => hA _ _) (fun t => hB _ _) Γ dΓ hΓ hRow
  have h1 : Γ 1 = g := by simp [Γ,g,hClosed]
  exact he.trans (by rw [h1]; rfl)


#print axioms actualNormTransition_SU2
#print axioms actualNormTransition_pointwise_smooth
#print axioms the_same_native_connection_has_the_actual_normalized_overlap_product_rule
#print axioms the_same_closed_native_loop_has_the_literal_normalized_frame_covariance

run_cmd do
  let rows : List (Name × Name) :=
    [(``actualNormTransition_SU2,``actual_normalized_frame_det),
     (``actualNormTransition_pointwise_smooth,``restrictedFrame_inverse_smoothAt),
     (``actualNormTransition_pointwise_smooth,``original_normalized_forward_total_smoothOn),
     (``the_same_closed_native_loop_has_the_literal_normalized_frame_covariance,
       ``the_same_native_connection_has_the_actual_normalized_overlap_product_rule),
     (``the_same_closed_native_loop_has_the_literal_normalized_frame_covariance,
       ``matrixAlongCurve_hasDerivAt),
     (``the_same_closed_native_loop_has_the_literal_normalized_frame_covariance,
       ``nonflatMatrixHolonomy_gauge),
     (``actual_frame_read_matrix_derivative,``constantCLM_mvfderiv),
     (``the_same_native_connection_has_the_actual_normalized_overlap_product_rule,
       ``complex_smul_section_at)]
  for (actual,parent) in rows do
    let some ci := (← getEnv).find? actual | throwError "missing B2853 overlap proof {actual}"
    let some expr := ci.value? (allowOpaque := true) | throwError "missing B2853 overlap proof value {actual}"
    let n := b2853NativeProofArity parent expr
    unless n > 0 do throwError "missing B2853 overlap parent {actual} → {parent}"
    logInfo m!"B2853_NATIVE_OVERLAP_ACTUAL {actual} → {parent} maxargc={n}"


/-- Independently preserved original B2853 expected proposition. -/
def ExpectedOriginalB2853FrameSameProductRule : Prop :=
  ∀ (A : ASDConfiguration.SmoothSU2Connection E) (a b : P) (χa χb : P → ℝ),
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χa j)) →
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E b χb j)) →
    ∀ (q : P), q ∈ complementFrameDomain E a ∩ complementFrameDomain E b →
      χa =ᶠ[𝓝 q] (fun _ => 1) → χb =ᶠ[𝓝 q] (fun _ => 1) →
      ∀ v : TangentSpace (𝓡 4) q,
        let g := actualNormTransition E a b q
        g * cutColumnMatrix E a χa A q v =
          cutColumnMatrix E b χb A q v * g +
            mvfderiv (𝓡 4) (actualNormTransition E a b) q v

/-- Independently preserved original B2853 expected proposition. -/
def ExpectedOriginalB2853FrameCommonBasedCovariance : Prop :=
  ∀ (A : ASDConfiguration.SmoothSU2Connection E) (a b : P) (χa χb ψa ψb : P → ℝ),
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χa j)) →
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E b χb j)) →
    ∀ (hA : ∀ q v, plateauMatrix E a χa ψa A q v ∈ su2)
      (hB : ∀ q v, plateauMatrix E b χb ψb A q v ∈ su2)
      (hAs : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
          plateauMatrix E a χa ψa A z.proj z.snd))
      (hBs : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
          plateauMatrix E b χb ψb A z.proj z.snd))
      (Q : ℝ → P) (hQ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ Q),
      (∀ t ∈ Icc (0 : ℝ) 1,
        Q t ∈ complementFrameDomain E a ∩ complementFrameDomain E b ∧
        χa =ᶠ[𝓝 (Q t)] (fun _ => 1) ∧ χb =ᶠ[𝓝 (Q t)] (fun _ => 1) ∧
        ψa (Q t) = 1 ∧ ψb (Q t) = 1) →
      Q 1 = Q 0 →
      let g := actualNormTransitionGroup E a b (Q 0)
      curveHolonomy (𝓡 4) (plateauMatrix E b χb ψb A) hB hBs Q hQ =
        g * curveHolonomy (𝓡 4) (plateauMatrix E a χa ψa A) hA hAs Q hQ * g⁻¹
end KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame

namespace KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame
open Lean Elab Command
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open scoped _root_.Topology ContDiff Manifold Bundle Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
universe v9
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{v9} d G)
local notation "P" => ASDGeometry.Complement G
open private restrictedFrame complementFrameDomain complementFrameDomain_open
  restrictedFrame_inverse_smoothAt originalFiberSmooth from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
-- Append inside B2853NativeDeterminantFrame, preserving the original E/G.
open private operatorFromColumns operatorFromColumns_basis recoverAdjoint
  recoverAdjoint_endInclusion model_endInclusion_value from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

private abbrev Adj := ASDAdjoint.AdjointModel

def normalizedActualAdjointFrame (a q : P) :
    ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] Adj :=
  AdjointUnitaryConjugation.adjointConjugation E q (restrictedFrame E a q)

private theorem normalizedActualAdjoint_read_smoothAt
    (J : ASDAdjoint.Geometry E) (a q : P) (hq : q ∈ complementFrameDomain E a)
    (T : ASDAdjoint.Section E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Adj)) ∞
      (fun x => (⟨x,T x⟩ : TotalSpace Adj (ASDAdjoint.Fiber E))) q →
    ContMDiffAt (𝓡 4) 𝓘(ℝ,Adj) ∞ (fun x => normalizedActualAdjointFrame E a x (T x)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hT
  let C (x : P) (i : Fin 2) := restrictedFrame E a x
    (ASDAdjoint.AdjointFiber.toEnd (E.Fiber x) (T x)
      ((restrictedFrame E a x).symm (coordinateBasis₂ i)))
  have hIncl := J.inclusion_smooth.contMDiffAt.comp q hT
  have hCM : ContMDiffAt (𝓡 4) 𝓘(ℝ,Fin 2 → SU2Model) ∞ C q := by
    apply contMDiffAt_pi_space.mpr
    intro i
    have hi := restrictedFrame_inverse_smoothAt E a q hq
      (fun _ => coordinateBasis₂ i) contMDiffAt_const
    have he := hIncl.clm_bundle_apply hi
    let t : TotalSpace SU2Model E.Fiber :=
      ⟨q,ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (T q)
        ((restrictedFrame E a q).symm (coordinateBasis₂ i))⟩
    let U := (Bundle.TotalSpace.proj : TotalSpace SU2Model E.Fiber → P) ⁻¹' complementFrameDomain E a
    have hu : IsOpen U := (complementFrameDomain_open E a).preimage
      (FiberBundle.continuous_proj SU2Model E.Fiber)
    have ht : t ∈ U := hq
    have hFrame := ((original_normalized_forward_total_smoothOn E a) t ht).contMDiffAt (hu.mem_nhds ht)
    exact (hFrame.comp q he).snd
  have hr := recoverAdjoint.contMDiff.contMDiffAt.comp q
    (operatorFromColumns.contMDiff.contMDiffAt.comp q hCM)
  apply hr.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro x
  have hEq : operatorFromColumns (C x) =
      ASDAdjoint.AdjointFiber.endInclusion SU2Model (normalizedActualAdjointFrame E a x (T x)) := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
    intro i
    change operatorFromColumns (C x) (EuclideanSpace.basisFun (Fin 2) ℂ i) = _
    rw [operatorFromColumns_basis,model_endInclusion_value]
    have hv := congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E x
      (restrictedFrame E a x)) (T x)
    simpa [C,coordinateBasis₂,normalizedActualAdjointFrame,ASDAdjoint.conjugateInFrame] using
      (congrFun (congrArg DFunLike.coe hv) (coordinateBasis₂ i)).symm
  simp only [Function.comp_apply]
  rw [hEq,recoverAdjoint_endInclusion]

/-- Invert a genuine local CLM transition relative to the original J bundle
atlas. No arbitrary matrix coordinates or replacement adjoint bundle. -/
theorem normalizedActualAdjoint_inverse_smoothAt
    (J : ASDAdjoint.Geometry E) (a q : P) (hq : q ∈ complementFrameDomain E a) (f : P → Adj) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiffAt (𝓡 4) 𝓘(ℝ,Adj) ∞ f q →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Adj)) ∞
      (fun x => (⟨x,(normalizedActualAdjointFrame E a x).symm (f x)⟩ :
        TotalSpace Adj (ASDAdjoint.Fiber E))) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hf
  let e := trivializationAt Adj (ASDAdjoint.Fiber E) q
  have hq' : q ∈ e.baseSet := mem_baseSet_trivializationAt Adj (ASDAdjoint.Fiber E) q
  let L (x : P) : Adj →L[ℝ] Adj :=
    (normalizedActualAdjointFrame E a x).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (e.symmL ℝ x)
  let Equ (x : P) (hx : x ∈ e.baseSet) : Adj ≃L[ℝ] Adj :=
    (e.continuousLinearEquivAt ℝ x hx).symm.trans
      (normalizedActualAdjointFrame E a x).toContinuousLinearEquiv
  have hEq (x : P) (hx : x ∈ e.baseSet) :
      (Equ x hx : Adj →L[ℝ] Adj) = L x := by
    ext z
    simp [Equ,L,Trivialization.symmL_apply,hx]
  have hL : ContMDiffAt (𝓡 4) 𝓘(ℝ,Adj →L[ℝ] Adj) ∞ L q := by
    apply contMDiffAt_clm_apply_iff.mpr
    intro z
    have he : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ,Adj)) ((𝓡 4).prod 𝓘(ℝ,Adj)) ∞
      e.toOpenPartialHomeomorph.symm (q,z) :=
      e.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (e.mem_target.mpr hq'))
    have hs := he.comp q (contMDiffAt_id.prodMk (contMDiffAt_const (c := z)))
    have hsection : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Adj)) ∞
        (fun x => (⟨x,e.symmL ℝ x z⟩ : TotalSpace Adj (ASDAdjoint.Fiber E))) q := by
      apply hs.congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds hq'] with x hx
      rw [e.symmL_apply hx]
      simpa only [Function.comp_apply,id_eq] using e.mk_symm hx z
    exact normalizedActualAdjoint_read_smoothAt E J a q hq (fun x => e.symmL ℝ x z) hsection
  have hinv := (contDiffAt_map_inverse (n := ∞) (Equ q hq')).contMDiffAt
  rw [hEq q hq'] at hinv
  have heval := (hinv.comp q hL).clm_apply hf
  let X := fun x => (x,(L x).inverse (f x))
  have hX := contMDiffAt_id.prodMk heval
  have hXq : X q ∈ e.target := e.mem_target.mpr hq'
  have hs := (e.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hXq)).comp q hX
  apply hs.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq'] with x hx
  have ht : (L x).inverse (f x) =
      (e.continuousLinearEquivAt ℝ x hx) ((normalizedActualAdjointFrame E a x).symm (f x)) := by
    rw [← hEq x hx,ContinuousLinearMap.inverse_equiv]
    rfl
  symm
  change e.toOpenPartialHomeomorph.symm (x,(L x).inverse (f x)) = _
  rw [ht]
  let z := (normalizedActualAdjointFrame E a x).symm (f x)
  let τ := e.continuousLinearEquivAt ℝ x hx
  change e.toOpenPartialHomeomorph.symm (x,τ z) = ⟨x,z⟩
  calc
    _ = ⟨x,τ.symm (τ z)⟩ :=
      e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) x hx (τ z)
    _ = _ := by rw [τ.symm_apply_apply]


private def matrixOfNativeEnd (T : ASDAdjoint.EndModel) : Matrix2 :=
  LinearMap.toMatrix coordinateBasis₂.toBasis coordinateBasis₂.toBasis T.toLinearMap

private theorem matrixOfNativeEnd_entry (T : ASDAdjoint.EndModel) (i j : Fin 2) :
    matrixOfNativeEnd T i j = (T (coordinateBasis₂ j)) i := by
  simp [matrixOfNativeEnd, LinearMap.toMatrix_apply, coordinateBasis₂,
    EuclideanSpace.basisFun_repr]

private theorem matrixOfNativeEnd_mul (T U : ASDAdjoint.EndModel) :
    matrixOfNativeEnd (T * U) = matrixOfNativeEnd T * matrixOfNativeEnd U := by
  exact LinearMap.toMatrix_mul coordinateBasis₂.toBasis T.toLinearMap U.toLinearMap

private theorem modelMatrixOfNormalizedAdjoint_injective :
    Function.Injective ASDAdjoint.modelMatrix := by
  intro T U h
  apply Subtype.ext
  apply ContinuousLinearMap.coe_injective
  apply coordinateBasis₂.toBasis.ext
  intro j
  apply WithLp.ofLp_injective 2
  funext i
  exact congrArg (fun k : Matrix2 => k i j) h

/-- Actual change of the native raising map reads exactly the same group matrix
that acted on the based loop tuple. -/
theorem normalizedActualAdjoint_transition_is_actual_matrix_conjugation
    (a b q : P) (T : Adj) :
    let g := actualNormTransitionGroup E a b q
    ASDAdjoint.modelMatrix
      (normalizedActualAdjointFrame E b q ((normalizedActualAdjointFrame E a q).symm T)) =
      (g : Matrix2) * ASDAdjoint.modelMatrix T * (g⁻¹ : SU2) := by
  intro g
  let U := ((restrictedFrame E a q).symm.trans (restrictedFrame E b q)).toContinuousLinearEquiv
  let L := U.toContinuousLinearMap
  let R := U.symm.toContinuousLinearMap
  have hg : matrixOfNativeEnd L = (g : Matrix2) := by
    ext i j
    rw [matrixOfNativeEnd_entry]
    rfl
  have hI : matrixOfNativeEnd L * matrixOfNativeEnd R = (1 : Matrix2) := by
    rw [← matrixOfNativeEnd_mul]
    have he : L * R = (1 : ASDAdjoint.EndModel) := by
      apply ContinuousLinearMap.ext
      intro x
      change U (U.symm x) = x
      exact U.apply_symm_apply x
    rw [he]
    ext i j
    rw [matrixOfNativeEnd_entry]
    simp [coordinateBasis₂,EuclideanSpace.basisFun_apply,PiLp.single_apply,eq_comm,Matrix.one_apply]
  have hInv : matrixOfNativeEnd R = ((g⁻¹ : SU2) : Matrix2) := by
    rw [hg] at hI
    have hLeft : ((g⁻¹ : SU2) : Matrix2) * (g : Matrix2) = 1 := by
      change ((g⁻¹ * g : SU2) : Matrix2) = 1
      simp
    calc
      matrixOfNativeEnd R = (((g⁻¹ : SU2) : Matrix2) * (g : Matrix2)) * matrixOfNativeEnd R := by
        rw [hLeft,one_mul]
      _ = _ := by rw [mul_assoc,hI,mul_one]
  have hT (Y : Adj) : ASDAdjoint.modelMatrix Y =
      matrixOfNativeEnd (ASDAdjoint.AdjointFiber.toEnd SU2Model Y) := by
    ext i j
    rw [matrixOfNativeEnd_entry]
    rfl
  have h := congrFun (AdjointUnitaryConjugation.adjointConjugation_transition_full_value
    E q (restrictedFrame E a q) (restrictedFrame E b q)) T
  rw [hT,hT]
  change matrixOfNativeEnd (ASDAdjoint.AdjointFiber.toEnd SU2Model
    (AdjointUnitaryConjugation.adjointConjugation E q (restrictedFrame E b q)
      ((AdjointUnitaryConjugation.adjointConjugation E q (restrictedFrame E a q)).symm T))) = _
  rw [h]
  change matrixOfNativeEnd (L * ASDAdjoint.AdjointFiber.toEnd SU2Model T * R) = _
  rw [matrixOfNativeEnd_mul,matrixOfNativeEnd_mul,hg,hInv]

theorem the_same_diagonal_Φ_value_descends_to_the_same_actual_base_fiber
    {m : ℕ} (Φ : (Fin m → SU2) → Adj)
    (hΦ : ∀ (g : SU2) (z : Fin m → SU2),
      ASDAdjoint.modelMatrix (Φ (fun i => g * z i * g⁻¹)) =
        (g : Matrix2) * ASDAdjoint.modelMatrix (Φ z) * (g⁻¹ : SU2))
    (a b q : P) (A B : Fin m → SU2)
    (h : ∀ i, let g := actualNormTransitionGroup E a b q; B i = g * A i * g⁻¹) :
    (normalizedActualAdjointFrame E a q).symm (Φ A) =
      (normalizedActualAdjointFrame E b q).symm (Φ B) := by
  let g := actualNormTransitionGroup E a b q
  have htu : B = fun i => g * A i * g⁻¹ := funext h
  apply (normalizedActualAdjointFrame E b q).injective
  rw [(normalizedActualAdjointFrame E b q).apply_symm_apply]
  apply modelMatrixOfNormalizedAdjoint_injective
  rw [normalizedActualAdjoint_transition_is_actual_matrix_conjugation, htu, hΦ]


theorem independently_frozen_native_adjoint_leaf_1 :
    ∀ (J : ASDAdjoint.Geometry E) (a q : P) (hq : q ∈ complementFrameDomain E a) (f : P → Adj),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiffAt (𝓡 4) 𝓘(ℝ,Adj) ∞ f q →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Adj)) ∞
      (fun x => (⟨x,(normalizedActualAdjointFrame E a x).symm (f x)⟩ :
        TotalSpace Adj (ASDAdjoint.Fiber E))) q := by
  exact @normalizedActualAdjoint_inverse_smoothAt K d G E
#print axioms normalizedActualAdjoint_inverse_smoothAt
#print axioms independently_frozen_native_adjoint_leaf_1
theorem independently_frozen_native_adjoint_leaf_2 :
    ∀ (a b q : P) (T : Adj),
    let g := actualNormTransitionGroup E a b q
    ASDAdjoint.modelMatrix
      (normalizedActualAdjointFrame E b q ((normalizedActualAdjointFrame E a q).symm T)) =
      (g : Matrix2) * ASDAdjoint.modelMatrix T * (g⁻¹ : SU2) := by
  exact @normalizedActualAdjoint_transition_is_actual_matrix_conjugation K d G E
#print axioms normalizedActualAdjoint_transition_is_actual_matrix_conjugation
#print axioms independently_frozen_native_adjoint_leaf_2
theorem independently_frozen_native_adjoint_leaf_3 :
    ∀ {m : ℕ} (Φ : (Fin m → SU2) → Adj)
    (hΦ : ∀ (g : SU2) (z : Fin m → SU2),
      ASDAdjoint.modelMatrix (Φ (fun i => g * z i * g⁻¹)) =
        (g : Matrix2) * ASDAdjoint.modelMatrix (Φ z) * (g⁻¹ : SU2))
    (a b q : P) (A B : Fin m → SU2)
    (h : ∀ i, let g := actualNormTransitionGroup E a b q; B i = g * A i * g⁻¹),
    (normalizedActualAdjointFrame E a q).symm (Φ A) =
      (normalizedActualAdjointFrame E b q).symm (Φ B) := by
  exact @the_same_diagonal_Φ_value_descends_to_the_same_actual_base_fiber K d G E
#print axioms the_same_diagonal_Φ_value_descends_to_the_same_actual_base_fiber
#print axioms independently_frozen_native_adjoint_leaf_3

run_cmd do
  let rows : List (Name × Name) := [(``normalizedActualAdjoint_read_smoothAt, ``AdjointUnitaryConjugation.adjointConjugation_full_value),
    (``normalizedActualAdjoint_read_smoothAt, ``recoverAdjoint_endInclusion),
    (``normalizedActualAdjoint_inverse_smoothAt, ``normalizedActualAdjoint_read_smoothAt),
    (``normalizedActualAdjoint_inverse_smoothAt, ``contDiffAt_map_inverse),
    (``normalizedActualAdjoint_transition_is_actual_matrix_conjugation, ``AdjointUnitaryConjugation.adjointConjugation_transition_full_value),
    (``the_same_diagonal_Φ_value_descends_to_the_same_actual_base_fiber, ``normalizedActualAdjoint_transition_is_actual_matrix_conjugation)]
  for (actual,parent) in rows do
    let some ci := (← getEnv).find? actual | throwError "missing true adjoint chart proof"
    let some e := ci.value? (allowOpaque := true) | throwError "missing true adjoint chart proof body"
    let q := b2853NativeProofArity parent e
    unless q > 0 do throwError "missing actual normalized adjoint proof edge {actual} → {parent}"
    logInfo m!"B2853_NATIVE_ADJOINT_ACTUAL {actual} → {parent} maxargc={q}"

/-- Independently preserved original B2853 expected proposition. -/
def ExpectedOriginalB2853FrameAdjointInverse : Prop :=
  ∀ (J : ASDAdjoint.Geometry E) (a q : P) (hq : q ∈ complementFrameDomain E a) (f : P → Adj),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiffAt (𝓡 4) 𝓘(ℝ,Adj) ∞ f q →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Adj)) ∞
      (fun x => (⟨x,(normalizedActualAdjointFrame E a x).symm (f x)⟩ :
        TotalSpace Adj (ASDAdjoint.Fiber E))) q

/-- Independently preserved original B2853 expected proposition. -/
def ExpectedOriginalB2853FrameActualAdjointTransition : Prop :=
  ∀ (a b q : P) (T : Adj),
    let g := actualNormTransitionGroup E a b q
    ASDAdjoint.modelMatrix
      (normalizedActualAdjointFrame E b q ((normalizedActualAdjointFrame E a q).symm T)) =
      (g : Matrix2) * ASDAdjoint.modelMatrix T * (g⁻¹ : SU2)

/-- Independently preserved original B2853 expected proposition. -/
def ExpectedOriginalB2853FrameSameDiagonalFibre : Prop :=
  ∀ {m : ℕ} (Φ : (Fin m → SU2) → Adj)
    (hΦ : ∀ (g : SU2) (z : Fin m → SU2),
      ASDAdjoint.modelMatrix (Φ (fun i => g * z i * g⁻¹)) =
        (g : Matrix2) * ASDAdjoint.modelMatrix (Φ z) * (g⁻¹ : SU2))
    (a b q : P) (A B : Fin m → SU2)
    (h : ∀ i, let g := actualNormTransitionGroup E a b q; B i = g * A i * g⁻¹),
    (normalizedActualAdjointFrame E a q).symm (Φ A) =
      (normalizedActualAdjointFrame E b q).symm (Φ B)
end KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame

end
end B2853OwnedNativeBlock2

section B2853OwnedNativeBlock3

noncomputable section
open Set Function Filter unitInterval
open scoped _root_.Topology ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.FullContracts20261013
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport

open private quaternion readQuaternion quaternion_mem_su2 original_su2_read_inverse
  quaternion_smooth_and_deriv from
  KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates

private abbrev Coord := EuclideanSpace ℝ (Fin 4)

/-- A closed bounded set in the real quaternion carrier, without any extra
compactness axiom for the matrix representation. -/
theorem original_matrix_SU2_is_compact :
    IsCompact (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) := by
  let U := (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2)
  let W := Metric.sphere (0 : Coord) 1
  have hq : Continuous (quaternion : Coord → Matrix2) :=
    quaternion_smooth_and_deriv.1.continuous
  have hEq : quaternion '' W = U := by
    ext g
    constructor
    · rintro ⟨q,hq',rfl⟩
      exact quaternion_mem_su2 q (by simpa [W,Metric.mem_sphere,dist_zero_right] using hq')
    · intro hg
      obtain ⟨hn,hm⟩ := original_su2_read_inverse g hg
      exact ⟨readQuaternion g,by simpa [W,Metric.mem_sphere,dist_zero_right] using hn,hm⟩
  change IsCompact U
  rw [← hEq]
  exact (isCompact_sphere (0 : Coord) 1).image hq

theorem actual_equivariant_tuple_value_has_an_attained_uniform_fiber_bound
    {m : ℕ} (Φ : (Fin m → SU2) → ASDAdjoint.AdjointModel) (hΦ : Continuous Φ) :
    ∃ g₀ : Fin m → SU2, ∀ g : Fin m → SU2, ‖Φ g‖ ≤ ‖Φ g₀‖ := by
  letI : CompactSpace SU2 := isCompact_iff_compactSpace.mp original_matrix_SU2_is_compact
  have hC : IsCompact (Set.univ : Set (Fin m → SU2)) := isCompact_univ
  obtain ⟨g₀,_,hmax⟩ := hC.exists_isMaxOn Set.univ_nonempty hΦ.norm.continuousOn
  exact ⟨g₀,fun g => hmax (Set.mem_univ g)⟩


open Lean Elab Command
private partial def geometryProofCall (n : Name) (e : Expr) : Nat :=
  let here := if e.getAppFn.isConstOf n then e.getAppNumArgs else 0
  let child := match e with
    | .app f a => max (geometryProofCall n f) (geometryProofCall n a)
    | .lam _ t b _ | .forallE _ t b _ => max (geometryProofCall n t) (geometryProofCall n b)
    | .letE _ t v b _ => max (geometryProofCall n t) (max (geometryProofCall n v) (geometryProofCall n b))
    | .mdata _ b | .proj _ _ b => geometryProofCall n b
    | _ => 0
  max here child
-- A nullary theorem is genuinely used only when its actual constant appears
-- in the original checked kernel expression. Zero is not interchangeable
-- with a missing non-nullary application.
private partial def geometryProofUsesClosedConst (n : Name) (e : Expr) : Bool :=
  e.isConstOf n || (match e with
    | .app f a => geometryProofUsesClosedConst n f || geometryProofUsesClosedConst n a
    | .lam _ t b _ | .forallE _ t b _ =>
        geometryProofUsesClosedConst n t || geometryProofUsesClosedConst n b
    | .letE _ t v b _ =>
        geometryProofUsesClosedConst n t || geometryProofUsesClosedConst n v ||
          geometryProofUsesClosedConst n b
    | .mdata _ b | .proj _ _ b => geometryProofUsesClosedConst n b
    | _ => false)
run_cmd do
  let rows : List (Name × Name) := [(``original_matrix_SU2_is_compact, ``quaternion_mem_su2),
    (``original_matrix_SU2_is_compact, ``original_su2_read_inverse),
    (``actual_equivariant_tuple_value_has_an_attained_uniform_fiber_bound, ``original_matrix_SU2_is_compact)]
  for (actual,parent) in rows do
    let some info := (← getEnv).find? actual | throwError "missing exact B2853 physical target"
    let some val := info.value? (allowOpaque := true) | throwError "missing exact kernel value"
    let a := geometryProofCall parent val
    let used := if parent == ``original_matrix_SU2_is_compact then
      a == 0 && geometryProofUsesClosedConst parent val
      else a > 0
    unless used do throwError "missing actual B2853 call {actual} -> {parent}"
    logInfo m!"B2853_NATIVE_COMPACT_LOOP_ACTUAL {actual} -> {parent} maxargc={a}"
theorem independently_frozen_matrix_su2_compact :
    IsCompact (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) := by
  exact @original_matrix_SU2_is_compact
#print axioms independently_frozen_matrix_su2_compact

theorem independently_frozen_attained_tuple_bound :
    ∀ {m : ℕ} (Φ : (Fin m → SU2) → ASDAdjoint.AdjointModel) (hΦ : Continuous Φ),
      ∃ g₀ : Fin m → SU2, ∀ g : Fin m → SU2, ‖Φ g‖ ≤ ‖Φ g₀‖ := by
  exact @actual_equivariant_tuple_value_has_an_attained_uniform_fiber_bound
#print axioms independently_frozen_attained_tuple_bound


def ExpectedOriginalB2853MatrixSu2Compact : Prop :=
  IsCompact (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2)


def ExpectedOriginalB2853CompactTupleMaximum : Prop :=
  ∀ {m : ℕ} (Φ : (Fin m → SU2) → ASDAdjoint.AdjointModel) (hΦ : Continuous Φ),
      ∃ g₀ : Fin m → SU2, ∀ g : Fin m → SU2, ‖Φ g‖ ≤ ‖Φ g₀‖

end KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport

noncomputable section
open Set Function Filter Bundle Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.B2853ActualLoopImageCutoffs

open private exists_compact_plateau_in_open from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue

/-- Finish the actual two nested cutoffs from the whole genuine loop image.
The inner cutoff is supported where all normalized column sections have a
germ equal to their uncut column. Neither cutoff changes the gauge matrix. -/
theorem the_whole_actual_compact_loop_image_has_two_nested_smooth_cutoffs
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (Z U : Set P), IsCompact Z → IsOpen U → Z ⊆ U →
      ∃ χ ψ : P → ℝ,
        HasCompactSupport χ ∧ HasCompactSupport ψ ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ ∧
        tsupport χ ⊆ U ∧ tsupport ψ ⊆ U ∩ interior {q | χ q = 1} ∧
        ∀ q ∈ Z, ψ q = 1 := by
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro Z U hZ hU hZU
  obtain ⟨H,χ,hH,hHU,_,hχ,hχH,hχOne⟩ :=
    exists_compact_plateau_in_open G Z U hZ hU hZU
  let V : Set P := U ∩ interior {q | χ q = 1}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hZV : Z ⊆ V := by
    intro q hq
    exact ⟨hZU hq,mem_interior_iff_mem_nhds.mpr (hχOne q hq)⟩
  obtain ⟨L,ψ,hL,hLV,_,hψ,hψL,hψOne⟩ :=
    exists_compact_plateau_in_open G Z V hZ hV hZV
  exact ⟨χ,ψ,hH.of_isClosed_subset isClosed_closure hχH,
    hL.of_isClosed_subset isClosed_closure hψL,hχ,hψ,hχH.trans hHU,hψL.trans hLV,
    fun q hq => (hψOne q hq).self_of_nhds⟩


open Lean Elab Command
private partial def geometryProofCall (n : Name) (e : Expr) : Nat :=
  let here := if e.getAppFn.isConstOf n then e.getAppNumArgs else 0
  let child := match e with
    | .app f a => max (geometryProofCall n f) (geometryProofCall n a)
    | .lam _ t b _ | .forallE _ t b _ => max (geometryProofCall n t) (geometryProofCall n b)
    | .letE _ t v b _ => max (geometryProofCall n t) (max (geometryProofCall n v) (geometryProofCall n b))
    | .mdata _ b | .proj _ _ b => geometryProofCall n b
    | _ => 0
  max here child
run_cmd do
  let rows : List (Name × Name) := [(``the_whole_actual_compact_loop_image_has_two_nested_smooth_cutoffs, ``exists_compact_plateau_in_open)]
  for (actual,parent) in rows do
    let some info := (← getEnv).find? actual | throwError "missing exact B2853 physical target"
    let some val := info.value? (allowOpaque := true) | throwError "missing exact kernel value"
    let a := geometryProofCall parent val
    unless a > 0 do throwError "missing actual B2853 call {actual} -> {parent}"
    logInfo m!"B2853_NATIVE_COMPACT_LOOP_ACTUAL {actual} -> {parent} maxargc={a}"
theorem independently_frozen_true_nested_cutoffs :
    ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
      let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (Z U : Set P), IsCompact Z → IsOpen U → Z ⊆ U →
      ∃ χ ψ : P → ℝ,
        HasCompactSupport χ ∧ HasCompactSupport ψ ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ ∧
        tsupport χ ⊆ U ∧ tsupport ψ ⊆ U ∩ interior {q | χ q = 1} ∧
        ∀ q ∈ Z, ψ q = 1 := by
  exact @the_whole_actual_compact_loop_image_has_two_nested_smooth_cutoffs
#print axioms independently_frozen_true_nested_cutoffs


def ExpectedOriginalB2853TrueNestedCutoffs : Prop :=
    ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
      let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (Z U : Set P), IsCompact Z → IsOpen U → Z ⊆ U →
      ∃ χ ψ : P → ℝ,
        HasCompactSupport χ ∧ HasCompactSupport ψ ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ ∧
        tsupport χ ⊆ U ∧ tsupport ψ ⊆ U ∩ interior {q | χ q = 1} ∧
        ∀ q ∈ Z, ψ q = 1

end KnotHolonomy.ProofExecution20261113.B2853ActualLoopImageCutoffs

noncomputable section
open Set Filter Bundle Manifold unitInterval
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped _root_.Topology ContDiff Manifold Bundle Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.B2853NativeMovingLoops

private abbrev P4 := Model 4
private abbrev C4 := P4 × ℝ
private abbrev I4T := 𝓘(ℝ, C4)

private theorem native_slice_tangent
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (Q : C4 → ASDGeometry.Complement G) (x : P4) (t : ℝ),
      MDifferentiableAt I4T (𝓡 4) Q (x,t) →
      realCurveTangent (𝓡 4) (fun s => Q (x,s)) t =
        mfderiv I4T (𝓡 4) Q (x,t)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x,t)).symm (0,1)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Q x t hQ
  let L : ℝ → C4 := fun s => (x,s)
  have hL : HasFDerivAt L ((0 : ℝ →L[ℝ] P4).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
    (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
  change mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (Q ∘ L) t
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = _
  rw [mfderiv_comp t hQ hL.hasMFDerivAt.mdifferentiableAt, hL.hasMFDerivAt.mfderiv]
  rfl

/-- Actual 4D moving loops, with the precise unit real time tangent. Smooth on
the genuine open parameter/curve domain, regardless of the unused off-domain read.
No holonomy smoothness is requested of the input. -/
theorem the_same_original_four_dimensional_loops_have_smooth_actual_holonomy_parameters
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A : TangentMatrixForm (𝓡 4) (M := ASDGeometry.Complement G))
      (hLie : ∀ q v, A q v ∈ su2)
      (hA : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => A z.proj z.snd))
      (U : Set P4) (W : Set C4) (Q : C4 → ASDGeometry.Complement G)
      (hCurves : ∀ x, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun t => Q (x,t))),
      IsOpen U → IsOpen W → U ×ˢ Icc (0 : ℝ) 1 ⊆ W → ContMDiffOn I4T (𝓡 4) ∞ Q W →
      let B := fun x => curveCoefficientPath (𝓡 4) A hA (fun t => Q (x,t)) (hCurves x)
      ContDiffOn ℝ ∞ B U ∧
        ContDiffOn ℝ ∞ (fun x => (curveHolonomy (𝓡 4) A hLie hA (fun t => Q (x,t)) (hCurves x) :
          Matrix2)) U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro A hLie hA U W Q hCurves hU hW hUW hQ B
  let tt (p : C4) : TangentBundle I4T C4 :=
    ⟨p,(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (0,1)⟩
  have ht : ContMDiff I4T I4T.tangent ∞ tt :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  let f : C4 → Matrix2 := fun p => let z := tangentMap I4T (𝓡 4) Q (tt p)
    A z.proj z.snd
  let W' : Set (TangentBundle I4T C4) :=
    (Bundle.TotalSpace.proj : TangentBundle I4T C4 → C4) ⁻¹' W
  have hW' : IsOpen W' := hW.preimage (FiberBundle.continuous_proj C4 (TangentSpace I4T))
  have hUnique : UniqueMDiffOn I4T W := hW.uniqueMDiffOn
  have hWithin : ContMDiffOn I4T.tangent (𝓡 4).tangent ∞
      (tangentMapWithin I4T (𝓡 4) Q W) W' :=
    hQ.contMDiffOn_tangentMapWithin (by simp) hUnique
  have hfs : ContDiffOn ℝ ∞ f W := by
    intro p hp
    have hp' : tt p ∈ W' := hp
    have hw := (hWithin (tt p) hp').contMDiffAt (hW'.mem_nhds hp')
    have hT : ContMDiffAt I4T.tangent (𝓡 4).tangent ∞
        (tangentMap I4T (𝓡 4) Q) (tt p) := by
      apply hw.congr_of_eventuallyEq
      filter_upwards [hW'.mem_nhds hp'] with v hv
      have hv' : v.proj ∈ W := hv
      have hq := ((hQ v.proj hv').contMDiffAt (hW.mem_nhds hv')).mdifferentiableAt (by simp)
      exact (tangentMapWithin_eq_tangentMap (p := v) (hUnique _ hv') hq).symm
    exact ((hA.contMDiffAt.comp (tt p) hT).comp p ht.contMDiffAt).contDiffAt.contDiffWithinAt
  have hsame (x : P4) (hx : x ∈ U) (t : I) : B x t = f (x,t.val) := by
    have hp : (x,t.val) ∈ W := hUW ⟨hx,t.property⟩
    have hq := ((hQ _ hp).contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp)
    change A (Q (x,t.val)) (realCurveTangent (𝓡 4) (fun r => Q (x,r)) t.val) =
      A (Q (x,t.val)) (mfderiv I4T (𝓡 4) Q (x,t.val) (tt (x,t.val)).snd)
    rw [native_slice_tangent Q x t.val hq]
  have hB : ContDiffOn ℝ ∞ B U :=
    OriginalSmoothMatrixTransportHasItsActualParametricTimePath.the_actual_compact_time_family_has_its_same_smooth_parameter
      P4 Matrix2 U W f B hU hW hUW hfs hsame
  refine ⟨hB,?_⟩
  intro x hx
  have hsu : ∀ x t, B x t ∈ su2 := fun x t => hLie _ _
  exact (nonflatMatrixHolonomy_contDiffAt B hsu ((hB x hx).contDiffAt (hU.mem_nhds hx))).contDiffWithinAt


open Lean Elab Command
private partial def geometryProofCall (n : Name) (e : Expr) : Nat :=
  let here := if e.getAppFn.isConstOf n then e.getAppNumArgs else 0
  let child := match e with
    | .app f a => max (geometryProofCall n f) (geometryProofCall n a)
    | .lam _ t b _ | .forallE _ t b _ => max (geometryProofCall n t) (geometryProofCall n b)
    | .letE _ t v b _ => max (geometryProofCall n t) (max (geometryProofCall n v) (geometryProofCall n b))
    | .mdata _ b | .proj _ _ b => geometryProofCall n b
    | _ => 0
  max here child
run_cmd do
  let rows : List (Name × Name) := [(``the_same_original_four_dimensional_loops_have_smooth_actual_holonomy_parameters, ``native_slice_tangent),
    (``the_same_original_four_dimensional_loops_have_smooth_actual_holonomy_parameters, ``OriginalSmoothMatrixTransportHasItsActualParametricTimePath.the_actual_compact_time_family_has_its_same_smooth_parameter),
    (``the_same_original_four_dimensional_loops_have_smooth_actual_holonomy_parameters, ``nonflatMatrixHolonomy_contDiffAt)]
  for (actual,parent) in rows do
    let some info := (← getEnv).find? actual | throwError "missing exact B2853 physical target"
    let some val := info.value? (allowOpaque := true) | throwError "missing exact kernel value"
    let a := geometryProofCall parent val
    unless a > 0 do throwError "missing actual B2853 call {actual} -> {parent}"
    logInfo m!"B2853_NATIVE_COMPACT_LOOP_ACTUAL {actual} -> {parent} maxargc={a}"
theorem independently_frozen_true_smooth_parametric_loop :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d},
      letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A : TangentMatrixForm (𝓡 4) (M := ASDGeometry.Complement G))
      (hLie : ∀ q v, A q v ∈ su2)
      (hA : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => A z.proj z.snd))
      (U : Set P4) (W : Set C4) (Q : C4 → ASDGeometry.Complement G)
      (hCurves : ∀ x, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun t => Q (x,t))),
      IsOpen U → IsOpen W → U ×ˢ Icc (0 : ℝ) 1 ⊆ W → ContMDiffOn I4T (𝓡 4) ∞ Q W →
      let B := fun x => curveCoefficientPath (𝓡 4) A hA (fun t => Q (x,t)) (hCurves x)
      ContDiffOn ℝ ∞ B U ∧
        ContDiffOn ℝ ∞ (fun x => (curveHolonomy (𝓡 4) A hLie hA (fun t => Q (x,t)) (hCurves x) :
          Matrix2)) U := by
  exact @the_same_original_four_dimensional_loops_have_smooth_actual_holonomy_parameters
#print axioms independently_frozen_true_smooth_parametric_loop


def ExpectedOriginalB2853ActualSmoothParametricLoops : Prop :=
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d},
      letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A : TangentMatrixForm (𝓡 4) (M := ASDGeometry.Complement G))
      (hLie : ∀ q v, A q v ∈ su2)
      (hA : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => A z.proj z.snd))
      (U : Set P4) (W : Set C4) (Q : C4 → ASDGeometry.Complement G)
      (hCurves : ∀ x, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun t => Q (x,t))),
      IsOpen U → IsOpen W → U ×ˢ Icc (0 : ℝ) 1 ⊆ W → ContMDiffOn I4T (𝓡 4) ∞ Q W →
      let B := fun x => curveCoefficientPath (𝓡 4) A hA (fun t => Q (x,t)) (hCurves x)
      ContDiffOn ℝ ∞ B U ∧
        ContDiffOn ℝ ∞ (fun x => (curveHolonomy (𝓡 4) A hLie hA (fun t => Q (x,t)) (hCurves x) :
          Matrix2)) U

end KnotHolonomy.ProofExecution20261113.B2853NativeMovingLoops

#print axioms KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport.original_matrix_SU2_is_compact
#print axioms KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport.actual_equivariant_tuple_value_has_an_attained_uniform_fiber_bound
#print axioms KnotHolonomy.ProofExecution20261113.B2853ActualLoopImageCutoffs.the_whole_actual_compact_loop_image_has_two_nested_smooth_cutoffs
#print axioms KnotHolonomy.ProofExecution20261113.B2853NativeMovingLoops.the_same_original_four_dimensional_loops_have_smooth_actual_holonomy_parameters

end
end
end
end B2853OwnedNativeBlock3


namespace KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame
open Lean Elab Command
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDSectors
universe v9
/-- ASCII entry for the stock contract-name grammar only. The exact original
    diagonal Φ proposition and original Unicode proof remain unchanged. -/
theorem the_same_diagonal_Phi_value_descends_to_the_same_actual_base_fiber :
∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{v9} d G),
  @KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame.ExpectedOriginalB2853FrameSameDiagonalFibre K d G E := by
  intro K d G E m Phi hPhi a b q A B h
  exact @the_same_diagonal_Φ_value_descends_to_the_same_actual_base_fiber K d G E m Phi hPhi a b q A B h

private partial def b2853FrameSurfaceNativeCall (n : Name) (e : Expr) : Nat :=
  let here := if e.getAppFn.isConstOf n then e.getAppNumArgs else 0
  let child := match e with
    | .app f a => max (b2853FrameSurfaceNativeCall n f) (b2853FrameSurfaceNativeCall n a)
    | .lam _ t b _ | .forallE _ t b _ => max (b2853FrameSurfaceNativeCall n t) (b2853FrameSurfaceNativeCall n b)
    | .letE _ t v b _ => max (b2853FrameSurfaceNativeCall n t)
        (max (b2853FrameSurfaceNativeCall n v) (b2853FrameSurfaceNativeCall n b))
    | .mdata _ b | .proj _ _ b => b2853FrameSurfaceNativeCall n b
    | _ => 0
  max here child

run_cmd do
  let some info := (← getEnv).find? ``the_same_diagonal_Phi_value_descends_to_the_same_actual_base_fiber | throwError "missing B2853 exact ASCII surface"
  let some val := info.value? (allowOpaque := true) | throwError "missing actual B2853 exact ASCII proof"
  let a := b2853FrameSurfaceNativeCall ``the_same_diagonal_Φ_value_descends_to_the_same_actual_base_fiber val
  unless a == 13 do throwError "B2853 exact ASCII name does not apply the same original diagonal native proof: {a}"
  logInfo m!"B2853_FORMAL_EXACT_ASCII_SURFACE_ACTUAL {a}"
end KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame
