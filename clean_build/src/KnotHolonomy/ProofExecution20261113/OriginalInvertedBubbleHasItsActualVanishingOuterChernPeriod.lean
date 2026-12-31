import KnotHolonomy.ProofExecution20261113.OriginalBubbleInfinityHasItsActualASDTailEnergy
import KnotHolonomy.ProofExecution20261113.OriginalFourDimensionalChernSimonsDifferential
import KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorChernDensityIsItsSameNormalizedASDEnergy

noncomputable section
open Set Filter MeasureTheory Matrix Metric
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V coordinateTwoSquare)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open KnotHolonomy.Dots.Development.SphereIntegration (sphereSurfaceMeasure)
open S4StereographicTransitionPositive (transition jacobian)
open scoped ContDiff BigOperators InnerProductSpace RealInnerProductSpace ENNReal _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalInvertedBubbleHasItsActualVanishingOuterChernPeriod

local notation "E4" => RoundS4CyclicGeometry.E4
local notation "σ₀" => (sphereSurfaceMeasure : Measure S3)
local instance : CompactSpace S3 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)

section OriginalOperatorRows
open scoped Matrix.Norms.L2Operator

/-- Literal same global physical-frame rows of B2174, not a continuity
hypothesis on its pointwise selected adjoint curvature field. -/
def OriginalGlobalRows (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V) : Prop :=
  let Am := fun k x => matrixRead (Av k x)
  let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
  (∀ k, ContDiff ℝ ∞ (Av k)) ∧
  ∀ y, (∀ k l, matrixRead (Fglobal y k l) = Fm k l y ∧ Fglobal y k l = -Fglobal y l k) ∧
    ∀ p : Fin 6, Fglobal y (pairFirst p) (pairSecond p) +
      Fglobal y (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0

open private matrixReadLinear from
  KnotHolonomy.ProofExecution20261113.OriginalBubbleInfinityHasItsActualASDTailEnergy
open private smoothToElementwise elementwise_derivative_eq_native from
  KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature

private theorem sourceOriginalMatrixSmooth (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V)
    (h : OriginalGlobalRows Av Fglobal) (k : Fin 4) :
    ContDiff ℝ ∞ (fun x => matrixRead (Av k x)) := by
  let L : V →L[ℝ] Matrix2 := matrixReadLinear.toContinuousLinearMap
  exact L.contDiff.comp (h.1 k)

end OriginalOperatorRows

/-- The actual B2174 inverted adjoint connection B, with the native
positive stereographic transition and the original order of slots. -/
def actualInvertedPotential (Av : Fin 4 → E4 → V) (i : Fin 4) (x : E4) : V :=
  ∑ j : Fin 4, jacobian x j i • Av j (transition x)

/-- The very same B2174 inverted curvature Gv, with both actual slot
Jacobian factors and the same globally read Fglobal. -/
def actualInvertedCurvature (Fglobal : E4 → Fin 4 → Fin 4 → V) (i j : Fin 4) (x : E4) : V :=
  ∑ k : Fin 4, ∑ l : Fin 4,
    (jacobian x k i * jacobian x l j) • Fglobal (transition x) k l

def actualInvertedMatrix (Av : Fin 4 → E4 → V) (i : Fin 4) (x : E4) : Matrix2 :=
  matrixRead (actualInvertedPotential Av i x)

def actualInvertedEnergy (Fglobal : E4 → Fin 4 → Fin 4 → V) (x : E4) : ℝ :=
  coordinateTwoSquare (fun i j => actualInvertedCurvature Fglobal i j x)

section LiteralAnnularReader
open scoped Matrix.Norms.Elementwise

local notation "b₄" => S4StereographicMetric.basis

/-- Literal derivative exterior slot in ExpectedWholeB2730, with b₄
definitional equal to the original EuclideanSpace.single i 1. -/
def actualAnnularDA (A : Fin 4 → E4 → Matrix2) (i j : Fin 4) (x : E4) : Matrix2 :=
  fderiv ℝ (A j) x (b₄ i) - fderiv ℝ (A i) x (b₄ j)

def actualAnnularF (A : Fin 4 → E4 → Matrix2) (i j : Fin 4) (x : E4) : Matrix2 :=
  actualAnnularDA A i j x + A i x * A j x - A j x * A i x

def alternatingTriple (U W Z : Matrix2) : Matrix2 :=
  U * W * Z + W * Z * U + Z * U * W - U * Z * W - Z * W * U - W * U * Z

def actualAnnularCS (A : Fin 4 → E4 → Matrix2) (i j k : Fin 4) (x : E4) : ℂ :=
  Matrix.trace (A i x * actualAnnularDA A j k x + A j x * actualAnnularDA A k i x +
    A k x * actualAnnularDA A i j x + (2 / 3 : ℂ) • alternatingTriple (A i x) (A j x) (A k x))

def actualAnnularDCS (A : Fin 4 → E4 → Matrix2) (x : E4) : ℂ :=
  fderiv ℝ (fun y => actualAnnularCS A 1 2 3 y) x (b₄ 0) -
  fderiv ℝ (fun y => actualAnnularCS A 0 2 3 y) x (b₄ 1) +
  fderiv ℝ (fun y => actualAnnularCS A 0 1 3 y) x (b₄ 2) -
  fderiv ℝ (fun y => actualAnnularCS A 0 1 2 y) x (b₄ 3)

/-- Exactly the ordered outward vector of the original B2730 annular reader. -/
def actualAnnularFlux (A : Fin 4 → E4 → Matrix2) (x : E4) (i : Fin 4) : ℂ :=
  (![actualAnnularCS A 1 2 3 x, -actualAnnularCS A 0 2 3 x,
      actualAnnularCS A 0 1 3 x, -actualAnnularCS A 0 1 2 x] : Fin 4 → ℂ) i

/-- Literal original B2730 log-sphere period at center 0, using its same
outward normal, Euclidean sphere parameter and native surface measure. -/
def actualOuterPeriodIntegrand (A : Fin 4 → E4 → Matrix2) (s : ℝ) (p : S3) : ℝ :=
  (Real.exp s)^3 * (∑ i : Fin 4, (p:E4) i *
    (actualAnnularFlux A (0 + Real.exp s • (p : E4)) i).re) / (8 * Real.pi^2)

def actualOuterPeriod (A : Fin 4 → E4 → Matrix2) (s : ℝ) : ℝ :=
  ∫ p : S3, actualOuterPeriodIntegrand A s p ∂σ₀

def ExpectedWholeB2772 : Prop :=
  ∀ (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V) (fEnergy : E4 → ℝ),
    OriginalGlobalRows Av Fglobal →
    (∀ y, coordinateTwoSquare (Fglobal y) = fEnergy y) →
    Integrable fEnergy (volume : Measure E4) →
    let B := actualInvertedMatrix Av
    let Gv := actualInvertedCurvature Fglobal
    let E := actualInvertedEnergy Fglobal
    (∀ i, ContDiffOn ℝ ∞ (B i) {x : E4 | x ≠ 0}) ∧
    (∀ x : E4, x ≠ 0 →
      (∀ i j, actualAnnularF B i j x = matrixRead (Gv i j x)) ∧
      (actualAnnularDCS B x).re / (8 * Real.pi^2) = E x / (4 * Real.pi^2)) ∧
    (∀ t : ℝ, 0 < t →
      IntegrableOn E {x : E4 | x ≠ 0 ∧ ‖x‖ < t⁻¹} (volume : Measure E4) ∧
      (∫ x in {x : E4 | x ≠ 0 ∧ ‖x‖ < t⁻¹}, E x ∂(volume : Measure E4)) =
        ∫ x in {x : E4 | t < ‖x‖}, fEnergy x ∂(volume : Measure E4)) ∧
    (∀ s : ℝ, Integrable (actualOuterPeriodIntegrand B s) σ₀) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s →
        |actualOuterPeriod B s| ≤ C * (Real.exp s)⁻¹ ^ 3) ∧
    Tendsto (actualOuterPeriod B) atTop (𝓝 0)

private theorem basis_read_is_original (i : Fin 4) :
    b₄ i = (EuclideanSpace.single i (1:ℝ) : E4) := by
  simp [S4StereographicMetric.basis]

private theorem cyclic_cs_uses_actual_curvature (A : Fin 4 → E4 → Matrix2) (i j k : Fin 4) (x : E4) :
    actualAnnularCS A i j k x =
      Matrix.trace (A i x * actualAnnularF A j k x + A j x * actualAnnularF A k i x +
        A k x * actualAnnularF A i j x -
        (1/3:ℂ) • alternatingTriple (A i x) (A j x) (A k x)) := by
  let C := alternatingTriple (A i x) (A j x) (A k x)
  have h :
      A i x * actualAnnularF A j k x + A j x * actualAnnularF A k i x + A k x * actualAnnularF A i j x =
        A i x * actualAnnularDA A j k x + A j x * actualAnnularDA A k i x +
          A k x * actualAnnularDA A i j x + C := by
    dsimp only [actualAnnularF, C, alternatingTriple]
    noncomm_ring
  rw [actualAnnularCS, h]
  apply congrArg Matrix.trace
  change _ + (2/3:ℂ) • C = _ + C - (1/3:ℂ) • C
  have hcoef : (2/3:ℂ) = 1 - 1/3 := by norm_num
  rw [hcoef,sub_smul,one_smul]
  abel


private theorem outer_original_transition_geometry (x : E4) (hx : x ≠ 0) :
    ‖transition x‖ = ‖x‖⁻¹ ∧
    ∀ i j : Fin 4, |jacobian x i j| ≤ (‖x‖⁻¹)^2 := by
  obtain ⟨_,_,_,hReg,_⟩ :=
    OriginalInfinityTransitionHasItsActualConformalJacobian.the_actual_infinity_transition_has_its_same_conformal_jacobian
  obtain ⟨_,hn,_,hI,_,_,_⟩ := hReg x hx
  refine ⟨hn,?_⟩
  intro i j
  let D := fderiv ℝ transition x
  have hUnit (k : Fin 4) : ‖b₄ k‖ = 1 := by
    simp [basis_read_is_original]
  have hp : ‖D (b₄ j)‖ ^ 2 = ((‖x‖ ^ 2)⁻¹)^2 := by
    simpa only [D,real_inner_self_eq_norm_sq,hUnit,one_pow,mul_one] using hI (b₄ j) (b₄ j)
  have hS : 0 ≤ (‖x‖ ^ 2)⁻¹ := by positivity
  have hDN : ‖D (b₄ j)‖ = (‖x‖ ^ 2)⁻¹ := by
    simpa only [Real.sqrt_sq (norm_nonneg (D (b₄ j))), Real.sqrt_sq hS] using
      congrArg Real.sqrt hp
  have hac (v : E4) : ⟪v,b₄ i⟫_ℝ = v i := by
    simp [basis_read_is_original,EuclideanSpace.inner_single_right]
  rw [(S4StereographicTransitionPositive.transition_derivative_positive x hx).2.2.1, ← hac]
  calc
    _ ≤ ‖D (b₄ j)‖ * ‖b₄ i‖ := abs_real_inner_le_norm _ _
    _ = _ := by rw [hDN,hUnit,mul_one,inv_pow]

private theorem inverted_adjoint_curvature_is_asd (Av : Fin 4 → E4 → V)
    (Fglobal : E4 → Fin 4 → Fin 4 → V) (h : OriginalGlobalRows Av Fglobal)
    (x : E4) (hx : x ≠ 0) :
    ∀ p : Fin 6, actualInvertedCurvature Fglobal (pairFirst p) (pairSecond p) x +
      actualInvertedCurvature Fglobal (pairFirst (complementaryPair p))
        (pairSecond (complementaryPair p)) x = 0 := by
  obtain ⟨_,_,_,hReg,_⟩ :=
    OriginalInfinityTransitionHasItsActualConformalJacobian.the_actual_infinity_transition_has_its_same_conformal_jacobian
  obtain ⟨_,_,_,_,hGram,_,_⟩ := hReg x hx
  have hR :=
    OriginalInfinityJacobianKeepsItsActualASDEnergy.the_actual_infinity_jacobian_keeps_its_same_asd_energy
      V x (Fglobal (transition x)) hx hGram (fun i j => ((h.2 (transition x)).1 i j).2)
  exact hR.2.2 (h.2 (transition x)).2

end LiteralAnnularReader

section OriginalOperatorBridge
open scoped Matrix.Norms.L2Operator
open private matrixReadLinear from
  KnotHolonomy.ProofExecution20261113.OriginalBubbleInfinityHasItsActualASDTailEnergy

private theorem read_inverted_potential (Av : Fin 4 → E4 → V) (i : Fin 4) (x : E4) :
    actualInvertedMatrix Av i x = ∑ j : Fin 4, jacobian x j i • matrixRead (Av j (transition x)) := by
  change matrixReadLinear (∑ j : Fin 4, jacobian x j i • Av j (transition x)) =
    ∑ j : Fin 4, jacobian x j i • matrixReadLinear (Av j (transition x))
  simp only [map_sum,map_smul]

private theorem read_inverted_curvature (Fglobal : E4 → Fin 4 → Fin 4 → V) (i j : Fin 4) (x : E4) :
    matrixRead (actualInvertedCurvature Fglobal i j x) =
      ∑ k : Fin 4, ∑ l : Fin 4,
        (jacobian x k i * jacobian x l j) • matrixRead (Fglobal (transition x) k l) := by
  change matrixReadLinear (∑ k : Fin 4, ∑ l : Fin 4,
      (jacobian x k i * jacobian x l j) • Fglobal (transition x) k l) = _
  simp only [map_sum,map_smul] ; rfl

private theorem original_inverted_matrix_curvature (Av : Fin 4 → E4 → V)
    (Fglobal : E4 → Fin 4 → Fin 4 → V) (h : OriginalGlobalRows Av Fglobal) :
    let B := actualInvertedMatrix Av
    (∀ i, ContDiffOn ℝ ∞ (B i) {x : E4 | x ≠ 0}) ∧
    ∀ x : E4, x ≠ 0 → ∀ i j,
      nativeMatrixCurvature B (fun a b => derivativeRow (B b) a) i j x =
        matrixRead (actualInvertedCurvature Fglobal i j x) := by
  intro B
  let W : Set E4 := {x : E4 | x ≠ 0}
  let Am : Fin 4 → E4 → Matrix2 := fun i x => matrixRead (Av i x)
  let C : Fin 4 → E4 → Matrix2 := fun i x =>
    ∑ a : Fin 4, jacobian x a i • Am a (transition x)
  have hW : IsOpen W := isOpen_ne
  obtain ⟨_,hT,_,_,_⟩ :=
    OriginalInfinityTransitionHasItsActualConformalJacobian.the_actual_infinity_transition_has_its_same_conformal_jacobian
  obtain ⟨hSmooth,hRead⟩ :=
    OriginalInfinityPullbackKeepsItsActualClassicalCurvature.the_actual_infinity_pullback_keeps_its_same_classical_curvature
      (Set.univ : Set E4) W Am isOpen_univ hW (fun _ hx => hx) (fun _ _ => Set.mem_univ _) hT
      (fun i => (sourceOriginalMatrixSmooth Av Fglobal h i).contDiffOn)
  have hBC : B = C := funext fun i => funext fun x => read_inverted_potential Av i x
  change (∀ i, ContDiffOn ℝ ∞ (B i) W) ∧ _
  constructor
  · rw [hBC]
    exact hSmooth
  · intro x hx i j
    rw [hBC,hRead x hx i j,read_inverted_curvature]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [((h.2 (transition x)).1 k l).1]

private theorem original_inverted_actual_tail (Av : Fin 4 → E4 → V)
    (Fglobal : E4 → Fin 4 → Fin 4 → V) (fEnergy : E4 → ℝ)
    (h : OriginalGlobalRows Av Fglobal) (hE : ∀ y, coordinateTwoSquare (Fglobal y) = fEnergy y)
    (hInt : Integrable fEnergy (volume : Measure E4)) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (actualInvertedEnergy Fglobal) {x : E4 | x ≠ 0 ∧ ‖x‖ < t⁻¹} (volume : Measure E4) ∧
    (∫ x in {x : E4 | x ≠ 0 ∧ ‖x‖ < t⁻¹}, actualInvertedEnergy Fglobal x ∂(volume : Measure E4)) =
      ∫ x in {x : E4 | t < ‖x‖}, fEnergy x ∂(volume : Measure E4) := by
  let Am : Fin 4 → E4 → Matrix2 := fun i x => matrixRead (Av i x)
  have hEq : (fun y => coordinateTwoSquare (Fglobal y)) = fEnergy := funext hE
  have hQ : IntegrableOn (fun y => coordinateTwoSquare (Fglobal y)) {x : E4 | t < ‖x‖} volume := by
    rw [hEq]
    exact hInt.integrableOn
  have result := OriginalBubbleInfinityHasItsActualASDTailEnergy.the_actual_bubble_infinity_has_its_same_asd_tail_energy
    t Am (fun i j x => Fglobal x i j) ht
    (fun i => (sourceOriginalMatrixSmooth Av Fglobal h i).contDiffOn) (fun y _ => h.2 y) hQ
  have rr := result.2.2 t le_rfl
  change IntegrableOn (actualInvertedEnergy Fglobal) {x : E4 | x ≠ 0 ∧ ‖x‖ < t⁻¹} volume ∧
    (∫ x in {x : E4 | x ≠ 0 ∧ ‖x‖ < t⁻¹}, actualInvertedEnergy Fglobal x) =
      ∫ x in {x : E4 | t < ‖x‖}, coordinateTwoSquare (Fglobal x) at rr
  simpa only [hEq] using rr

open private entriesOfOperator from
  KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature

private theorem original_operator_continuous_entry {f : E4 → Matrix2} (hf : Continuous f)
    (a b : Fin 2) : Continuous (fun x => f x a b) := by
  exact (continuous_apply b).comp ((continuous_apply a).comp (entriesOfOperator.continuous.comp hf))

private theorem original_global_curvature_entry_continuous (Av : Fin 4 → E4 → V)
    (Fglobal : E4 → Fin 4 → Fin 4 → V) (h : OriginalGlobalRows Av Fglobal)
    (i j : Fin 4) (a b : Fin 2) : Continuous (fun x => matrixRead (Fglobal x i j) a b) := by
  let A : Fin 4 → E4 → Matrix2 := fun i x => matrixRead (Av i x)
  have hA (i : Fin 4) : ContDiff ℝ ∞ (A i) := sourceOriginalMatrixSmooth Av Fglobal h i
  have hD (k l : Fin 4) : Continuous (fun x => derivativeRow (A l) k x) :=
    ((hA l).continuous_fderiv (by simp)).clm_apply continuous_const
  have hC : Continuous (fun x => nativeMatrixCurvature A (fun k l => derivativeRow (A l) k) i j x) :=
    ((hD i j).sub (hD j i)).add
      (((hA i).continuous.mul (hA j).continuous).sub ((hA j).continuous.mul (hA i).continuous))
  exact (original_operator_continuous_entry hC a b).congr (fun x =>
    congrArg (fun Q : Matrix2 => Q a b) (((h.2 x).1 i j).1).symm)

private theorem original_global_potential_entry_continuous (Av : Fin 4 → E4 → V)
    (Fglobal : E4 → Fin 4 → Fin 4 → V) (h : OriginalGlobalRows Av Fglobal)
    (i : Fin 4) (a b : Fin 2) : Continuous (fun x => matrixRead (Av i x) a b) :=
  original_operator_continuous_entry (sourceOriginalMatrixSmooth Av Fglobal h i).continuous a b

end OriginalOperatorBridge

section ActualEntryEstimates
open scoped Matrix.Norms.Elementwise

private theorem finite_unit_ball_entry_bounds {ι : Type*} [Fintype ι]
    (f : ι → E4 → ℂ) (h : ∀ i, Continuous (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ Metric.closedBall (0:E4) 1 → ‖f i x‖ ≤ C := by
  classical
  let H (x : E4) : ℝ := ∑ i, ‖f i x‖
  have hH : Continuous H := continuous_finsetSum _ (fun i _ => (h i).norm)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E4) (1:ℝ)).bddAbove_image hH.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro i x hx
  have hOne : ‖f i x‖ ≤ H x :=
    Finset.single_le_sum (f := fun j => ‖f j x‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  exact hOne.trans ((hC ⟨x,hx,rfl⟩).trans (le_max_left _ _))

private theorem inversePoint_in_source_unit_ball (x : E4) (hx : 1 ≤ ‖x‖) :
    transition x ∈ Metric.closedBall (0:E4) 1 := by
  have hn : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have hne : x ≠ 0 := norm_ne_zero_iff.mp hn.ne'
  rw [Metric.mem_closedBall,dist_zero_right,(outer_original_transition_geometry x hne).1]
  exact inv_le_one_of_one_le₀ hx

private theorem inverted_native_entry_decay (Av : Fin 4 → E4 → V)
    (Fglobal : E4 → Fin 4 → Fin 4 → V) (h : OriginalGlobalRows Av Fglobal) :
    ∃ B₀ G₀ : ℝ, 0 ≤ B₀ ∧ 0 ≤ G₀ ∧
      ∀ x : E4, 1 ≤ ‖x‖ →
        (∀ i a b, ‖actualInvertedMatrix Av i x a b‖ ≤ B₀ * (‖x‖⁻¹)^2) ∧
        ∀ i j a b, ‖matrixRead (actualInvertedCurvature Fglobal i j x) a b‖ ≤ G₀ * (‖x‖⁻¹)^4 := by
  obtain ⟨A₀,hA₀,hA⟩ :=
    finite_unit_ball_entry_bounds
      (fun (q : Fin 4 × Fin 2 × Fin 2) x => matrixRead (Av q.1 x) q.2.1 q.2.2)
      (fun q => original_global_potential_entry_continuous Av Fglobal h q.1 q.2.1 q.2.2)
  obtain ⟨F₀,hF₀,hF⟩ :=
    finite_unit_ball_entry_bounds
      (fun (q : Fin 4 × Fin 4 × Fin 2 × Fin 2) x => matrixRead (Fglobal x q.1 q.2.1) q.2.2.1 q.2.2.2)
      (fun q => original_global_curvature_entry_continuous Av Fglobal h q.1 q.2.1 q.2.2.1 q.2.2.2)
  refine ⟨4*A₀,16*F₀,by positivity,by positivity,?_⟩
  intro x hx
  have hn : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have hj := (outer_original_transition_geometry x (norm_ne_zero_iff.mp hn.ne')).2
  have hBall := inversePoint_in_source_unit_ball x hx
  let δ := ‖x‖⁻¹
  have hδ : 0 ≤ δ := inv_nonneg.mpr (norm_nonneg _)
  constructor
  · intro i a b
    rw [read_inverted_potential]
    simp_rw [Matrix.sum_apply,Matrix.smul_apply]
    calc
      _ ≤ ∑ j : Fin 4, ‖jacobian x j i • matrixRead (Av j (transition x)) a b‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : Fin 4, δ^2 * A₀ := by
        exact Finset.sum_le_sum (fun j _ => by
          rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul (hj j i) (hA (j,a,b) (transition x) hBall) (norm_nonneg _) (sq_nonneg δ))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,δ]
        ring
  · intro i j a b
    rw [read_inverted_curvature]
    simp_rw [Matrix.sum_apply,Matrix.smul_apply]
    calc
      _ ≤ ∑ k : Fin 4, ∑ l : Fin 4,
          ‖(jacobian x k i * jacobian x l j) • matrixRead (Fglobal (transition x) k l) a b‖ := by
        exact (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
      _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, δ^2 * δ^2 * F₀ := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro l _
        rw [norm_smul,Real.norm_eq_abs,abs_mul]
        have J := mul_le_mul (hj k i) (hj l j) (abs_nonneg _) (sq_nonneg δ)
        exact mul_le_mul J (hF (k,l,a,b) (transition x) hBall) (norm_nonneg _)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,δ]
        ring

private theorem matrix_entry_product_bound (M N : Matrix2) {a b : ℝ} (ha : 0 ≤ a)
    (hM : ∀ i j, ‖M i j‖ ≤ a) (hN : ∀ i j, ‖N i j‖ ≤ b)
    (i j : Fin 2) : ‖(M * N) i j‖ ≤ 2 * (a*b) := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : Fin 2, ‖M i k * N k j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 2, a*b := by
      exact Finset.sum_le_sum (fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (hM i k) (hN k j) (norm_nonneg _) ha)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

private theorem matrix_trace_entry_bound (M : Matrix2) {a : ℝ}
    (hM : ∀ i j, ‖M i j‖ ≤ a) : ‖Matrix.trace M‖ ≤ 2*a := by
  rw [Matrix.trace]
  calc
    _ ≤ ∑ k : Fin 2, ‖M k k‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 2, a := Finset.sum_le_sum (fun k _ => hM k k)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

end ActualEntryEstimates
section LiteralSignedEnergyBridge
open scoped Matrix.Norms.Elementwise
open private smoothToElementwise elementwise_derivative_eq_native from
  KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature
open scoped Matrix.Norms.Elementwise

open private d207_curv d207_chern d207_chern_eq_twice from
  KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorChernDensityIsItsSameNormalizedASDEnergy

private theorem actual_elementwise_inverted_rows (Av : Fin 4 → E4 → V)
    (Fglobal : E4 → Fin 4 → Fin 4 → V) (h : OriginalGlobalRows Av Fglobal) :
    let B := actualInvertedMatrix Av
    (∀ i, ContDiffOn ℝ ∞ (B i) {x : E4 | x ≠ 0}) ∧
    ∀ x : E4, x ≠ 0 → ∀ i j,
      actualAnnularF B i j x = matrixRead (actualInvertedCurvature Fglobal i j x) := by
  intro B
  obtain ⟨hSmooth,hNative⟩ := original_inverted_matrix_curvature Av Fglobal h
  have hW : IsOpen {x : E4 | x ≠ 0} := isOpen_ne
  refine ⟨fun i => smoothToElementwise (hSmooth i),?_⟩
  intro x hx i j
  rw [← hNative x hx i j]
  unfold actualAnnularF actualAnnularDA nativeMatrixCurvature
  rw [elementwise_derivative_eq_native hW (hSmooth j) hx i,
    elementwise_derivative_eq_native hW (hSmooth i) hx j]
  abel

private theorem actual_annular_differential_is_its_curvature_square (A : Fin 4 → E4 → Matrix2)
    (O : Set E4) (hO : IsOpen O) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O)
    (x : E4) (hx : x ∈ O) :
    actualAnnularDCS A x = (2 : ℂ) * Matrix.trace
      (actualAnnularF A 0 1 x * actualAnnularF A 2 3 x -
       actualAnnularF A 0 2 x * actualAnnularF A 1 3 x +
       actualAnnularF A 0 3 x * actualAnnularF A 1 2 x) := by
  simpa only [actualAnnularDCS,actualAnnularCS,actualAnnularDA,actualAnnularF,alternatingTriple,basis_read_is_original]
    using (OriginalFourDimensionalChernSimonsDifferential.the_original_chern_simons_differential_is_the_curvature_square
      O A hO hA).2 x hx

private theorem actual_inverted_signed_density (Av : Fin 4 → E4 → V)
    (Fglobal : E4 → Fin 4 → Fin 4 → V) (h : OriginalGlobalRows Av Fglobal)
    (x : E4) (hx : x ≠ 0) :
    (actualAnnularDCS (actualInvertedMatrix Av) x).re / (8 * Real.pi^2) =
      actualInvertedEnergy Fglobal x / (4 * Real.pi^2) := by
  let B := actualInvertedMatrix Av
  let G := fun i j => actualInvertedCurvature Fglobal i j x
  let W : Set E4 := {x : E4 | x ≠ 0}
  obtain ⟨hSmooth,hRead⟩ := actual_elementwise_inverted_rows Av Fglobal h
  have hW : IsOpen W := isOpen_ne
  have H := actual_annular_differential_is_its_curvature_square B W hW hSmooth x hx
  have hD := d207_chern_eq_twice B x G (hRead x hx) (inverted_adjoint_curvature_is_asd Av Fglobal h x hx)
  have hRe : (actualAnnularDCS B x).re = 2 * actualInvertedEnergy Fglobal x := by
    rw [H,Matrix.trace_add,Matrix.trace_sub]
    simpa [d207_chern, actualInvertedEnergy, G, Complex.mul_re,
      actualAnnularF,actualAnnularDA,d207_curv] using hD
  change (actualAnnularDCS B x).re / (8 * Real.pi^2) = _
  rw [hRe]
  field_simp [Real.pi_ne_zero] ; ring

end LiteralSignedEnergyBridge

section LiteralOuterFluxDecay
open scoped Matrix.Norms.Elementwise

private theorem three_signed_bound {a b c d e f : ℂ} {K : ℝ}
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) (hc : ‖c‖ ≤ K)
    (hd : ‖d‖ ≤ K) (he : ‖e‖ ≤ K) (hf : ‖f‖ ≤ K) :
    ‖a+b+c-d-e-f‖ ≤ 6*K := by
  have h₁ := norm_add_le a b
  have h₂ := norm_add_le (a+b) c
  have h₃ := norm_sub_le (a+b+c) d
  have h₄ := norm_sub_le (a+b+c-d) e
  have h₅ := norm_sub_le (a+b+c-d-e) f
  linarith only [h₁,h₂,h₃,h₄,h₅,ha,hb,hc,hd,he,hf]

private theorem cs_original_entry_decay (B : Fin 4 → E4 → Matrix2) {x : E4} {b g : ℝ}
    (hb : 0 ≤ b) (hB : ∀ i a c, ‖B i x a c‖ ≤ b)
    (hF : ∀ i j a c, ‖actualAnnularF B i j x a c‖ ≤ g) (i j k : Fin 4) :
    ‖actualAnnularCS B i j k x‖ ≤ 12*(b*g) + 48*b^3 := by
  have hPair (a c d : Fin 4) :
      ‖Matrix.trace (B a x * actualAnnularF B c d x)‖ ≤ 4*(b*g) := by
    refine (matrix_trace_entry_bound _ (fun u v =>
      matrix_entry_product_bound _ _ hb (hB a) (hF c d) u v)).trans ?_
    ring_nf
    exact le_rfl
  have hTriple (a c d : Fin 4) :
      ‖Matrix.trace (B a x * B c x * B d x)‖ ≤ 8*b^3 := by
    refine (matrix_trace_entry_bound _ (fun u v =>
      matrix_entry_product_bound _ _ (by positivity)
        (fun u' v' => matrix_entry_product_bound _ _ hb (hB a) (hB c) u' v') (hB d) u v)).trans ?_
    ring_nf
    exact le_rfl
  let C := alternatingTriple (B i x) (B j x) (B k x)
  have hAlt : ‖Matrix.trace C‖ ≤ 48*b^3 := by
    change ‖Matrix.trace (alternatingTriple (B i x) (B j x) (B k x))‖ ≤ _
    simp only [alternatingTriple,Matrix.trace_add,Matrix.trace_sub]
    exact (three_signed_bound (hTriple i j k) (hTriple j k i) (hTriple k i j)
      (hTriple i k j) (hTriple k j i) (hTriple j i k)).trans (by ring_nf; exact le_rfl)
  have hScale : ‖Matrix.trace ((1/3:ℂ) • C)‖ ≤ 48*b^3 := by
    rw [Matrix.trace_smul,smul_eq_mul,norm_mul]
    have hThird : ‖(1/3:ℂ)‖ ≤ 1 := by norm_num
    exact (mul_le_mul_of_nonneg_right hThird (norm_nonneg (Matrix.trace C))).trans
      (by simpa only [one_mul] using hAlt)
  rw [cyclic_cs_uses_actual_curvature,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_add]
  let u := Matrix.trace (B i x * actualAnnularF B j k x)
  let v := Matrix.trace (B j x * actualAnnularF B k i x)
  let w := Matrix.trace (B k x * actualAnnularF B i j x)
  let z := Matrix.trace ((1/3:ℂ) • C)
  change ‖u+v+w-z‖ ≤ _
  linarith only [norm_add_le u v,norm_add_le (u+v) w,norm_sub_le (u+v+w) z,
    hPair i j k,hPair j k i,hPair k i j,hScale]

private theorem original_sphere_unit_norm (p : S3) : ‖(p:E4)‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using p.property

private theorem original_round_radius_norm (s : ℝ) (p : S3) :
    ‖(0 : E4) + Real.exp s • (p:E4)‖ = Real.exp s := by
  rw [zero_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg s),original_sphere_unit_norm,mul_one]

private theorem coordinate_entry_bound_by_norm (x : E4) (i : Fin 4) :
    |x i| ≤ ‖x‖ := by
  have h : ⟪x,S4StereographicMetric.basis i⟫_ℝ = x i := by
    simp [basis_read_is_original,EuclideanSpace.inner_single_right]
  rw [← h]
  exact (abs_real_inner_le_norm _ _).trans (by simp [basis_read_is_original])

private theorem actual_annular_cs_continuous_on (B : Fin 4 → E4 → Matrix2)
    (W : Set E4) (hW : IsOpen W) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) W) (i j k : Fin 4) :
    ContinuousOn (actualAnnularCS B i j k) W := by
  have hBc (l : Fin 4) : ContinuousOn (B l) W := (hB l).continuousOn
  have hd (a b : Fin 4) : ContinuousOn (fun x => fderiv ℝ (B b) x (S4StereographicMetric.basis a)) W :=
    ((hB b).continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const
  have hDA (a b : Fin 4) : ContinuousOn (actualAnnularDA B a b) W := (hd a b).sub (hd b a)
  have htriple (a b c : Fin 4) : ContinuousOn (fun x => B a x * B b x * B c x) W :=
    ((hBc a).mul (hBc b)).mul (hBc c)
  have hCube : ContinuousOn (fun x => alternatingTriple (B i x) (B j x) (B k x)) W :=
    (((((htriple i j k).add (htriple j k i)).add (htriple k i j)).sub (htriple i k j)).sub
      (htriple k j i)).sub (htriple j i k)
  have hSum : ContinuousOn (fun x => B i x * actualAnnularDA B j k x +
      B j x * actualAnnularDA B k i x + B k x * actualAnnularDA B i j x +
      (2/3:ℂ) • alternatingTriple (B i x) (B j x) (B k x)) W :=
    ((((hBc i).mul (hDA j k)).add ((hBc j).mul (hDA k i))).add ((hBc k).mul (hDA i j))).add
      (hCube.const_smul (2/3:ℂ))
  unfold actualAnnularCS Matrix.trace
  exact continuousOn_finsetSum _ (fun l _ =>
    (continuous_apply l).comp_continuousOn ((continuous_apply l).comp_continuousOn hSum))

private theorem actual_outer_integrand_integrable (B : Fin 4 → E4 → Matrix2)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) {x : E4 | x ≠ 0}) (s : ℝ) :
    Integrable (actualOuterPeriodIntegrand B s) σ₀ := by
  let W : Set E4 := {x : E4 | x ≠ 0}
  let Y (p : S3) : E4 := 0 + Real.exp s • (p:E4)
  have hW : IsOpen W := isOpen_ne
  have hY : Continuous Y := continuous_const.add
    ((continuous_subtype_val : Continuous (fun p : S3 => (p:E4))).const_smul (Real.exp s))
  have hYP (p : S3) : Y p ∈ W := norm_ne_zero_iff.mp (by
    change ‖0 + Real.exp s • (p:E4)‖ ≠ 0
    rw [original_round_radius_norm]
    exact (Real.exp_pos s).ne')
  have hCS (i j k : Fin 4) : Continuous (fun p : S3 => actualAnnularCS B i j k (Y p)) :=
    continuousOn_univ.mp ((actual_annular_cs_continuous_on B W hW hB i j k).comp
      hY.continuousOn (fun p _ => hYP p))
  have hFlux (i : Fin 4) : Continuous (fun p : S3 => actualAnnularFlux B (Y p) i) := by
    fin_cases i
    · exact hCS 1 2 3
    · exact (hCS 0 2 3).neg
    · exact hCS 0 1 3
    · exact (hCS 0 1 2).neg
  have hCoord (i : Fin 4) : Continuous (fun p : S3 => (p:E4) i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  have hC : Continuous (actualOuterPeriodIntegrand B s) :=
    (continuous_const.mul (continuous_finsetSum _ (fun i _ =>
      (hCoord i).mul (Complex.continuous_re.comp (hFlux i))))).div_const _
  exact (memLp_one_iff_integrable).1 (ContinuousMap.memLp σ₀ ℝ (⟨_,hC⟩ : C(S3,ℝ)))

private theorem pointwise_original_outer_flux_bound (B : Fin 4 → E4 → Matrix2)
    {B₀ G₀ : ℝ} (hB₀ : 0 ≤ B₀) (_hG₀ : 0 ≤ G₀)
    (h : ∀ x : E4, 1 ≤ ‖x‖ →
      (∀ i a b, ‖B i x a b‖ ≤ B₀ * (‖x‖⁻¹)^2) ∧
      ∀ i j a b, ‖actualAnnularF B i j x a b‖ ≤ G₀ * (‖x‖⁻¹)^4)
    (s : ℝ) (hs : 0 ≤ s) (p : S3) :
    |actualOuterPeriodIntegrand B s p| ≤
      (4 * (12 * (B₀*G₀) + 48*B₀^3) / (8 * Real.pi^2)) * (Real.exp s)⁻¹ ^ 3 := by
  let r := Real.exp s
  let y := (0:E4) + r • (p:E4)
  let C := 12*(B₀*G₀) + 48*B₀^3
  have hr : 0 < r := Real.exp_pos s
  have hyr : ‖y‖ = r := original_round_radius_norm s p
  have hy : 1 ≤ ‖y‖ := by rw [hyr]; exact Real.one_le_exp_iff.mpr hs
  obtain ⟨hB,hF⟩ := h y hy
  rw [hyr] at hB hF
  have hC (i j k : Fin 4) : ‖actualAnnularCS B i j k y‖ ≤ C*(r⁻¹)^6 := by
    refine (cs_original_entry_decay B (by positivity) hB hF i j k).trans ?_
    dsimp only [C]
    ring_nf
    exact le_rfl
  have hFlux (i : Fin 4) : ‖actualAnnularFlux B y i‖ ≤ C*(r⁻¹)^6 := by
    fin_cases i
    · exact hC 1 2 3
    · change ‖-actualAnnularCS B 0 2 3 y‖ ≤ _
      rw [norm_neg]
      exact hC 0 2 3
    · exact hC 0 1 3
    · change ‖-actualAnnularCS B 0 1 2 y‖ ≤ _
      rw [norm_neg]
      exact hC 0 1 2
  have hProj (i : Fin 4) : |(p:E4) i| ≤ 1 :=
    (coordinate_entry_bound_by_norm (p:E4) i).trans_eq (original_sphere_unit_norm p)
  have hTerm (i : Fin 4) : |(p:E4) i * (actualAnnularFlux B y i).re| ≤ C*(r⁻¹)^6 := by
    rw [abs_mul]
    have hre := (Complex.abs_re_le_norm (actualAnnularFlux B y i)).trans (hFlux i)
    exact (mul_le_mul (hProj i) hre (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hsum : |∑ i : Fin 4, (p:E4) i * (actualAnnularFlux B y i).re| ≤ 4 * (C * (r⁻¹)^6) := by
    have hh := (norm_sum_le Finset.univ (fun i : Fin 4 => (p:E4) i * (actualAnnularFlux B y i).re)).trans
      (Finset.sum_le_sum fun i _ => by simpa only [Real.norm_eq_abs] using hTerm i)
    simpa only [Real.norm_eq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using hh
  change |r^3 * (∑ i : Fin 4, (p:E4) i * (actualAnnularFlux B y i).re) / (8 * Real.pi^2)| ≤ _
  rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hr.le 3), abs_of_nonneg (by positivity : 0 ≤ 8 * Real.pi^2)]
  calc
    _ ≤ (r^3 * (4 * (C * (r⁻¹)^6))) / (8 * Real.pi^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (pow_nonneg hr.le 3)) (by positivity)
    _ = _ := by
      change _ = (4*C/(8*Real.pi^2)) * (r⁻¹)^3
      field_simp [hr.ne',Real.pi_ne_zero]

end LiteralOuterFluxDecay

section WholePhysicalOuterEnd
open scoped Matrix.Norms.Elementwise

/-- The opposite outer end of the very same normalized physical inverted
connection has zero original round CS period. No inner Stokes or gauge
clutch hypothesis enters this outer-end conclusion. -/
theorem the_same_original_inverted_bubble_has_its_actual_vanishing_outer_chern_period :
    ExpectedWholeB2772 := by
  intro Av Fglobal fEnergy h hE hInt B Gv E
  obtain ⟨hSmooth,hRead⟩ := actual_elementwise_inverted_rows Av Fglobal h
  have hPhysical (x : E4) (hx : x ≠ 0) :
      (∀ i j, actualAnnularF B i j x = matrixRead (Gv i j x)) ∧
      (actualAnnularDCS B x).re / (8 * Real.pi^2) = E x / (4 * Real.pi^2) :=
    ⟨hRead x hx,actual_inverted_signed_density Av Fglobal h x hx⟩
  have hIntegrand (s : ℝ) : Integrable (actualOuterPeriodIntegrand B s) σ₀ :=
    actual_outer_integrand_integrable B hSmooth s
  obtain ⟨B₀,G₀,hB₀,hG₀,hDecay⟩ := inverted_native_entry_decay Av Fglobal h
  have hExactDecay (x : E4) (hx : 1 ≤ ‖x‖) :
      (∀ i a b, ‖B i x a b‖ ≤ B₀*(‖x‖⁻¹)^2) ∧
      ∀ i j a b, ‖actualAnnularF B i j x a b‖ ≤ G₀*(‖x‖⁻¹)^4 := by
    obtain ⟨ha,hg⟩ := hDecay x hx
    refine ⟨ha,?_⟩
    intro i j a b
    have hne := norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one hx).ne'
    rw [(hPhysical x hne).1 i j]
    exact hg i j a b
  let K : ℝ := 4 * (12 * (B₀*G₀) + 48*B₀^3) / (8 * Real.pi^2)
  let μ : ℝ := (sphereSurfaceMeasure : Measure S3).real Set.univ
  let C : ℝ := μ*K
  have hμ : 0 ≤ μ := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hC : 0 ≤ C := mul_nonneg hμ hK
  have hP (s : ℝ) (hs : 0 ≤ s) : |actualOuterPeriod B s| ≤ C*(Real.exp s)⁻¹ ^ 3 := by
    have hp (p : S3) : ‖actualOuterPeriodIntegrand B s p‖ ≤ K*(Real.exp s)⁻¹ ^ 3 := by
      simpa only [Real.norm_eq_abs] using pointwise_original_outer_flux_bound B hB₀ hG₀ hExactDecay s hs p
    calc
      |actualOuterPeriod B s| ≤ ∫ p : S3, ‖actualOuterPeriodIntegrand B s p‖ ∂σ₀ := by
        simpa only [actualOuterPeriod,Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (actualOuterPeriodIntegrand B s) :
            ‖∫ p : S3, actualOuterPeriodIntegrand B s p ∂σ₀‖ ≤ _)
      _ ≤ ∫ _ : S3, (K*(Real.exp s)⁻¹ ^ 3) ∂σ₀ :=
        integral_mono (hIntegrand s).norm (integrable_const _) hp
      _ = _ := by rw [integral_const]; simp only [smul_eq_mul,C,μ]; ring
  refine ⟨hSmooth,hPhysical,original_inverted_actual_tail Av Fglobal fEnergy h hE hInt,
    hIntegrand,⟨C,hC,hP⟩,?_⟩
  have hInv : Tendsto (fun s : ℝ => (Real.exp s)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop
  have hUpper : Tendsto (fun s : ℝ => C*(Real.exp s)⁻¹ ^ 3) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] using
      (tendsto_const_nhds (x:=C)).mul (hInv.pow 3)
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simp only [sub_zero,Real.norm_eq_abs]
  exact squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    ((eventually_ge_atTop (0:ℝ)).mono hP) hUpper

end WholePhysicalOuterEnd

end KnotHolonomy.ProofExecution20261113.OriginalInvertedBubbleHasItsActualVanishingOuterChernPeriod
