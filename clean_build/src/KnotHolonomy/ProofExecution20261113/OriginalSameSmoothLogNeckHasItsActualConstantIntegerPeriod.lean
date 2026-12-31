import KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
import KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature
import KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsBoundTheirActualPeriodicAnnulusEnergy

noncomputable section
open Set MeasureTheory Matrix Manifold CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure)
open OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature (frame4)
open OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
open OriginalSameAnnularCurvatureControlsItsActualChernSimonsJumps
  (the_same_annular_curvature_controls_its_actual_chern_simons_jumps)
open OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree (gaugeRead)
open scoped ENNReal NNReal ContDiff InnerProductSpace Manifold Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod

open private frame_first frame_inner frame_orientation coords_frame_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature
open private period_constant_and_endpoint_gap from
  KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsBoundTheirActualPeriodicAnnulusEnergy

def sameQuaternionFrame (p : S3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (fun i j => frame4 p j i)

private theorem sameQuaternionFrame_positive : SmoothNativePositiveFrame sameQuaternionFrame := by
  refine ⟨?_, frame_orientation, ?_⟩
  · intro p
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k : Fin 4, frame4 p i k * frame4 p j k) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
    rw [Matrix.one_apply]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial, mul_comm] using
      frame_inner p i j
  · intro p i
    exact congrArg (fun v : E4 => v i) (frame_first p)

private theorem sameQuaternionFrame_continuous (i j : Fin 4) :
    Continuous (fun p : S3 => sameQuaternionFrame p i j) := by
  refine Fin.cases ?_ (fun k => coords_frame_continuous k i) j
  change Continuous (fun p : S3 => frame4 p 0 i)
  rw [show (fun p : S3 => frame4 p 0 i) = (fun p : S3 => (p : E4) i) from funext (fun p => congrArg (fun z : E4 => z i) (frame_first p))]
  have hsub : Continuous (fun p : S3 => (p : E4)) := continuous_subtype_val
  have hcoord : Continuous (fun z : E4 => z i) := PiLp.continuous_apply 2 _ i
  exact hcoord.comp hsub

def sameLogAnnulus (c : E4) (a b : ℝ) : Set E4 :=
  {x | ‖x - c‖ ∈ Ioo (Real.exp a) (Real.exp b)}

def sameCurvature (A : Fin 4 → E4 → Matrix2) (i j : Fin 4) (x : E4) : Matrix2 :=
  ambientConnExterior A i j x + A i x * A j x - A j x * A i x

def sameCurvatureSquare (A : Fin 4 → E4 → Matrix2) (x : E4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 2, ∑ q : Fin 2, ‖sameCurvature A i j x p q‖ ^ 2

def sameStokesIntegrand (A : Fin 4 → E4 → Matrix2) (x : E4) : ℝ :=
  (fderiv ℝ (ambientConnCS A 1 2 3) x (basis4 0) -
   fderiv ℝ (ambientConnCS A 0 2 3) x (basis4 1) +
   fderiv ℝ (ambientConnCS A 0 1 3) x (basis4 2) -
   fderiv ℝ (ambientConnCS A 0 1 2) x (basis4 3)).re / (8 * Real.pi ^ 2)

def sameLogRead (c : E4) (A : Fin 4 → E4 → Matrix2) (t : ℝ) : ℝ :=
  ambientConnNativeRead c (Real.exp t) A

structure SmoothLogCollarInput (c : E4) (O : Set E4) (A : Fin 4 → E4 → Matrix2)
    (raw : E4 → ℝ) (a C η : ℝ) (L : ℕ)
    (t : Fin (L + 1) → ℝ) : Prop where
  openDomain : IsOpen O
  smoothA : ∀ i, ContDiffOn ℝ ∞ (A i) O
  contained : sameLogAnnulus c a (a + ((L + 1 : ℕ) : ℝ)) ⊆ O
  measurable : Measurable raw
  nonnegRaw : ∀ x, 0 ≤ raw x
  integrableRaw : IntegrableOn raw (sameLogAnnulus c a (a + ((L + 1 : ℕ) : ℝ)))
  nonnegC : 0 ≤ C
  nonnegEta : 0 ≤ η
  curvature : ∀ x ∈ sameLogAnnulus c a (a + ((L + 1 : ℕ) : ℝ)), sameCurvatureSquare A x ≤ C * raw x
  masses : ∀ j : Fin (L + 1), (∫ x in sameLogAnnulus c (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1), raw x) ≤ η
  cells : ∀ j, t j ∈ Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1)
  stokes : ∀ l u, l ∈ Icc a (a + ((L + 1 : ℕ) : ℝ)) → u ∈ Icc a (a + ((L + 1 : ℕ) : ℝ)) → l < u →
    IntegrableOn (sameStokesIntegrand A) (sameLogAnnulus c l u) ∧
    sameLogRead c A u - sameLogRead c A l = ∫ x in sameLogAnnulus c l u, sameStokesIntegrand A x

structure SameSphereGaugeInput (c : E4) (r : ℝ) (O D : Set E4)
    (A : Fin 4 → E4 → Matrix2) (g h : E4 → Matrix2)
    (U V : S3 → ℝ) (K η : ℝ) : Prop where
  openGauge : IsOpen D
  subsetDomain : D ⊆ O
  actualSphere : ∀ p : S3, c + r • (p : E4) ∈ D
  smoothG : ContDiffOn ℝ ∞ g D
  smoothH : ContDiffOn ℝ ∞ h D
  inverse : ∀ x ∈ D, g x * h x = 1 ∧ h x * g x = 1
  unitary : ∀ x ∈ D, g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  envelopeNonneg : ∀ x, 0 ≤ U x ∧ 0 ≤ V x
  entries : ∀ x i p q,
    ‖sameSmoothTangentConnectionRows sameQuaternionFrame c r (gaugeAmbient A g h) i x p q‖ ≤ U x
  derivatives : ∀ x i j p q,
    ‖sameSmoothTangentDerivativeRows sameQuaternionFrame c r (gaugeAmbient A g h) i j x p q‖ ≤ V x
  l2U : MemLp U 2 sphereSurfaceMeasure
  l2V : MemLp V 2 sphereSurfaceMeasure
  l3U : Integrable (fun x => U x ^ 3) sphereSurfaceMeasure
  boundU : (∫ x, U x ^ 2 ∂sphereSurfaceMeasure) ≤ (K * Real.sqrt η) ^ 2
  boundV : (∫ x, V x ^ 2 ∂sphereSurfaceMeasure) ≤ (K * Real.sqrt η) ^ 2
  boundU3 : (∫ x, U x ^ 3 ∂sphereSurfaceMeasure) ≤ (K * Real.sqrt η) ^ 3

def coulombPeriodConstant (K : ℝ) : ℝ := (24 * K ^ 2 + 32 * K ^ 3) / (8 * Real.pi ^ 2)

def collarJumpConstant (C : ℝ) : ℝ := (C / (8 * Real.pi ^ 2)) * 2

def ExactSameNeckDegreeConclusion (c : E4) (A : Fin 4 → E4 → Matrix2)
    {L : ℕ} (t : Fin (L + 1) → ℝ) (g h : Fin (L + 1) → E4 → Matrix2)
    (K C η : ℝ) : Prop :=
  ∃ period : Fin (L + 1) → ℤ,
    (∀ j, ∃ (f : S3 → S3) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f),
      (∀ p : S3, gaugeRead c (Real.exp (t j)) (g j) p = (f p : E4)) ∧
      integralSingularHomologyMap 3 (⟨f, hf.continuous⟩ : ContinuousMap S3 S3) =
        period j • (LinearMap.id : integralSingularHomology 3 S3 →ₗ[ℤ] integralSingularHomology 3 S3) ∧
      sameLogRead c (gaugeAmbient A (g j) (h j)) (t j) - sameLogRead c A (t j) = -(period j : ℝ)) ∧
    (∀ j, |sameLogRead c A (t j) - (period j : ℝ)| ≤ coulombPeriodConstant K * η) ∧
    (∀ j : Fin L, |sameLogRead c A (t j.succ) - sameLogRead c A (t j.castSucc)| ≤ collarJumpConstant C * η) ∧
    (∀ j, period j = period 0) ∧
    |sameLogRead c A (t (Fin.last L)) - sameLogRead c A (t 0)| ≤ 2 * coulombPeriodConstant K * η

def ExpectedWholeB2748 : Prop :=
  ∀ (c : E4) (O : Set E4) (A : Fin 4 → E4 → Matrix2) (raw : E4 → ℝ)
    (a C K η : ℝ) (L : ℕ) (t : Fin (L + 1) → ℝ)
    (D : Fin (L + 1) → Set E4) (g h : Fin (L + 1) → E4 → Matrix2)
    (U V : Fin (L + 1) → S3 → ℝ),
    SmoothLogCollarInput c O A raw a C η L t →
    (∀ j, SameSphereGaugeInput c (Real.exp (t j)) O (D j) A (g j) (h j) (U j) (V j) K η) →
    0 ≤ K → η ≤ 1 → (2 * coulombPeriodConstant K + collarJumpConstant C) * η < 1 →
    ExactSameNeckDegreeConclusion c A t g h K C η

theorem the_same_smooth_log_neck_has_its_actual_constant_integer_period :
    ExpectedWholeB2748 := by
  unfold ExpectedWholeB2748
  intro c O A raw a C K η L t D g h U V collar sphere hK hη hsmall
  let cs : Fin (L + 1) → ℝ := fun j => sameLogRead c A (t j)
  have ha : ∀ (i j : Fin (L + 1)), j.val = i.val + 1 →
      |cs j - cs i| ≤ (C / (8 * Real.pi ^ 2)) * (2 * η) :=
    (the_same_annular_curvature_controls_its_actual_chern_simons_jumps c O A raw a C η (L + 1)
      collar.openDomain collar.smoothA collar.contained collar.measurable collar.nonnegRaw
      collar.integrableRaw collar.nonnegC collar.nonnegEta collar.curvature collar.masses collar.stokes).2
      t collar.cells
  have hstep (j : Fin L) : |cs j.succ - cs j.castSucc| ≤ collarJumpConstant C * η := by
    calc
      _ ≤ (C / (8 * Real.pi ^ 2)) * (2 * η) := ha j.castSucc j.succ rfl
      _ = _ := by simp only [collarJumpConstant, mul_assoc]
  have hloc (j : Fin (L + 1)) :
      ∃ n : ℤ,
        (∃ (f : S3 → S3) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f),
          (∀ p : S3, gaugeRead c (Real.exp (t j)) (g j) p = (f p : E4)) ∧
          integralSingularHomologyMap 3 (⟨f, hf.continuous⟩ : ContinuousMap S3 S3) =
            n • (LinearMap.id : integralSingularHomology 3 S3 →ₗ[ℤ] integralSingularHomology 3 S3) ∧
          sameLogRead c (gaugeAmbient A (g j) (h j)) (t j) - cs j = -(n : ℝ)) ∧
        |cs j - (n : ℝ)| ≤ coulombPeriodConstant K * η := by
    have he : Real.sqrt η ≤ 1 := (Real.sqrt_le_sqrt hη).trans_eq Real.sqrt_one
    let s := sphere j
    obtain ⟨f, hf, n, hread, hdegree, hsign, hsize⟩ :=
      the_same_smooth_gauge_degree_feeds_its_actual_intrinsic_coulomb_read_bound
        sameQuaternionFrame sameQuaternionFrame_positive sameQuaternionFrame_continuous
        c (Real.exp (t j)) (D j) A (g j) (h j) (Real.exp_pos _) s.openGauge s.actualSphere
        (fun i => (collar.smoothA i).mono s.subsetDomain) s.smoothG s.smoothH s.inverse s.unitary
        (U j) (V j) K (Real.sqrt η) s.envelopeNonneg s.entries s.derivatives s.l2U s.l2V s.l3U
        hK (Real.sqrt_nonneg _) he s.boundU s.boundV s.boundU3
    refine ⟨n, ⟨f, hf, hread, hdegree, hsign⟩, ?_⟩
    simpa only [cs, sameLogRead, coulombPeriodConstant, Real.sq_sqrt collar.nonnegEta] using hsize
  choose k hdegree hnear using hloc
  obtain ⟨hconst, hlast⟩ := period_constant_and_endpoint_gap cs k
    (coulombPeriodConstant K) (collarJumpConstant C) η hnear hstep hsmall
  exact ⟨k, hdegree, hnear, hstep, hconst, hlast⟩

end KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod
