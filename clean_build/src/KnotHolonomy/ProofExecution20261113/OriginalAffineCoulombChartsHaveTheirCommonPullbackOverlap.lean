import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalSelectedSmallAxisChartKeepsItsAmbientDeckAction

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative overlapGaugeValue overlapGaugeProductRow overlapRelativeRow
    overlapRelativeSecondRow overlapRelativeW26)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)

def ExpectedActualAffineChartsIdentifyTheirCommonPoint : Prop :=
  ∀ (c d : E4) (a b : ℝ), 0 < a → 0 < b →
    let L := fun x : E4 => c + a • x
    let R := fun x : E4 => d + b • x
    let T := fun x : E4 => b⁻¹ • (L x - d)
    let S := fun y : E4 => a⁻¹ • (R y - c)
    Function.LeftInverse S T ∧ Function.RightInverse S T ∧
    (∀ x, R (T x) = L x ∧ T x = b⁻¹ • (c - d) + (a / b) • x) ∧
    (∀ x v, T (x + v) - T x = (a / b) • v) ∧
    (∀ x, fderiv ℝ T x = (a / b) • ContinuousLinearMap.id ℝ E4)

def ExpectedActualAffineOverlapDomainsTransportTheirSameOpenSets : Prop :=
  ∀ (c d : E4) (a b : ℝ) (O P : Set E4), 0 < a → 0 < b →
    let L := fun x : E4 => c + a • x
    let R := fun x : E4 => d + b • x
    let T := fun x : E4 => b⁻¹ • (L x - d)
    let W := O ∩ T ⁻¹' P
    IsOpen O → IsOpen P →
    IsOpen W ∧ IsOpen (T '' W) ∧ T '' W ⊆ P ∧
    L '' W = L '' O ∩ R '' P ∧ R '' (T '' W) = L '' W ∧
    (∀ K : Set E4, IsCompact K → K ⊆ W → IsCompact (T '' K) ∧ T '' K ⊆ P)

def ExpectedActualAffineOverlapMeasureHasItsFourthPowerFactor : Prop :=
  ∀ (z : E4) (s : ℝ) (W : Set E4), 0 < s → MeasurableSet W →
    let T := fun x : E4 => z + s • x
    let μW : Measure E4 := volume.restrict W
    let μT : Measure E4 := volume.restrict (T '' W)
    MeasurableEmbedding T ∧ MeasurableSet (T '' W) ∧
    Measure.map T μW = ENNReal.ofReal ((s^4)⁻¹) • μT ∧
    (∀ f : E4 → ℝ, Integrable f μT →
      (∫ x, f (T x) ∂μW) = (s^4)⁻¹ * ∫ x, f x ∂μT)

def ExpectedActualAffineOverlapKeepsItsMatrixAndVectorLpReads : Prop :=
  ∀ (z : E4) (s : ℝ) (W : Set E4), 0 < s → MeasurableSet W →
    let T := fun x : E4 => z + s • x
    let μW : Measure E4 := volume.restrict W
    let μT : Measure E4 := volume.restrict (T '' W)
    (∀ (p : ℝ≥0∞) (f : E4 → Matrix2), MemLp f p μT → MemLp (f ∘ T) p μW) ∧
    (∀ (p : ℝ≥0∞) (f : E4 → V), MemLp f p μT → MemLp (f ∘ T) p μW) ∧
    (∀ (f g : E4 → Matrix2), f =ᵐ[μT] g → f ∘ T =ᵐ[μW] g ∘ T) ∧
    (∀ (f g : E4 → V), f =ᵐ[μT] g → f ∘ T =ᵐ[μW] g ∘ T)

def ExpectedActualAffineOverlapPullsItsOriginalWeakMatrixDerivative : Prop :=
  ∀ (z : E4) (s : ℝ) (W : Set E4) (f P : E4 → Matrix2) (i : Fin 4),
    let T := fun x : E4 => z + s • x
    0 < s → IsOpen W → overlapWeakDerivative (T '' W) f P i →
    overlapWeakDerivative W (f ∘ T) (fun x => s • P (T x)) i

def ExpectedActualAffineOverlapPullsItsOrderedSecondMatrixRows : Prop :=
  ∀ (z : E4) (s : ℝ) (W : Set E4) (f : E4 → Matrix2)
    (P : Fin 4 → E4 → Matrix2) (Q : Fin 4 → Fin 4 → E4 → Matrix2),
    let T := fun x : E4 => z + s • x
    let μW : Measure E4 := volume.restrict W
    let μT : Measure E4 := volume.restrict (T '' W)
    0 < s → IsOpen W → MemLp f 6 μT →
    (∀ i, MemLp (P i) 6 μT ∧ overlapWeakDerivative (T '' W) f (P i) i) →
    (∀ j i, MemLp (Q j i) 6 μT ∧ overlapWeakDerivative (T '' W) (P i) (Q j i) j) →
    MemLp (f ∘ T) 6 μW ∧
    (∀ i, MemLp (fun x => s • P i (T x)) 6 μW ∧
      overlapWeakDerivative W (f ∘ T) (fun x => s • P i (T x)) i) ∧
    (∀ j i, MemLp (fun x => s^2 • Q j i (T x)) 6 μW ∧
      overlapWeakDerivative W (fun x => s • P i (T x)) (fun x => s^2 • Q j i (T x)) j)

def ExpectedActualTwoChartSourceRowsReadTheIdenticalNativeConnection : Prop :=
  ∀ (c d : E4) (a b : ℝ) (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V), 0 < a → 0 < b →
    let L := fun x : E4 => c + a • x
    let R := fun x : E4 => d + b • x
    let T := fun x : E4 => b⁻¹ • (L x - d)
    (∀ i x, (a / b) • (b • A i (R (T x))) = a • A i (L x)) ∧
    (∀ j i x, (a / b)^2 • (b^2 • J j i (R (T x))) = a^2 • J j i (L x))

def ExpectedActualRelativeFormulaScalesItsLiteralFirstAndSecondRows : Prop :=
  ∀ (z : E4) (s : ℝ) (h : E4 → Matrix2) (a b : Fin 4 → E4 → V)
    (J K : Fin 4 → Fin 4 → E4 → V),
    let T := fun x : E4 => z + s • x
    let aT := fun i x => s • a i (T x)
    let bT := fun i x => s • b i (T x)
    let JT := fun j i x => s^2 • J j i (T x)
    let KT := fun j i x => s^2 • K j i (T x)
    (∀ i x, overlapRelativeRow (h ∘ T) aT bT i x = s • overlapRelativeRow h a b i (T x)) ∧
    (∀ j i x, overlapRelativeSecondRow (h ∘ T) aT bT JT KT j i x =
      s^2 • overlapRelativeSecondRow h a b J K j i (T x))

def ExpectedActualRelativeW26PullsBackAlongItsExactAffineChart : Prop :=
  ∀ (z : E4) (s : ℝ) (W : Set E4) (h : E4 → Matrix2) (a b : Fin 4 → E4 → V)
    (J K : Fin 4 → Fin 4 → E4 → V),
    let T := fun x : E4 => z + s • x
    0 < s → IsOpen W → overlapRelativeW26 (T '' W) h a b J K →
    overlapRelativeW26 W (h ∘ T) (fun i x => s • a i (T x)) (fun i x => s • b i (T x))
      (fun j i x => s^2 • J j i (T x)) (fun j i x => s^2 • K j i (T x))

def ExpectedActualDifferentCoulombChartsReturnTheirCommonNativeRelativeW26 : Prop :=
  ∀ (c d : E4) (r u : ℝ) (O : Set E4) (U W : E4 → SU2)
    (A a b : Fin 4 → E4 → V) (P Q : Fin 4 → E4 → Matrix2)
    (J K : Fin 4 → Fin 4 → E4 → V),
    let L := fun x : E4 => c + r • x
    let R := fun x : E4 => d + u • x
    let T := fun x : E4 => u⁻¹ • (L x - d)
    let νL : Measure E4 := volume.restrict O
    let νR : Measure E4 := volume.restrict (T '' O)
    let bL := fun i x => (r / u) • b i (T x)
    let KL := fun j i x => (r / u)^2 • K j i (T x)
    0 < r → 0 < u → IsOpen O → O ⊆ Ball → T '' O ⊆ Ball →
    MemLp (fun x => (U x : Matrix2)) ⊤ νL → MemLp (fun x => (W x : Matrix2)) ⊤ νR →
    (∀ i, MemLp (P i) 2 νL ∧ overlapWeakDerivative O (fun x => (U x : Matrix2)) (P i) i) →
    (∀ i, MemLp (Q i) 2 νR ∧ overlapWeakDerivative (T '' O) (fun x => (W x : Matrix2)) (Q i) i) →
    (∀ᵐ x ∂νL, ∀ i, P i x = (U x : Matrix2) * matrixRead (r • A i (L x)) -
      matrixRead (a i x) * (U x : Matrix2)) →
    (∀ᵐ x ∂νR, ∀ i, Q i x = (W x : Matrix2) * matrixRead (u • A i (R x)) -
      matrixRead (b i x) * (W x : Matrix2)) →
    (∀ i, MemLp (a i) ⊤ νL ∧ MemLp (b i) ⊤ νR) →
    (∀ j i, MemLp (J j i) 6 νL ∧ MemLp (K j i) 6 νR ∧
      overlapWeakDerivative O (fun x => matrixRead (a i x)) (fun x => matrixRead (J j i x)) j ∧
      overlapWeakDerivative (T '' O) (fun x => matrixRead (b i x)) (fun x => matrixRead (K j i x)) j) →
    overlapRelativeW26 O (overlapGaugeValue U (W ∘ T)) a bL J KL

def ExpectedActualAffineTripleOverlapsKeepTheirLiteralGaugeCocycle : Prop :=
  ∀ (I : Type u) (c : I → E4) (r : I → ℝ) (U : I → E4 → SU2),
    let ψ := fun i (x : E4) => c i + r i • x
    let T := fun i j (x : E4) => (r j)⁻¹ • (ψ i x - c j)
    let h := fun i j (x : E4) => overlapGaugeValue (U i) (U j ∘ T i j) x
    (∀ i, 0 < r i) →
    (∀ i j l x, T j l (T i j x) = T i l x) ∧
    (∀ i x, T i i x = x ∧ h i i x = 1) ∧
    (∀ i j l x, h i j x * h j l (T i j x) = h i l x)

def ExpectedActualAmbientDeckIntertwinesTheSameAffineTransitions : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (I : Type u) (c : I → E4) (r : I → ℝ),
    let ψ := fun i (x : E4) => c i + r i • x
    let T := fun i j (x : E4) => (r j)⁻¹ • (ψ i x - c j)
    let D := fun i (h : ℤ) (x : E4) => (r i)⁻¹ • (integerDeck ν h (ψ i x) - c i)
    (∀ i, 0 < r i) →
    (∀ i h x, ψ i (D i h x) = integerDeck ν h (ψ i x)) ∧
    (∀ i j h x, T i j (D i h x) = D j h (T i j x)) ∧
    (∀ i j h (S : Set E4), T i j '' (D i h '' S) = D j h '' (T i j '' S))


set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open private affineHomeomorph map_affine_volume from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

private theorem affine_cancel_outer (c y : E4) (a : ℝ) (ha : a ≠ 0) :
    c + a • (a⁻¹ • (y - c)) = y := by
  rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  abel

private theorem affine_cancel_inner (c x : E4) (a : ℝ) (ha : a ≠ 0) :
    a⁻¹ • (c + a • x - c) = x := by
  rw [show c + a • x - c = a • x by abel, smul_smul, inv_mul_cancel₀ ha, one_smul]

private theorem transition_affine (c d x : E4) (a b : ℝ) :
    b⁻¹ • ((c + a • x) - d) = b⁻¹ • (c - d) + (a / b) • x := by
  rw [show c + a • x - d = c - d + a • x by abel, smul_add, smul_smul, div_eq_mul_inv]
  rw [mul_comm b⁻¹ a]

private theorem affine_hasFDerivAt (z x : E4) (s : ℝ) :
    HasFDerivAt (fun y : E4 => z + s • y) (s • ContinuousLinearMap.id ℝ E4) x := by
  exact ((hasFDerivAt_id x).const_smul s).const_add z

theorem the_actual_affine_charts_identify_their_common_point :
    ExpectedActualAffineChartsIdentifyTheirCommonPoint := by
  intro c d a b ha hb L R T S
  have hRT (x : E4) : R (T x) = L x := affine_cancel_outer d (L x) b hb.ne'
  have hLS (y : E4) : L (S y) = R y := affine_cancel_outer c (R y) a ha.ne'
  have hForm : T = (fun x => b⁻¹ • (c - d) + (a / b) • x) :=
    funext fun x => transition_affine c d x a b
  refine ⟨?_, ?_, fun x => ⟨hRT x, congrFun hForm x⟩, ?_, ?_⟩
  · intro x
    change a⁻¹ • (R (T x) - c) = x
    rw [hRT]
    exact affine_cancel_inner c x a ha.ne'
  · intro y
    change b⁻¹ • (L (S y) - d) = y
    rw [hLS]
    exact affine_cancel_inner d y b hb.ne'
  · intro x v
    rw [hForm]
    simp only [smul_add]
    abel
  · intro x
    rw [hForm]
    exact (affine_hasFDerivAt _ x _).fderiv

theorem the_actual_affine_overlap_domains_transport_their_same_open_sets :
    ExpectedActualAffineOverlapDomainsTransportTheirSameOpenSets := by
  intro c d a b O P ha hb L R T W hO hP
  have hCharts := the_actual_affine_charts_identify_their_common_point c d a b ha hb
  have hRT (x : E4) : R (T x) = L x := (hCharts.2.2.1 x).1
  have hForm (x : E4) : T x = b⁻¹ • (c - d) + (a / b) • x := (hCharts.2.2.1 x).2
  let e := affineHomeomorph (b⁻¹ • (c - d)) (a / b) (div_ne_zero ha.ne' hb.ne')
  have he : (e : E4 → E4) = T := funext fun x => (hForm x).symm
  have hCont : Continuous T := he ▸ e.continuous
  have hOpen : IsOpen W := hO.inter (hP.preimage hCont)
  have hSub : T '' W ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hInj : Function.Injective R := (affineHomeomorph d b hb.ne').injective
  refine ⟨hOpen, he ▸ e.isOpenMap W hOpen, hSub, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, ⟨T x, hx.2, hRT x⟩⟩
    · rintro ⟨⟨x, hx, hxy⟩, ⟨z, hz, hzy⟩⟩
      have hTz : T x = z := hInj ((hRT x).trans (hxy.trans hzy.symm))
      refine ⟨x, ⟨hx, ?_⟩, hxy⟩
      change T x ∈ P
      exact hTz.symm ▸ hz
  · rw [Set.image_image]
    exact congrArg (fun f : E4 → E4 => f '' W) (funext hRT)
  · intro K hK hKw
    exact ⟨hK.image hCont, (Set.image_mono hKw).trans hSub⟩

private theorem affine_map_restrict (z : E4) (s : ℝ) (hs : 0 < s) (W : Set E4) :
    let T := fun x : E4 => z + s • x
    Measure.map T ((volume : Measure E4).restrict W) =
      ENNReal.ofReal ((s ^ 4)⁻¹) • (volume : Measure E4).restrict (T '' W) := by
  intro T
  have hEmb : MeasurableEmbedding T := (affineHomeomorph z s hs.ne').measurableEmbedding
  calc
    _ = (Measure.map T (volume : Measure E4)).restrict (T '' W) := by
      rw [hEmb.restrict_map, Set.preimage_image_eq W hEmb.injective]
    _ = _ := by
      rw [show Measure.map T (volume : Measure E4) =
        ENNReal.ofReal ((s ^ 4)⁻¹) • (volume : Measure E4) from map_affine_volume z s hs,
        Measure.restrict_smul]

private theorem affine_pull_integral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (z : E4) (s : ℝ) (hs : 0 < s) (W : Set E4) (f : E4 → Y) :
    let T := fun x : E4 => z + s • x
    (∫ x, f (T x) ∂(volume.restrict W)) =
      (s ^ 4)⁻¹ • ∫ y, f y ∂(volume.restrict (T '' W)) := by
  intro T
  have hEmb : MeasurableEmbedding T := (affineHomeomorph z s hs.ne').measurableEmbedding
  rw [← hEmb.integral_map f, affine_map_restrict z s hs W, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hs.le 4))]

theorem the_actual_affine_overlap_measure_has_its_fourth_power_factor :
    ExpectedActualAffineOverlapMeasureHasItsFourthPowerFactor := by
  intro z s W hs hW T μW μT
  have hEmb : MeasurableEmbedding T := (affineHomeomorph z s hs.ne').measurableEmbedding
  refine ⟨hEmb, hEmb.measurableSet_image' hW, affine_map_restrict z s hs W, ?_⟩
  intro f _
  exact affine_pull_integral z s hs W f

private theorem affine_pull_ae (z : E4) (s : ℝ) (hs : 0 < s) (W : Set E4)
    {P : E4 → Prop} (h : ∀ᵐ y ∂(volume.restrict ((fun x : E4 => z + s • x) '' W)), P y) :
    ∀ᵐ x ∂(volume.restrict W), P (z + s • x) := by
  let T := fun x : E4 => z + s • x
  have hEmb : MeasurableEmbedding T := (affineHomeomorph z s hs.ne').measurableEmbedding
  apply (hEmb.ae_map_iff (p := P)).mp
  rw [affine_map_restrict z s hs W]
  exact Measure.ae_smul_measure h _

private theorem affine_pull_memLp {Y : Type*} [NormedAddCommGroup Y]
    (z : E4) (s : ℝ) (hs : 0 < s) (W : Set E4) {p : ℝ≥0∞} {f : E4 → Y}
    (hf : MemLp f p (volume.restrict ((fun x : E4 => z + s • x) '' W))) :
    MemLp (f ∘ fun x : E4 => z + s • x) p (volume.restrict W) := by
  let T := fun x : E4 => z + s • x
  have hEmb : MeasurableEmbedding T := (affineHomeomorph z s hs.ne').measurableEmbedding
  have hp : MeasurePreserving T (volume.restrict W)
      (ENNReal.ofReal ((s ^ 4)⁻¹) • volume.restrict (T '' W)) :=
    ⟨hEmb.measurable, affine_map_restrict z s hs W⟩
  exact (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hp

theorem the_actual_affine_overlap_keeps_its_matrix_and_vector_lp_reads :
    ExpectedActualAffineOverlapKeepsItsMatrixAndVectorLpReads := by
  intro z s W hs _hW T μW μT
  refine ⟨fun _ _ => affine_pull_memLp z s hs W, fun _ _ => affine_pull_memLp z s hs W, ?_, ?_⟩
  · intro _ _ h
    exact affine_pull_ae z s hs W h
  · intro _ _ h
    exact affine_pull_ae z s hs W h



private theorem affine_pull_integrable {Y : Type*} [NormedAddCommGroup Y]
    (z : E4) (s : ℝ) (hs : 0 < s) (W : Set E4) {f : E4 → Y}
    (hf : Integrable f (volume.restrict ((fun x : E4 => z + s • x) '' W))) :
    Integrable (fun x => f (z + s • x)) (volume.restrict W) := by
  let T := fun x : E4 => z + s • x
  have hEmb : MeasurableEmbedding T := (affineHomeomorph z s hs.ne').measurableEmbedding
  apply hEmb.integrable_map_iff.mp
  rw [affine_map_restrict z s hs W]
  exact hf.smul_measure ENNReal.ofReal_ne_top

private theorem inverse_test_support (e : E4 ≃ₜ E4) (φ : E4 → ℝ) :
    tsupport (φ ∘ e.symm) = e '' tsupport φ := by
  have hSupport : Function.support (φ ∘ e.symm) = e '' Function.support φ := by
    ext y
    constructor
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      change φ (e.symm (e x)) ≠ 0
      rw [e.symm_apply_apply]
      exact hx
  change closure (Function.support (φ ∘ e.symm)) = e '' closure (Function.support φ)
  rw [hSupport, e.image_closure]

private theorem affine_inverse_read (z : E4) (s : ℝ) (hs : 0 < s) :
    ((affineHomeomorph z s hs.ne').symm : E4 → E4) = fun y => s⁻¹ • (y - z) := by
  let e := affineHomeomorph z s hs.ne'
  funext y
  apply e.injective
  exact (e.apply_symm_apply y).trans (affine_cancel_outer z y s hs.ne').symm

private theorem affine_inverse_test_direction (z : E4) (s : ℝ) (hs : 0 < s)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin 4) (x : E4) :
    let e := affineHomeomorph z s hs.ne'
    direction (φ ∘ e.symm) i (e x) = s⁻¹ * direction φ i x := by
  intro e
  have hInv : HasFDerivAt (e.symm : E4 → E4)
      (s⁻¹ • ContinuousLinearMap.id ℝ E4) (e x) := by
    change HasFDerivAt ((affineHomeomorph z s hs.ne').symm : E4 → E4) _ _
    rw [affine_inverse_read z s hs]
    exact ((hasFDerivAt_id (e x)).sub_const z).const_smul s⁻¹
  have hφ' : HasFDerivAt φ (fderiv ℝ φ x) (e.symm (e x)) := by
    rw [e.symm_apply_apply]
    exact (hφ.differentiable (by simp) x).hasFDerivAt
  have hComp := hφ'.comp (e x) hInv
  unfold direction
  rw [hComp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]

private theorem integrable_norm_const_smul {ν : Measure E4} (s : ℝ) {f : E4 → Matrix2}
    (hf : Integrable (fun x => ‖f x‖) ν) :
    Integrable (fun x => ‖s • f x‖) ν := by
  simpa only [norm_smul] using hf.const_mul ‖s‖

private theorem affine_pull_weak (z : E4) (s : ℝ) (hs : 0 < s) (W : Set E4)
    {f P : E4 → Matrix2} {i : Fin 4}
    (hWeak : overlapWeakDerivative ((fun x : E4 => z + s • x) '' W) f P i) :
    overlapWeakDerivative W (f ∘ fun x : E4 => z + s • x)
      (fun x => s • P (z + s • x)) i := by
  intro φ hφ hcs hSupp
  let e := affineHomeomorph z s hs.ne'
  let T := fun x : E4 => z + s • x
  let ψ := φ ∘ e.symm
  have hψ : ContDiff ℝ ∞ ψ := by
    change ContDiff ℝ ∞ (φ ∘ (affineHomeomorph z s hs.ne').symm)
    rw [affine_inverse_read z s hs]
    exact hφ.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)
  have hSupport : tsupport ψ = T '' tsupport φ := inverse_test_support e φ
  have hψcs : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    rw [hSupport]
    exact hcs.image e.continuous
  have hψSupp : tsupport ψ ⊆ T '' W := by
    rw [hSupport]
    exact Set.image_mono hSupp
  obtain ⟨hLP, hRf, hInt⟩ := hWeak ψ hψ hψcs hψSupp
  let l := fun y => ψ y • P y
  let r := fun y => direction ψ i y • f y
  have hL (x : E4) : φ x • (s • P (T x)) = s • l (T x) := by
    have hEval : ψ (T x) = φ x := congrArg φ (e.symm_apply_apply x)
    change φ x • (s • P (T x)) = s • (ψ (T x) • P (T x))
    rw [hEval, smul_comm (φ x) s]
  have hR (x : E4) : direction φ i x • f (T x) = s • r (T x) := by
    have hd : direction ψ i (T x) = s⁻¹ * direction φ i x :=
      affine_inverse_test_direction z s hs φ hφ i x
    change direction φ i x • f (T x) = s • (direction ψ i (T x) • f (T x))
    rw [hd, smul_smul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  change Integrable (fun x => ‖φ x • (s • P (T x))‖) (volume.restrict W) ∧
    Integrable (fun x => ‖direction φ i x • f (T x)‖) (volume.restrict W) ∧
      (∫ x, φ x • (s • P (T x)) ∂(volume.restrict W)) =
        -(∫ x, direction φ i x • f (T x) ∂(volume.restrict W))
  simp only [hL, hR]
  refine ⟨integrable_norm_const_smul s (affine_pull_integrable z s hs W hLP),
    integrable_norm_const_smul s (affine_pull_integrable z s hs W hRf), ?_⟩
  rw [integral_smul, integral_smul, affine_pull_integral z s hs W l,
    affine_pull_integral z s hs W r]
  change s • ((s ^ 4)⁻¹ • ∫ y, l y ∂(volume.restrict (T '' W))) =
    -(s • ((s ^ 4)⁻¹ • ∫ y, r y ∂(volume.restrict (T '' W))))
  have hEq :
      (∫ y, l y ∂(volume.restrict (T '' W))) = -(∫ y, r y ∂(volume.restrict (T '' W))) := hInt
  rw [hEq, smul_neg, smul_neg]

private theorem weak_matrix_const_smul {W : Set E4} {f P : E4 → Matrix2} {i : Fin 4}
    (s : ℝ) (h : overlapWeakDerivative W f P i) :
    overlapWeakDerivative W (fun x => s • f x) (fun x => s • P x) i := by
  intro φ hφ hcs hSupp
  obtain ⟨hI₁, hI₂, hEq⟩ := h φ hφ hcs hSupp
  simp only [smul_comm (φ _) s, smul_comm (direction φ i _) s]
  refine ⟨integrable_norm_const_smul s hI₁, integrable_norm_const_smul s hI₂, ?_⟩
  rw [integral_smul, integral_smul, hEq, smul_neg]

theorem the_actual_affine_overlap_pulls_its_original_weak_matrix_derivative :
    ExpectedActualAffineOverlapPullsItsOriginalWeakMatrixDerivative := by
  intro z s W f P i T hs _hW hWeak
  exact affine_pull_weak z s hs W hWeak

private theorem affine_pull_weak_second (z : E4) (s : ℝ) (hs : 0 < s) (W : Set E4)
    {P Q : E4 → Matrix2} {j : Fin 4}
    (h : overlapWeakDerivative ((fun x : E4 => z + s • x) '' W) P Q j) :
    overlapWeakDerivative W (fun x => s • P (z + s • x))
      (fun x => s^2 • Q (z + s • x)) j := by
  have hPulled := affine_pull_weak z s hs W h
  simpa only [Function.comp_apply, smul_smul, ← pow_two] using weak_matrix_const_smul s hPulled

theorem the_actual_affine_overlap_pulls_its_ordered_second_matrix_rows :
    ExpectedActualAffineOverlapPullsItsOrderedSecondMatrixRows := by
  intro z s W f P Q T μW μT hs _hW hf hP hQ
  have hFirst (i : Fin 4) : MemLp (fun x => s • P i (T x)) 6 μW := by
    have hPi : MemLp (P i ∘ T) 6 μW := affine_pull_memLp z s hs W (f := P i) (hP i).1
    exact hPi.const_smul s
  have hSecond (j i : Fin 4) : MemLp (fun x => s^2 • Q j i (T x)) 6 μW := by
    have hQi : MemLp (Q j i ∘ T) 6 μW := affine_pull_memLp z s hs W (f := Q j i) (hQ j i).1
    exact hQi.const_smul (s^2)
  exact ⟨affine_pull_memLp z s hs W hf,
    fun i => ⟨hFirst i, affine_pull_weak z s hs W (hP i).2⟩,
    fun j i => ⟨hSecond j i, affine_pull_weak_second z s hs W (hQ j i).2⟩⟩



private theorem scaled_matrix_read (s : ℝ) (v : V) :
    matrixRead (s • v) = s • matrixRead v := by
  ext i j
  rfl

theorem the_actual_two_chart_source_rows_read_the_identical_native_connection :
    ExpectedActualTwoChartSourceRowsReadTheIdenticalNativeConnection := by
  intro c d a b A J ha hb L R T
  have hCommon (x : E4) : R (T x) = L x :=
    ((the_actual_affine_charts_identify_their_common_point c d a b ha hb).2.2.1 x).1
  have hMul : (a / b) * b = a := div_mul_cancel₀ a hb.ne'
  constructor
  · intro i x
    rw [hCommon, smul_smul, hMul]
  · intro j i x
    rw [hCommon, smul_smul, ← mul_pow, hMul]

theorem the_actual_relative_formula_scales_its_literal_first_and_second_rows :
    ExpectedActualRelativeFormulaScalesItsLiteralFirstAndSecondRows := by
  intro z s h a b J K T aT bT JT KT
  have hFirst (i : Fin 4) (x : E4) :
      overlapRelativeRow (h ∘ T) aT bT i x = s • overlapRelativeRow h a b i (T x) := by
    change h (T x) * matrixRead (s • b i (T x)) - matrixRead (s • a i (T x)) * h (T x) = _
    simp only [scaled_matrix_read, Matrix.mul_smul, Matrix.smul_mul, overlapRelativeRow, smul_sub]
  refine ⟨hFirst, ?_⟩
  intro j i x
  unfold overlapRelativeSecondRow
  rw [hFirst]
  simp only [Function.comp_apply, aT, bT, JT, KT, scaled_matrix_read, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← pow_two, smul_add, smul_sub]

theorem the_actual_relative_w26_pulls_back_along_its_exact_affine_chart :
    ExpectedActualRelativeW26PullsBackAlongItsExactAffineChart := by
  intro z s W h a b J K T hs hW hRows
  obtain ⟨h₀, h₁, h₂⟩ := hRows
  obtain ⟨hValue, hFirst, hSecond⟩ :=
    the_actual_affine_overlap_pulls_its_ordered_second_matrix_rows z s W h
      (overlapRelativeRow h a b) (overlapRelativeSecondRow h a b J K) hs hW h₀ h₁ h₂
  obtain ⟨hF, hS⟩ := the_actual_relative_formula_scales_its_literal_first_and_second_rows
    z s h a b J K
  let aT := fun i (x : E4) => s • a i (T x)
  let bT := fun i (x : E4) => s • b i (T x)
  let JT := fun j i (x : E4) => s^2 • J j i (T x)
  let KT := fun j i (x : E4) => s^2 • K j i (T x)
  have hEqF (i : Fin 4) :
      overlapRelativeRow (h ∘ T) aT bT i = (fun x => s • overlapRelativeRow h a b i (T x)) :=
    funext (hF i)
  have hEqS (j i : Fin 4) :
      overlapRelativeSecondRow (h ∘ T) aT bT JT KT j i =
        (fun x => s^2 • overlapRelativeSecondRow h a b J K j i (T x)) :=
    funext (hS j i)
  change overlapRelativeW26 W (h ∘ T) aT bT JT KT
  exact ⟨hValue, fun i => hEqF i ▸ hFirst i, fun j i => hEqS j i ▸ hEqF i ▸ hSecond j i⟩

open private su2_inv_eq_star memLp_star from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

private theorem relative_w26_of_common_gauge_rows
    (O : Set E4) (U W : E4 → SU2) (A a b : Fin 4 → E4 → V)
    (P Q : Fin 4 → E4 → Matrix2) (J K : Fin 4 → Fin 4 → E4 → V)
    (hO : IsOpen O) (hOB : O ⊆ Ball)
    (hU : MemLp (fun x => (U x : Matrix2)) ⊤ (volume.restrict O))
    (hW : MemLp (fun x => (W x : Matrix2)) ⊤ (volume.restrict O))
    (hP : ∀ i, MemLp (P i) 2 (volume.restrict O) ∧
      overlapWeakDerivative O (fun x => (U x : Matrix2)) (P i) i)
    (hQ : ∀ i, MemLp (Q i) 2 (volume.restrict O) ∧
      overlapWeakDerivative O (fun x => (W x : Matrix2)) (Q i) i)
    (hPRead : ∀ᵐ x ∂(volume.restrict O), ∀ i,
      P i x = (U x : Matrix2) * matrixRead (A i x) - matrixRead (a i x) * (U x : Matrix2))
    (hQRead : ∀ᵐ x ∂(volume.restrict O), ∀ i,
      Q i x = (W x : Matrix2) * matrixRead (A i x) - matrixRead (b i x) * (W x : Matrix2))
    (hFields : ∀ i, MemLp (a i) ⊤ (volume.restrict O) ∧ MemLp (b i) ⊤ (volume.restrict O))
    (hJets : ∀ j i, MemLp (J j i) 6 (volume.restrict O) ∧ MemLp (K j i) 6 (volume.restrict O) ∧
      overlapWeakDerivative O (fun x => matrixRead (a i x)) (fun x => matrixRead (J j i x)) j ∧
      overlapWeakDerivative O (fun x => matrixRead (b i x)) (fun x => matrixRead (K j i x)) j) :
    overlapRelativeW26 O (overlapGaugeValue U W) a b J K := by
  let h := overlapGaugeValue U W
  let VInv := fun x => (↑((W x)⁻¹ : SU2) : Matrix2)
  have hInvEq : VInv = fun x => star (W x : Matrix2) := funext fun x => su2_inv_eq_star (W x)
  have hITop : MemLp VInv ⊤ (volume.restrict O) := hInvEq ▸ memLp_star hW
  have hProd (i : Fin 4) :
      MemLp h ⊤ (volume.restrict O) ∧
        overlapWeakDerivative O h (overlapGaugeProductRow U W P Q i) i := by
    have hInvWeak : overlapWeakDerivative O VInv (fun x => star (Q i x)) i := by
      rw [hInvEq]
      exact the_actual_weak_matrix_star_keeps_its_transposed_derivative O _ _ i (hQ i).2
    have hOriginal := the_actual_bounded_weak_matrix_product_keeps_its_ordered_derivative
      O 2 (fun x => (U x : Matrix2)) VInv (P i) (fun x => star (Q i x)) i
      hO hOB (Or.inl rfl) hU hITop (hP i).1 (memLp_star (hQ i).1) (hP i).2 hInvWeak
    exact ⟨hOriginal.1, hOriginal.2.2⟩
  have hTop := (hProd 0).1
  have hCancel := the_actual_two_gauge_rows_cancel_the_same_original_connection
    O U W A a b P Q hPRead hQRead
  have hFirst := (the_actual_relative_rows_are_its_bounded_weak_first_jet
    O h a b (overlapGaugeProductRow U W P Q) hO hOB hTop hFields
    (fun i => ⟨(hProd i).2, hCancel.mono fun _ hx => hx i⟩)).2
  exact the_actual_relative_first_row_differentiates_to_its_ordered_second_row
    O h a b J K hO hOB hTop hFields
    (fun i => ⟨(hFirst i).2.1, (hFirst i).2.2⟩) hJets

theorem the_same_actual_different_coulomb_charts_return_their_common_native_relative_w26 :
    ExpectedActualDifferentCoulombChartsReturnTheirCommonNativeRelativeW26 := by
  intro c d r u O U W A a b P Q J K L R T νL νR bL KL hr hu hO hOB _hRight hU hW hP hQ hPRead hQRead
    hFields hJets
  let s := r / u
  let z := u⁻¹ • (c - d)
  have hs : 0 < s := div_pos hr hu
  have hT : T = (fun x : E4 => z + s • x) :=
    funext fun x => transition_affine c d x r u
  have hPullMem {Y : Type} [NormedAddCommGroup Y] {p : ℝ≥0∞} {f : E4 → Y}
      (hf : MemLp f p νR) : MemLp (f ∘ T) p νL := by
    change MemLp f p (volume.restrict (T '' O)) at hf
    rw [hT] at hf ⊢
    exact affine_pull_memLp z s hs O hf
  have hPullWeak {f D : E4 → Matrix2} {i : Fin 4}
      (hf : overlapWeakDerivative (T '' O) f D i) :
      overlapWeakDerivative O (f ∘ T) (fun x => s • D (T x)) i := by
    rw [hT] at hf ⊢
    exact affine_pull_weak z s hs O hf
  have hPullRead : ∀ᵐ x ∂νL, ∀ i,
      Q i (T x) = (W (T x) : Matrix2) * matrixRead (u • A i (R (T x))) -
        matrixRead (b i (T x)) * (W (T x) : Matrix2) := by
    let p := fun x : E4 => ∀ i, Q i x = (W x : Matrix2) * matrixRead (u • A i (R x)) -
      matrixRead (b i x) * (W x : Matrix2)
    change ∀ᵐ x ∂νR, p x at hQRead
    change ∀ᵐ x ∂νL, p (T x)
    change ∀ᵐ x ∂(volume.restrict (T '' O)), p x at hQRead
    rw [hT] at hQRead ⊢
    exact affine_pull_ae z s hs O hQRead
  let A₀ := fun i (x : E4) => r • A i (L x)
  let QL := fun i (x : E4) => s • Q i (T x)
  have hSameA := (the_actual_two_chart_source_rows_read_the_identical_native_connection
    c d r u A K hr hu).1
  have hQL : ∀ᵐ x ∂νL, ∀ i,
      QL i x = (W (T x) : Matrix2) * matrixRead (A₀ i x) -
        matrixRead (bL i x) * (W (T x) : Matrix2) := by
    filter_upwards [hPullRead] with x hx i
    have hA : A₀ i x = s • (u • A i (R (T x))) := (hSameA i x).symm
    change s • Q i (T x) = (W (T x) : Matrix2) * matrixRead (A₀ i x) -
      matrixRead (s • b i (T x)) * (W (T x) : Matrix2)
    rw [hx i, hA]
    simp only [scaled_matrix_read, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  have hKweak (j i : Fin 4) :
      overlapWeakDerivative O (fun x => matrixRead (bL i x))
        (fun x => matrixRead (KL j i x)) j := by
    have hB := hPullWeak (hJets j i).2.2.2
    change overlapWeakDerivative O (fun x => matrixRead (s • b i (T x)))
      (fun x => matrixRead (s^2 • K j i (T x))) j
    simpa only [Function.comp_apply, scaled_matrix_read, smul_smul, ← pow_two] using
      weak_matrix_const_smul s hB
  let WMatrix := fun x => (W x : Matrix2)
  have hQLp (i : Fin 4) : MemLp (QL i) 2 νL := by
    have hRead : MemLp (Q i ∘ T) 2 νL := hPullMem (f := Q i) (hQ i).1
    exact hRead.const_smul s
  have hQWeak (i : Fin 4) : overlapWeakDerivative O (WMatrix ∘ T) (QL i) i :=
    hPullWeak (f := WMatrix) (D := Q i) (i := i) (hQ i).2
  have hRightValue : MemLp (WMatrix ∘ T) ⊤ νL := hPullMem (f := WMatrix) hW
  have hBLp (i : Fin 4) : MemLp (bL i) ⊤ νL := by
    have hRead : MemLp (b i ∘ T) ⊤ νL := hPullMem (f := b i) (hFields i).2
    exact hRead.const_smul s
  have hKLp (j i : Fin 4) : MemLp (KL j i) 6 νL := by
    have hRead : MemLp (K j i ∘ T) 6 νL := hPullMem (f := K j i) (hJets j i).2.1
    exact hRead.const_smul (s^2)
  exact relative_w26_of_common_gauge_rows O U (W ∘ T) A₀ a bL P QL J KL
    hO hOB hU hRightValue hP (fun i => ⟨hQLp i, hQWeak i⟩) hPRead hQL
    (fun i => ⟨(hFields i).1, hBLp i⟩)
    (fun j i => ⟨(hJets j i).1, hKLp j i, (hJets j i).2.2.1, hKweak j i⟩)



theorem the_actual_affine_triple_overlaps_keep_their_literal_gauge_cocycle :
    ExpectedActualAffineTripleOverlapsKeepTheirLiteralGaugeCocycle.{u} := by
  intro I c r U ψ T h hPos
  have hRead (i j : I) (x : E4) : ψ j (T i j x) = ψ i x :=
    affine_cancel_outer (c j) (ψ i x) (r j) (hPos j).ne'
  have hTrans (i j l : I) (x : E4) : T j l (T i j x) = T i l x := by
    change (r l)⁻¹ • (ψ j (T i j x) - c l) = (r l)⁻¹ • (ψ i x - c l)
    rw [hRead]
  refine ⟨hTrans, ?_, ?_⟩
  · intro i x
    have hId : T i i x = x := affine_cancel_inner (c i) x (r i) (hPos i).ne'
    refine ⟨hId, ?_⟩
    change ((U i x * (U i (T i i x))⁻¹ : SU2) : Matrix2) = 1
    rw [hId, mul_inv_cancel]
    rfl
  · intro i j l x
    have hMul :
        (U i x * (U j (T i j x))⁻¹) *
            (U j (T i j x) * (U l (T j l (T i j x)))⁻¹) =
          U i x * (U l (T i l x))⁻¹ := by
      rw [hTrans]
      group
    exact congrArg (fun v : SU2 => (v : Matrix2)) hMul

theorem the_actual_ambient_deck_intertwines_the_same_affine_transitions :
    ExpectedActualAmbientDeckIntertwinesTheSameAffineTransitions.{u} := by
  intro ν hν I c r ψ T D hPos
  have hDeck (i : I) : ∀ h x, ψ i (D i h x) = integerDeck ν h (ψ i x) := by
    have hParent :=
      OriginalSelectedSmallAxisChartKeepsItsAmbientDeckAction.the_same_actual_small_centered_coordinates_conjugate_the_finite_deck
        ν (c i) (r i) (hPos i)
    exact hParent.2.2.2.2.1
  have hRead (i j : I) (x : E4) : ψ j (T i j x) = ψ i x :=
    affine_cancel_outer (c j) (ψ i x) (r j) (hPos j).ne'
  have hComm (i j : I) (h : ℤ) (x : E4) : T i j (D i h x) = D j h (T i j x) := by
    change (r j)⁻¹ • (ψ i (D i h x) - c j) =
      (r j)⁻¹ • (integerDeck ν h (ψ j (T i j x)) - c j)
    rw [hDeck, hRead]
  refine ⟨hDeck, hComm, ?_⟩
  intro i j h S
  rw [Set.image_image, Set.image_image]
  exact congrArg (fun f : E4 → E4 => f '' S) (funext (hComm i j h))


end KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
