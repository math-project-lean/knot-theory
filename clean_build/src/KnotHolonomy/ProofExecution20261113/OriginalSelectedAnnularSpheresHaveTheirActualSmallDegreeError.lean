
import KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeSelectsItsActualFullTraceSphere
import KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
import KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature

noncomputable section
open Set Filter Function MeasureTheory Matrix Metric Manifold CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure sphereSurfaceMeasure_eq_toSphere)
open scoped ContDiff ENNReal NNReal BigOperators InnerProductSpace Matrix.Norms.Elementwise Manifold _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 2048
set_option maxHeartbeats 350000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedAnnularSpheresHaveTheirActualSmallDegreeError

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeRow)
open OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree (gaugeRead)
open OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
open OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature (frame3 frame4)
open private frame_first frame_inner frame_norm tangent_frame frame_orientation coords_frame_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature
open private connEval derivativeEval scaledFrameVec beforeSkew from KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
open private actualRead actualRead_eq realStar from KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra

/-- The literal positively ordered unit-quaternion frame already used on the original sphere. -/
def originalPositiveFrame (p : S3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => frame4 p j i

theorem originalPositiveFrame_spec : SmoothNativePositiveFrame originalPositiveFrame := by
  refine ⟨?_, frame_orientation, fun p i => congrArg (fun x : E4 => x i) (frame_first p)⟩
  intro p
  ext i j
  have h := frame_inner p i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
  simpa [originalPositiveFrame, Matrix.mul_apply, Matrix.one_apply, Pi.star_apply, star_trivial, mul_comm] using h

theorem originalPositiveFrame_cont (i j : Fin 4) :
    Continuous (fun p : S3 => originalPositiveFrame p i j) := by
  refine Fin.cases ?_ (fun k => coords_frame_continuous k i) j
  have h : Continuous (fun p : S3 => (p : E4) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp
      (continuous_subtype_val : Continuous (fun p : S3 => (p : E4)))
  have hEq : (fun p : S3 => originalPositiveFrame p i 0) = fun p : S3 => (p : E4) i :=
    funext (fun p => originalPositiveFrame_spec.2.2 p i)
  exact hEq.symm ▸ h

private def xi (p : S3) (i : Fin 3) (a : Fin 4) : ℝ := originalPositiveFrame p a i.succ

private theorem xi_dot_normal (p : S3) (i : Fin 3) :
    (∑ k : Fin 4, xi p i k * (p : E4) k) = 0 := by
  have h := tangent_frame p i
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
  simpa [xi, originalPositiveFrame, frame3, Pi.star_apply, star_trivial, mul_comm] using h

private theorem xi_dot_xi (p : S3) (i j : Fin 3) :
    (∑ k : Fin 4, xi p i k * xi p j k) = if i = j then 1 else 0 := by
  have h := frame_inner p i.succ j.succ
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
  simpa [xi, originalPositiveFrame, Pi.star_apply, star_trivial, Fin.succ_inj, mul_comm] using h

private theorem xi_norm_le (p : S3) (i : Fin 3) (k : Fin 4) : ‖xi p i k‖ ≤ 1 := by
  change ‖frame4 p i.succ k‖ ≤ 1
  rw [← frame_norm p i.succ]
  exact PiLp.norm_apply_le (frame4 p i.succ) k

private def contract {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u : Fin 4 → ℝ) (a : Fin 4 → W) : W := ∑ m, u m • a m

private def contract2 {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u v : Fin 4 → ℝ) (a : Fin 4 → Fin 4 → W) : W :=
  contract u (fun m => contract v (a m))

private theorem contract_sub {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u : Fin 4 → ℝ) (a b : Fin 4 → W) :
    contract u (fun m => a m - b m) = contract u a - contract u b := by
  simp [contract, smul_sub, Finset.sum_sub_distrib]

private theorem contract_scalar {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u : Fin 4 → ℝ) (a : Fin 4 → W) (r : ℝ) :
    contract u (fun m => r • a m) = r • contract u a := by
  unfold contract
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => smul_comm (u m) r (a m)

private theorem contract_rank {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u v : Fin 4 → ℝ) (a : W) :
    contract u (fun m => v m • a) = (∑ m, u m * v m) • a := by
  simp [contract, smul_smul, Finset.sum_smul]

private theorem contract2_sub {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u v : Fin 4 → ℝ) (a b : Fin 4 → Fin 4 → W) :
    contract2 u v (fun m n => a m n - b m n) = contract2 u v a - contract2 u v b := by
  simp only [contract2, contract_sub]

private theorem contract2_scalar {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u v : Fin 4 → ℝ) (a : Fin 4 → Fin 4 → W) (r : ℝ) :
    contract2 u v (fun m n => r • a m n) = r • contract2 u v a := by
  simp only [contract2, contract_scalar]

private theorem contract2_left_rank {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u v w : Fin 4 → ℝ) (a : Fin 4 → W) :
    contract2 u v (fun m n => w m • a n) = (∑ m, u m * w m) • contract v a := by
  simp only [contract2, contract_scalar, contract_rank]

private theorem contract2_right_rank {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u v w : Fin 4 → ℝ) (a : Fin 4 → W) :
    contract2 u v (fun m n => w n • a m) = (∑ n, v n * w n) • contract u a := by
  simp only [contract2, contract_rank, contract_scalar]

private theorem contract2_diagonal {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u v : Fin 4 → ℝ) (a : W) :
    contract2 u v (fun m n => (if m = n then (1 : ℝ) else 0) • a) =
      (∑ m, u m * v m) • a := by
  have h (m : Fin 4) :
      contract v (fun n => (if m = n then (1 : ℝ) else 0) • a) = v m • a := by
    rw [contract_rank]
    simp
  simp only [contract2, h, contract_rank]

private def cutPoint (r : ℝ) (p : S3) : E4 := r • (p : E4)
private def traceCoeff (a : Fin 4 → E4 → V) (r : ℝ) (i : Fin 4) (p : S3) : V :=
  a i (cutPoint r p)

private def normalTrace (a : Fin 4 → E4 → V) (r : ℝ) (p : S3) : V :=
  ∑ i : Fin 4, (p : E4) i • traceCoeff a r i p

private def tangentTrace (a : Fin 4 → E4 → V) (r : ℝ) (i : Fin 4) (p : S3) : V :=
  traceCoeff a r i p - (p : E4) i • normalTrace a r p

private def traceJet (a : Fin 4 → E4 → V) (r : ℝ) (i j : Fin 4) (p : S3) : V :=
  r • (derivativeRow (a j) i (cutPoint r p) -
    (p : E4) i • ∑ k : Fin 4, (p : E4) k • derivativeRow (a j) k (cutPoint r p))

private def projection (i j : Fin 4) (p : S3) : ℝ :=
  (if i = j then (1 : ℝ) else 0) - (p : E4) i * (p : E4) j

private def normalJet (a : Fin 4 → E4 → V) (r : ℝ) (i : Fin 4) (p : S3) : V :=
  ∑ j : Fin 4, (projection i j p • traceCoeff a r j p + (p : E4) j • traceJet a r i j p)

private def tangentJet (a : Fin 4 → E4 → V) (r : ℝ) (i j : Fin 4) (p : S3) : V :=
  traceJet a r i j p - projection i j p • normalTrace a r p - (p : E4) j • normalJet a r i p

private theorem contraction_trace (a : Fin 4 → E4 → V) (r : ℝ) (p : S3) (i : Fin 3) :
    contract (xi p i) (fun m => traceCoeff a r m p) =
      contract (xi p i) (fun m => tangentTrace a r m p) := by
  simp [tangentTrace, contract_sub, contract_rank, xi_dot_normal]

private theorem contraction_projection {W : Type*} [AddCommGroup W] [Module ℝ W]
    (p : S3) (i j : Fin 3) (a : W) :
    contract2 (xi p i) (xi p j) (fun m n => projection m n p • a) =
      (if i = j then (1 : ℝ) else 0) • a := by
  simp only [projection, sub_smul, mul_smul, contract2_sub, contract2_diagonal,
    contract2_left_rank, contract_rank, xi_dot_normal, xi_dot_xi, zero_smul, sub_zero]

/-- The actual former ambient derivative, after contraction, uses no radial derivative.
The symmetric normal slot remains in the full J, and cancels only on skewing it. -/
private theorem contraction_jet (a : Fin 4 → E4 → V) (r : ℝ) (p : S3) (i j : Fin 3) :
    r • contract2 (xi p i) (xi p j)
        (fun m n => derivativeRow (a n) m (cutPoint r p)) =
      contract2 (xi p i) (xi p j) (fun m n => tangentJet a r m n p) +
        (if i = j then (1 : ℝ) else 0) • normalTrace a r p := by
  have h0 : contract2 (xi p i) (xi p j) (fun m n => traceJet a r m n p) =
      r • contract2 (xi p i) (xi p j) (fun m n => derivativeRow (a n) m (cutPoint r p)) := by
    simp only [traceJet, contract2_scalar, contract2_sub, contract2_left_rank, xi_dot_normal,
      zero_smul, sub_zero]
  rw [← h0]
  simp only [tangentJet, contract2_sub, contraction_projection, contract2_right_rank, xi_dot_normal,
    zero_smul, sub_zero, sub_add_cancel]

private abbrev sameActualRead : V →L[ℝ] Matrix2 := actualRead

private theorem sameActualRead_eq (a : V) : sameActualRead a = matrixRead a :=
  actualRead_eq a

private def matrixRows (a : Fin 4 → E4 → V) : Fin 4 → E4 → Matrix2 :=
  fun i x => matrixRead (a i x)

private theorem derivativeRow_eq_basis4 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E4 → W) (i : Fin 4) (x : E4) :
    derivativeRow f i x = fderiv ℝ f x (basis4 i) := by
  simp [derivativeRow, basis4, S4StereographicMetric.basis]

private theorem map_derivativeRow (f : E4 → V) (x : E4) (hf : DifferentiableAt ℝ f x)
    (m : Fin 4) :
    fderiv ℝ (fun y => matrixRead (f y)) x (basis4 m) = sameActualRead (derivativeRow f m x) := by
  simp_rw [← sameActualRead_eq]
  rw [derivativeRow_eq_basis4]
  exact congrArg (fun D : E4 →L[ℝ] Matrix2 => D (basis4 m))
    (sameActualRead.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem actual_gaugeAmbient_eq (O : Set E4)
    (A a : Fin 4 → E4 → V) (g : E4 → SU2)
    (hg : ∀ x ∈ O, ∀ m, derivativeRow (fun z => (g z : Matrix2)) m x =
      overlapRelativeRow (fun z => (g z : Matrix2)) a A m x)
    (m : Fin 4) (x : E4) (hx : x ∈ O) :
    gaugeAmbient (matrixRows A) (fun z => (g z : Matrix2))
      (fun z => star (g z : Matrix2)) m x = matrixRows a m x := by
  dsimp only [gaugeAmbient, matrixRows]
  have hd := hg x hx m
  rw [derivativeRow_eq_basis4, overlapRelativeRow] at hd
  calc
    _ = (g x : Matrix2) * matrixRead (A m x) * star (g x : Matrix2) -
        ((g x : Matrix2) * matrixRead (A m x) - matrixRead (a m x) * (g x : Matrix2)) *
          star (g x : Matrix2) := congrArg
            (fun d : Matrix2 => (g x : Matrix2) * matrixRead (A m x) * star (g x : Matrix2) -
              d * star (g x : Matrix2)) hd
    _ = _ := by
      rw [sub_mul, sub_sub_cancel, mul_assoc, Unitary.mul_star_self_of_mem (g x).property.1, mul_one]

private theorem read_contract {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) (u : Fin 4 → ℝ) (f : Fin 4 → V) :
    L (contract u f) = contract u (fun i => L (f i)) := by
  simp [contract, map_sum, map_smul]

private theorem read_contract2 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) (u v : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → V) :
    L (contract2 u v f) = contract2 u v (fun i j => L (f i j)) := by
  simp only [contract2, read_contract]

private theorem contract2_flat {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u v : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → W) :
    contract2 u v f = ∑ m, ∑ n, (u m * v n) • f m n := by
  simp [contract2, contract, Finset.smul_sum, smul_smul]

private theorem true_gauged_P
    (a : Fin 4 → E4 → V) (B : Fin 4 → E4 → Matrix2) (r : ℝ) (p : S3)
    (h : ∀ m, B m (cutPoint r p) = matrixRows a m (cutPoint r p)) (i : Fin 3) :
    sameSmoothTangentConnectionRows originalPositiveFrame 0 r B i p =
      r • sameActualRead (contract (xi p i) (fun m => tangentTrace a r m p)) := by
  unfold sameSmoothTangentConnectionRows connEval scaledFrameVec
  simp only [zero_add]
  change (∑ m : Fin 4, (r * xi p i m) • B m (cutPoint r p)) = _
  simp only [h, matrixRows, ← sameActualRead_eq]
  calc
    _ = r • contract (xi p i) (fun m => sameActualRead (traceCoeff a r m p)) := by
      rw [contract, Finset.smul_sum]
      exact Finset.sum_congr rfl fun m _ => (smul_smul r (xi p i m) _).symm
    _ = r • sameActualRead (contract (xi p i) (fun m => traceCoeff a r m p)) :=
      congrArg (fun M : Matrix2 => r • M)
        (read_contract sameActualRead (xi p i) (fun m => traceCoeff a r m p)).symm
    _ = _ := by rw [contraction_trace]

private theorem true_gauged_J
    (a : Fin 4 → E4 → V) (B : Fin 4 → E4 → Matrix2) (r : ℝ) (p : S3)
    (h : ∀ m n, fderiv ℝ (B n) (cutPoint r p) (basis4 m) =
      sameActualRead (derivativeRow (a n) m (cutPoint r p))) (i j : Fin 3) :
    sameSmoothTangentDerivativeRows originalPositiveFrame 0 r B i j p =
      r • sameActualRead (contract2 (xi p i) (xi p j) (fun m n => tangentJet a r m n p) +
        (if i = j then (1 : ℝ) else 0) • normalTrace a r p) := by
  have hExpand : sameSmoothTangentDerivativeRows originalPositiveFrame 0 r B i j p =
      (r * r) • contract2 (xi p i) (xi p j)
          (fun m n => sameActualRead (derivativeRow (a n) m (cutPoint r p))) := by
    unfold sameSmoothTangentDerivativeRows derivativeEval beforeSkew scaledFrameVec
    simp only [zero_add]
    change (∑ m : Fin 4, ∑ n : Fin 4, ((r*xi p i m)*(r*xi p j n)) •
       fderiv ℝ (B n) (cutPoint r p) (basis4 m)) = _
    simp only [h, contract2_flat, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    ring
  rw [hExpand]
  let f := fun m n => derivativeRow (a n) m (cutPoint r p)
  change (r*r) • contract2 (xi p i) (xi p j) (fun m n => sameActualRead (f m n)) = _
  calc
    _ = (r*r) • sameActualRead (contract2 (xi p i) (xi p j) f) :=
      congrArg (fun M : Matrix2 => (r*r) • M) (read_contract2 sameActualRead (xi p i) (xi p j) f).symm
    _ = r • sameActualRead (r • contract2 (xi p i) (xi p j) f) := by rw [map_smul, smul_smul]
    _ = _ := congrArg (fun z : V => r • sameActualRead z) (contraction_jet a r p i j)

private theorem contract_norm_le (u : Fin 4 → ℝ) (a : Fin 4 → V) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖contract u a‖ ≤ ∑ i, ‖a i‖ := by
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hu i)

private theorem contract2_norm_le (u v : Fin 4 → ℝ) (a : Fin 4 → Fin 4 → V)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖contract2 u v a‖ ≤ ∑ i, ∑ j, ‖a i j‖ :=
  (contract_norm_le _ _ hu).trans (Finset.sum_le_sum fun i _ => contract_norm_le v (a i) hv)

private def readNorm : ℝ := Classical.choose sameActualRead.bound

private theorem readNorm_nonnegative : 0 ≤ readNorm :=
  (Classical.choose_spec sameActualRead.bound).1.le

private theorem read_bound (z : V) : ‖sameActualRead z‖ ≤ readNorm * ‖z‖ :=
  (Classical.choose_spec sameActualRead.bound).2 z

private def envelopeP (a : Fin 4 → E4 → V) (r : ℝ) (p : S3) : ℝ :=
  readNorm * ∑ m : Fin 4, ‖tangentTrace a r m p‖

private def envelopeJ (a : Fin 4 → E4 → V) (r : ℝ) (p : S3) : ℝ :=
  readNorm * ((∑ m : Fin 4, ∑ n : Fin 4, ‖tangentJet a r m n p‖) + ‖normalTrace a r p‖)

private theorem original_read_scaled_entry_bound (w : V) (r : ℝ) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (u v : Fin 2) :
    ‖(r • sameActualRead w : Matrix2) u v‖ ≤ readNorm * ‖w‖ := by
  calc
    _ ≤ ‖(r • sameActualRead w : Matrix2)‖ := Matrix.norm_entry_le_entrywise_sup_norm _
    _ = r * ‖sameActualRead w‖ := by rw [norm_smul_of_nonneg hr]
    _ ≤ ‖sameActualRead w‖ := mul_le_of_le_one_left (norm_nonneg _) hr1
    _ ≤ _ := read_bound w

private theorem physical_cut_supplies_full_row_envelopes (O : Set E4) (hO : IsOpen O)
    (A a : Fin 4 → E4 → V) (g : E4 → SU2) (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hCut : ∀ p : S3, cutPoint r p ∈ O) (ha : ∀ n, ContDiffOn ℝ ∞ (a n) O)
    (hg : ∀ x ∈ O, ∀ m, derivativeRow (fun z => (g z : Matrix2)) m x =
      overlapRelativeRow (fun z => (g z : Matrix2)) a A m x) :
    let B := gaugeAmbient (matrixRows A) (fun z => (g z : Matrix2)) (fun z => star (g z : Matrix2))
    (∀ p, 0 ≤ envelopeP a r p ∧ 0 ≤ envelopeJ a r p) ∧
    (∀ p i u v, ‖sameSmoothTangentConnectionRows originalPositiveFrame 0 r B i p u v‖ ≤ envelopeP a r p) ∧
    (∀ p i j u v, ‖sameSmoothTangentDerivativeRows originalPositiveFrame 0 r B i j p u v‖ ≤ envelopeJ a r p) := by
  dsimp only
  have hGauge := actual_gaugeAmbient_eq O A a g hg
  have hDerivative (p : S3) (m n : Fin 4) :
      fderiv ℝ (gaugeAmbient (matrixRows A) (fun z => (g z : Matrix2)) (fun z => star (g z : Matrix2)) n)
        (cutPoint r p) (basis4 m) = sameActualRead (derivativeRow (a n) m (cutPoint r p)) := by
    have hEq : (gaugeAmbient (matrixRows A) (fun z => (g z : Matrix2)) (fun z => star (g z : Matrix2)) n)
       =ᶠ[𝓝 (cutPoint r p)] matrixRows a n :=
      Filter.Eventually.mono (hO.mem_nhds (hCut p) : ∀ᶠ z in 𝓝 (cutPoint r p), z ∈ O)
        (fun x hx => hGauge n x hx)
    rw [hEq.fderiv_eq]
    exact map_derivativeRow (a n) _ (((ha n).contDiffAt (hO.mem_nhds (hCut p))).differentiableAt (by simp)) m
  refine ⟨fun p => ⟨mul_nonneg readNorm_nonnegative (Finset.sum_nonneg fun i _ => norm_nonneg _),
    mul_nonneg readNorm_nonnegative (add_nonneg
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (norm_nonneg _))⟩, ?_, ?_⟩
  · intro p i u v
    rw [true_gauged_P a _ r p (fun m => hGauge m _ (hCut p))]
    exact (original_read_scaled_entry_bound _ r hr hr₁ u v).trans
      (mul_le_mul_of_nonneg_left (contract_norm_le _ _ (xi_norm_le p i)) readNorm_nonnegative)
  · intro p i j u v
    rw [true_gauged_J a _ r p (hDerivative p)]
    apply (original_read_scaled_entry_bound _ r hr hr₁ u v).trans
    apply mul_le_mul_of_nonneg_left _ readNorm_nonnegative
    apply (norm_add_le _ _).trans
    apply add_le_add (contract2_norm_le _ _ _ (xi_norm_le p i) (xi_norm_le p j))
    by_cases h : i = j
    · rw [ite_eq_left h, one_smul]
    · rw [ite_eq_right h, zero_smul, norm_zero]
      exact norm_nonneg _

private def size6 (f : S3 → V) (ε : ℝ) : Prop :=
  MemLp f 6 sphereSurfaceMeasure ∧ (eLpNorm f 6 sphereSurfaceMeasure).toReal ≤ ε

private theorem finite_sum_lp_size {ι : Type*} [Fintype ι] (f : ι → S3 → ℝ) (c : ℝ)
    (h : ∀ i, MemLp (f i) 6 sphereSurfaceMeasure ∧ lpNorm (f i) 6 sphereSurfaceMeasure ≤ c) :
    MemLp (fun p => ∑ i, f i p) 6 sphereSurfaceMeasure ∧
      lpNorm (fun p => ∑ i, f i p) 6 sphereSurfaceMeasure ≤ (Fintype.card ι : ℝ) * c := by
  refine ⟨memLp_finsetSum Finset.univ (fun i _ => (h i).1), ?_⟩
  have hPi : (∑ i, f i) = fun p => ∑ i, f i p := by
    funext p
    simp only [Finset.sum_apply]
  rw [← hPi]
  exact (lpNorm_sum_le (fun i _ => (h i).1) (by norm_num)).trans
    ((Finset.sum_le_sum fun i _ => (h i).2).trans_eq (by simp))

private theorem norm_size6 {f : S3 → V} {ε : ℝ} (hf : size6 f ε) :
    MemLp (fun p => ‖f p‖) 6 sphereSurfaceMeasure ∧
      lpNorm (fun p => ‖f p‖) 6 sphereSurfaceMeasure ≤ ε := by
  refine ⟨hf.1.norm, ?_⟩
  rw [lpNorm_norm hf.1.aestronglyMeasurable, ← toReal_eLpNorm]
  exact hf.2

private def lpFactor (p : ℝ≥0∞) : ℝ :=
  (sphereSurfaceMeasure univ ^ (1 / p.toReal - 1 / (6 : ℝ≥0∞).toReal)).toReal

private theorem lower_lp_on_original_sphere {p : ℝ≥0∞} (hp : 1 ≤ p) (hp6 : p ≤ 6)
    {f : S3 → ℝ} (hf : MemLp f 6 sphereSurfaceMeasure) :
    MemLp f p sphereSurfaceMeasure ∧
      lpNorm f p sphereSurfaceMeasure ≤ lpNorm f 6 sphereSurfaceMeasure * lpFactor p := by
  refine ⟨hf.mono_exponent hp6, ?_⟩
  have hExp : 0 ≤ 1 / p.toReal - 1 / (6 : ℝ≥0∞).toReal := by
    have hpTop : p ≠ (⊤ : ℝ≥0∞) := ne_of_lt (hp6.trans_lt (by norm_num))
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) hpTop
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hp0 (ENNReal.toReal_mono (by norm_num) hp6)
  have hFinite :
      eLpNorm f 6 sphereSurfaceMeasure *
      sphereSurfaceMeasure univ ^ (1 / p.toReal - 1 / (6 : ℝ≥0∞).toReal) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hExp (measure_ne_top _ _))
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, lpFactor, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hFinite
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp6 hf.aestronglyMeasurable)

private theorem power_of_lpNorm {n : ℕ} (hn : n ≠ 0) {f : S3 → ℝ}
    (hf : MemLp f (n : ℝ≥0∞) sphereSurfaceMeasure) (hpos : ∀ p, 0 ≤ f p) :
    (∫ p, f p ^ n ∂sphereSurfaceMeasure) = (lpNorm f (n : ℝ≥0∞) sphereSurfaceMeasure) ^ n := by
  have hI : 0 ≤ ∫ p, f p ^ n ∂sphereSurfaceMeasure :=
    integral_nonneg fun p => pow_nonneg (hpos p) _
  have hE := hf.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hn) (by simp)
  rw [← toReal_eLpNorm, hE]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (hpos _),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)]
  rw [← Real.rpow_mul_natCast hI, inv_mul_cancel₀ (by exact_mod_cast hn), Real.rpow_one]

/-- One constant for all selected radii, on the original physical sphere measure. -/
def annularReadBoundConstant : ℝ :=
  21 * readNorm * (1 + lpFactor 2 + lpFactor 3)

private theorem annularReadBoundConstant_nonnegative : 0 ≤ annularReadBoundConstant := by
  unfold annularReadBoundConstant
  exact mul_nonneg (mul_nonneg (by norm_num) readNorm_nonnegative)
    (add_nonneg (add_nonneg zero_le_one ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)

private def fullEnvelope (a : Fin 4 → E4 → V) (r : ℝ) (x : S3) : ℝ :=
  envelopeP a r x + envelopeJ a r x

private theorem physical_cut_has_L6_envelope (a : Fin 4 → E4 → V) (r ε : ℝ)
    (hN : size6 (normalTrace a r) ε)
    (hT : ∀ i, size6 (tangentTrace a r i) ε)
    (hDT : ∀ i j, size6 (tangentJet a r i j) ε) :
    MemLp (fullEnvelope a r) 6 sphereSurfaceMeasure ∧
      lpNorm (fullEnvelope a r) 6 sphereSurfaceMeasure ≤ 21 * readNorm * ε := by
  let tsum : S3 → ℝ := fun p => ∑ i : Fin 4, ‖tangentTrace a r i p‖
  let dsum : Fin 4 → S3 → ℝ := fun i p => ∑ j : Fin 4, ‖tangentJet a r i j p‖
  let allD : S3 → ℝ := fun p => ∑ i : Fin 4, dsum i p
  let fn : S3 → ℝ := fun p => ‖normalTrace a r p‖
  have hc : (Fintype.card (Fin 4) : ℝ) = 4 := by simp
  obtain ⟨htsM,htsN⟩ := finite_sum_lp_size (ι := Fin 4) (fun i p => ‖tangentTrace a r i p‖) ε
    (fun i => norm_size6 (hT i))
  rw [hc] at htsN
  have hts : MemLp tsum 6 sphereSurfaceMeasure ∧ lpNorm tsum 6 sphereSurfaceMeasure ≤ 4 * ε :=
    ⟨htsM,htsN⟩
  have hds (i : Fin 4) : MemLp (dsum i) 6 sphereSurfaceMeasure ∧
      lpNorm (dsum i) 6 sphereSurfaceMeasure ≤ 4 * ε := by
    obtain ⟨hM,hN⟩ := finite_sum_lp_size (ι := Fin 4) (fun j p => ‖tangentJet a r i j p‖) ε
      (fun j => norm_size6 (hDT i j))
    rw [hc] at hN
    exact ⟨hM,hN⟩
  have had : MemLp allD 6 sphereSurfaceMeasure ∧ lpNorm allD 6 sphereSurfaceMeasure ≤ 16 * ε := by
    obtain ⟨hM,hN⟩ := finite_sum_lp_size (ι := Fin 4) dsum (4 * ε) hds
    rw [hc] at hN
    exact ⟨hM, hN.trans_eq (by ring)⟩
  have hn := norm_size6 hN
  have hsum : MemLp (tsum + (allD + fn)) 6 sphereSurfaceMeasure := hts.1.add (had.1.add hn.1)
  have hnorm : lpNorm (tsum + (allD + fn)) 6 sphereSurfaceMeasure ≤ 21 * ε := by
    have ha := lpNorm_add_le (f := tsum) (g := allD + fn) hts.1 (by norm_num)
    have hb := lpNorm_add_le (f := allD) (g := fn) had.1 (by norm_num)
    linarith [hts.2, had.2, hn.2]
  have hE : fullEnvelope a r = readNorm • (tsum + (allD + fn)) := by
    ext x
    simp only [fullEnvelope, envelopeP, envelopeJ, tsum, allD, dsum, fn,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [hE]
    exact hsum.const_smul readNorm
  · rw [hE, lpNorm_const_smul]
    change ‖readNorm‖ * lpNorm (tsum + (allD + fn)) 6 sphereSurfaceMeasure ≤ _
    rw [Real.norm_of_nonneg readNorm_nonnegative]
    exact (mul_le_mul_of_nonneg_left hnorm readNorm_nonnegative).trans_eq (by ring)

private theorem physical_cut_errors_have_their_actual_two_and_three_moments
    (a : Fin 4 → E4 → V) (r ε : ℝ) (hε : 0 ≤ ε)
    (hN : size6 (normalTrace a r) ε)
    (hT : ∀ i, size6 (tangentTrace a r i) ε)
    (hDT : ∀ i j, size6 (tangentJet a r i j) ε) :
    let E := fullEnvelope a r
    MemLp E 2 sphereSurfaceMeasure ∧ Integrable (fun x => E x ^ 3) sphereSurfaceMeasure ∧
      (∫ x, E x ^ 2 ∂sphereSurfaceMeasure) ≤ (annularReadBoundConstant * ε) ^ 2 ∧
      (∫ x, E x ^ 3 ∂sphereSurfaceMeasure) ≤ (annularReadBoundConstant * ε) ^ 3 := by
  intro E
  have hpos (x : S3) : 0 ≤ E x :=
    add_nonneg (mul_nonneg readNorm_nonnegative (Finset.sum_nonneg fun i _ => norm_nonneg _))
      (mul_nonneg readNorm_nonnegative (add_nonneg
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (norm_nonneg _)))
  obtain ⟨h6, hn6⟩ := physical_cut_has_L6_envelope a r ε hN hT hDT
  obtain ⟨h2, hn2⟩ := lower_lp_on_original_sphere (p := 2) (by norm_num) (by norm_num) h6
  obtain ⟨h3, hn3⟩ := lower_lp_on_original_sphere (p := 3) (by norm_num) (by norm_num) h6
  have hI : Integrable (fun x => E x ^ 3) sphereSurfaceMeasure := by
    have hi := h3.integrable_norm_rpow (by norm_num) (by norm_num)
    have hEq : (fun x : S3 => ‖fullEnvelope a r x‖ ^ (3 : ℝ≥0∞).toReal) =
        fun x => E x ^ 3 := by
      funext x
      change ‖E x‖ ^ (3 : ℝ≥0∞).toReal = E x ^ 3
      rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (hpos x)]
      exact Real.rpow_natCast (E x) 3
    rwa [hEq] at hi
  have hLpF (p : ℝ≥0∞) : 0 ≤ lpFactor p := ENNReal.toReal_nonneg
  have hbound (p : ℝ≥0∞) (hp : lpFactor p ≤ 1 + lpFactor 2 + lpFactor 3)
      (h : lpNorm E p sphereSurfaceMeasure ≤ lpNorm E 6 sphereSurfaceMeasure * lpFactor p) :
      lpNorm E p sphereSurfaceMeasure ≤ annularReadBoundConstant * ε := by
    calc
      _ ≤ (21 * readNorm * ε) * lpFactor p :=
        h.trans (mul_le_mul_of_nonneg_right hn6 (hLpF p))
      _ ≤ (21 * readNorm * ε) * (1 + lpFactor 2 + lpFactor 3) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg (by norm_num) readNorm_nonnegative) hε)
      _ = _ := by unfold annularReadBoundConstant; ring
  refine ⟨h2, hI, ?_, ?_⟩
  · rw [power_of_lpNorm (n := 2) (by norm_num) (by simpa using h2) hpos]
    exact pow_le_pow_left₀ lpNorm_nonneg (hbound 2 (by linarith [hLpF 3]) hn2) _
  · rw [power_of_lpNorm (n := 3) (by norm_num) (by simpa using h3) hpos]
    exact pow_le_pow_left₀ lpNorm_nonneg (hbound 3 (by linarith [hLpF 2]) hn3) _


private theorem actual_gauge_inputs (O : Set E4) (g : E4 → SU2)
    (hg : ContDiffOn ℝ ∞ (fun z => (g z : Matrix2)) O) :
    ContDiffOn ℝ ∞ (fun z => star (g z : Matrix2)) O ∧
      (∀ z ∈ O, (g z : Matrix2) * star (g z : Matrix2) = 1 ∧
        star (g z : Matrix2) * (g z : Matrix2) = 1) ∧
      ∀ z ∈ O, (g z : Matrix2) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  exact ⟨realStar.contDiff.comp_contDiffOn hg,
    fun z _ => ⟨Unitary.mul_star_self_of_mem (g z).property.1, Unitary.star_mul_self_of_mem (g z).property.1⟩,
    fun z _ => (g z).property⟩

private theorem actual_matrixRows_smooth {a : Fin 4 → E4 → V} {O : Set E4}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) O) :
    ∀ i, ContDiffOn ℝ ∞ (matrixRows a i) O := by
  intro i
  have hEq : matrixRows a i = sameActualRead ∘ a i := by
    funext x
    exact (sameActualRead_eq (a i x)).symm
  rw [hEq]
  exact sameActualRead.contDiff.comp_contDiffOn (ha i)

private theorem congr_actual_cutRead (O : Set E4) (hO : IsOpen O) (r : ℝ)
    (hCut : ∀ p : S3, cutPoint r p ∈ O)
    (B A : Fin 4 → E4 → Matrix2) (hBA : ∀ i x, x ∈ O → B i x = A i x) :
    ambientConnNativeRead 0 r B = ambientConnNativeRead 0 r A := by
  unfold ambientConnNativeRead
  apply integral_congr_ae
  filter_upwards [] with p
  have hb (i : Fin 4) : B i (r • (p : E4)) = A i (r • (p : E4)) := hBA i _ (hCut p)
  have hd (i : Fin 4) : fderiv ℝ (B i) (r • (p : E4)) = fderiv ℝ (A i) (r • (p : E4)) := by
    have hEq : B i =ᶠ[𝓝 (r • (p : E4))] A i := Filter.Eventually.mono
      (hO.mem_nhds (hCut p) : ∀ᶠ z in 𝓝 (r • (p : E4)), z ∈ O) (fun z hz => hBA i z hz)
    exact hEq.fderiv_eq
  have he (i j k : Fin 4) : ambientConnCS B i j k (r • (p : E4)) =
      ambientConnCS A i j k (r • (p : E4)) := by
    simp only [ambientConnCS, ambientConnExterior, ambientConnCube, hb, hd]
  simp only [ambientConnNativeDensity, zero_add, he]

/-- The actual gauge on a selected sphere, not a substitute invariant or arbitrary integer. -/
def ActualSignedSelectedDegree (A a : Fin 4 → E4 → V) (g : E4 → SU2) (r : ℝ) (k : ℤ) : Prop :=
  (∃ (f : S3 → S3) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f),
    (∀ p : S3, gaugeRead 0 r (fun x => (g x : Matrix2)) p = (f p : E4)) ∧
    integralSingularHomologyMap 3 (⟨f, hf.continuous⟩ : ContinuousMap S3 S3) =
      k • (LinearMap.id : integralSingularHomology 3 S3 →ₗ[ℤ] integralSingularHomology 3 S3)) ∧
  ambientConnNativeRead 0 r (matrixRows a) - ambientConnNativeRead 0 r (matrixRows A) = -(k : ℝ)

theorem selected_cut_carries_original_signed_degree (O : Set E4) (hO : IsOpen O)
    (A a : Fin 4 → E4 → V) (g : E4 → SU2) (r : ℝ) (hr : 0 < r)
    (hCut : ∀ p : S3, cutPoint r p ∈ O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O)
    (hg : ContDiffOn ℝ ∞ (fun z => (g z : Matrix2)) O)
    (hRel : ∀ x ∈ O, ∀ m, derivativeRow (fun z => (g z : Matrix2)) m x =
      overlapRelativeRow (fun z => (g z : Matrix2)) a A m x) :
    ∃ k : ℤ, ActualSignedSelectedDegree A a g r k := by
  obtain ⟨hh, hInv, hSU⟩ := actual_gauge_inputs O g hg
  have hCut' : ∀ p : S3, (0 : E4) + r • (p : E4) ∈ O := by simpa [cutPoint] using hCut
  obtain ⟨f, hf, hfread, k, hk, _⟩ :=
    the_same_smooth_native_sphere_has_its_actual_signed_integer_cs_period
      0 r O (matrixRows A) (fun z => (g z : Matrix2)) (fun z => star (g z : Matrix2))
      hr hO hCut' (actual_matrixRows_smooth hA) hg hh hInv hSU
  have h := congr_actual_cutRead O hO r hCut _ _ (actual_gaugeAmbient_eq O A a g hRel)
  exact ⟨k, ⟨f,hf,hfread,hk.1⟩, by rw [← h]; exact hk.2.1⟩

theorem original_selected_cut_has_quadratically_small_Chern_Simons_error
    (O : Set E4) (hO : IsOpen O) (A a : Fin 4 → E4 → V) (g : E4 → SU2)
    (r ε : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hCut : ∀ p : S3, cutPoint r p ∈ O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) O)
    (hg : ContDiffOn ℝ ∞ (fun z => (g z : Matrix2)) O)
    (hRel : ∀ x ∈ O, ∀ m, derivativeRow (fun z => (g z : Matrix2)) m x =
      overlapRelativeRow (fun z => (g z : Matrix2)) a A m x)
    (hN : size6 (normalTrace a r) ε) (hT : ∀ i, size6 (tangentTrace a r i) ε)
    (hDT : ∀ i j, size6 (tangentJet a r i j) ε)
    (k : ℤ) (hk : ActualSignedSelectedDegree A a g r k) :
    |ambientConnNativeRead 0 r (matrixRows A) - (k : ℝ)| ≤
      ((24 * annularReadBoundConstant ^ 2 + 32 * annularReadBoundConstant ^ 3) /
        (8 * Real.pi ^ 2)) * ε ^ 2 := by
  obtain ⟨hh, hInv, hSU⟩ := actual_gauge_inputs O g hg
  obtain ⟨hpos, hp, hj⟩ := physical_cut_supplies_full_row_envelopes O hO A a g r hr.le hr₁ hCut ha hRel
  obtain ⟨he₂,he₃,hpow₂,hpow₃⟩ :=
    physical_cut_errors_have_their_actual_two_and_three_moments a r ε hε hN hT hDT
  let E := fullEnvelope a r
  let B := gaugeAmbient (matrixRows A) (fun z => (g z : Matrix2)) (fun z => star (g z : Matrix2))
  have hE (p : S3) : 0 ≤ E p := add_nonneg (hpos p).1 (hpos p).2
  have hP' (p : S3) (i : Fin 3) (u v : Fin 2) :
      ‖sameSmoothTangentConnectionRows originalPositiveFrame 0 r B i p u v‖ ≤ E p :=
    (hp p i u v).trans (le_add_of_nonneg_right (hpos p).2)
  have hJ' (p : S3) (i j : Fin 3) (u v : Fin 2) :
      ‖sameSmoothTangentDerivativeRows originalPositiveFrame 0 r B i j p u v‖ ≤ E p :=
    (hj p i j u v).trans (le_add_of_nonneg_left (hpos p).1)
  have hCut' : ∀ p : S3, (0 : E4) + r • (p : E4) ∈ O := by simpa [cutPoint] using hCut
  obtain ⟨_, _, k', _, _, hSigned, hSize⟩ :=
    the_same_smooth_gauge_degree_feeds_its_actual_intrinsic_coulomb_read_bound originalPositiveFrame
       originalPositiveFrame_spec originalPositiveFrame_cont 0 r O (matrixRows A)
       (fun z => (g z : Matrix2)) (fun z => star (g z : Matrix2))
       hr hO hCut' (actual_matrixRows_smooth hA) hg hh hInv hSU
       E E annularReadBoundConstant ε (fun p => ⟨hE p,hE p⟩) hP' hJ' he₂ he₂ he₃
       annularReadBoundConstant_nonnegative hε hε₁ hpow₂ hpow₂ hpow₃
  have h := congr_actual_cutRead O hO r hCut _ _ (actual_gaugeAmbient_eq O A a g hRel)
  have hk' : (k' : ℝ) = (k : ℝ) := by
    change ambientConnNativeRead 0 r B - ambientConnNativeRead 0 r (matrixRows A) = -(k' : ℝ) at hSigned
    rw [h, hk.2] at hSigned
    linarith
  rwa [← hk']

private def csPunctured : Set E4 := {x : E4 | x ≠ 0}

private theorem cutPoint_nonzero (r : ℝ) (hr : 0 < r) (p : S3) : cutPoint r p ≠ 0 := by
  apply smul_ne_zero hr.ne'
  intro hz
  have hp : ‖(p : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  rw [hz, norm_zero] at hp
  norm_num at hp

private def dilationRows (B : Fin 4 → E4 → V) (s : ℝ) (i : Fin 4) (x : E4) : V :=
  s • B i (s • x)

private theorem dilation_matrixRows (B : Fin 4 → E4 → V) (s : ℝ) (i : Fin 4) (x : E4) :
    matrixRows (dilationRows B s) i x = s • matrixRows B i (s • x) := by
  simp only [matrixRows, dilationRows, ← sameActualRead_eq, map_smul]

private theorem fderiv_dilation_matrixRows (B : Fin 4 → E4 → V) (s : ℝ) (i : Fin 4) (x : E4)
    (hB : DifferentiableAt ℝ (matrixRows B i) (s • x)) (m : Fin 4) :
    fderiv ℝ (matrixRows (dilationRows B s) i) x (basis4 m) =
      s ^ 2 • fderiv ℝ (matrixRows B i) (s • x) (basis4 m) := by
  let L : E4 →L[ℝ] E4 := s • ContinuousLinearMap.id ℝ E4
  have h := ((hB.hasFDerivAt.comp x L.hasFDerivAt).const_smul s).fderiv
  have hrow := congrArg (fun D : E4 →L[ℝ] Matrix2 => D (basis4 m)) h
  rw [show matrixRows (dilationRows B s) i = fun z => s • matrixRows B i (s • z) from
    funext (dilation_matrixRows B s i)]
  change fderiv ℝ (fun z => s • matrixRows B i (s • z)) x (basis4 m) =
    s • fderiv ℝ (matrixRows B i) (s • x) (s • basis4 m) at hrow
  rwa [map_smul, smul_smul, ← pow_two] at hrow

private theorem actual_ambient_cs_dilation (B : Fin 4 → E4 → V) (s : ℝ) (x : E4)
    (hB : ∀ i, DifferentiableAt ℝ (matrixRows B i) (s • x)) (i j k : Fin 4) :
    ambientConnCS (matrixRows (dilationRows B s)) i j k x =
      s ^ 3 • ambientConnCS (matrixRows B) i j k (s • x) := by
  have hd (i j : Fin 4) : ambientConnExterior (matrixRows (dilationRows B s)) i j x =
      s ^ 2 • ambientConnExterior (matrixRows B) i j (s • x) := by
    simp only [ambientConnExterior, fderiv_dilation_matrixRows B s _ x (hB _), smul_sub]
  have hc (i j k : Fin 4) : ambientConnCube (matrixRows (dilationRows B s)) i j k x =
      s ^ 3 • ambientConnCube (matrixRows B) i j k (s • x) := by
    simp only [ambientConnCube, dilation_matrixRows, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add, smul_sub]
    simp only [show s * (s * s) = s ^ 3 by ring]
  have he (i j k : Fin 4) : matrixRows (dilationRows B s) i x *
      ambientConnExterior (matrixRows (dilationRows B s)) j k x =
      s ^ 3 • (matrixRows B i (s • x) * ambientConnExterior (matrixRows B) j k (s • x)) := by
    rw [dilation_matrixRows, hd, smul_mul_assoc, mul_smul_comm, smul_smul, show s * s ^ 2 = s ^ 3 by ring]
  unfold ambientConnCS
  rw [← Matrix.trace_smul]
  congr 1
  simp only [he, hc, smul_add, smul_comm (2 / 3 : ℂ) (s ^ 3)]

theorem selected_read_is_on_its_original_physical_radius (B : Fin 4 → E4 → V)
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) csPunctured) :
    ambientConnNativeRead 0 r (matrixRows (dilationRows B s)) =
      ambientConnNativeRead 0 (s * r) (matrixRows B) := by
  unfold ambientConnNativeRead
  apply integral_congr_ae
  filter_upwards [] with p
  have hPoint : s • cutPoint r p = cutPoint (s * r) p := smul_smul s r (p : E4)
  have hdiff (i : Fin 4) : DifferentiableAt ℝ (matrixRows B i) (s • cutPoint r p) := by
    rw [hPoint]
    exact ((actual_matrixRows_smooth hB i).contDiffAt
      ((isOpen_ne : IsOpen csPunctured).mem_nhds (cutPoint_nonzero (s*r) (mul_pos hs hr) p))).differentiableAt (by simp)
  let flux (i : Fin 4) : ℂ :=
    (![ambientConnCS (matrixRows B) 1 2 3 (cutPoint (s*r) p),
       -ambientConnCS (matrixRows B) 0 2 3 (cutPoint (s*r) p),
        ambientConnCS (matrixRows B) 0 1 3 (cutPoint (s*r) p),
       -ambientConnCS (matrixRows B) 0 1 2 (cutPoint (s*r) p)] : Fin 4 → ℂ) i
  have hf (i : Fin 4) :
      (![ambientConnCS (matrixRows (dilationRows B s)) 1 2 3 (cutPoint r p),
         -ambientConnCS (matrixRows (dilationRows B s)) 0 2 3 (cutPoint r p),
          ambientConnCS (matrixRows (dilationRows B s)) 0 1 3 (cutPoint r p),
         -ambientConnCS (matrixRows (dilationRows B s)) 0 1 2 (cutPoint r p)] : Fin 4 → ℂ) i =
      s^3 • flux i := by
    fin_cases i <;> simp [flux, actual_ambient_cs_dilation B s _ hdiff, hPoint]
  unfold ambientConnNativeDensity
  simp only [zero_add]
  change r ^ 3 * (∑ i, (p : E4) i *
      ((![ambientConnCS (matrixRows (dilationRows B s)) 1 2 3 (cutPoint r p),
       -ambientConnCS (matrixRows (dilationRows B s)) 0 2 3 (cutPoint r p),
        ambientConnCS (matrixRows (dilationRows B s)) 0 1 3 (cutPoint r p),
       -ambientConnCS (matrixRows (dilationRows B s)) 0 1 2 (cutPoint r p)] : Fin 4 → ℂ) i).re) /
      (8 * Real.pi ^ 2) =
    (s*r)^3 * (∑ i, (p : E4) i * (flux i).re) / (8 * Real.pi ^ 2)
  simp only [hf, Complex.smul_re, smul_eq_mul]
  rw [mul_pow, Finset.mul_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem positive_stereographic_rows_smooth (A : Fin 4 → E4 → V)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) :
    ∀ k, ContDiffOn ℝ ∞
      (fun x => ∑ i : Fin 4, S4StereographicTransitionPositive.jacobian x i k •
        A i (S4StereographicTransitionPositive.transition x)) csPunctured := by
  intro k
  have hT := OriginalInfinityTransitionHasItsActualConformalJacobian.the_actual_infinity_transition_has_its_same_conformal_jacobian.2.1
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ S4StereographicTransitionPositive.transition) csPunctured :=
    hT.fderiv_of_isOpen isOpen_ne (by simp)
  apply ContDiffOn.sum
  intro i _
  have hCol : ContDiffOn ℝ ∞ (fun x => fderiv ℝ S4StereographicTransitionPositive.transition x
      (S4StereographicMetric.basis k)) csPunctured := hD.clm_apply contDiffOn_const
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hCol
  have hj := hp.congr (fun x hx =>
    (S4StereographicTransitionPositive.transition_derivative_positive x hx).2.2.1 i k)
  exact hj.smul ((hA i).comp_contDiffOn hT)

private theorem dilationRows_smooth {B : Fin 4 → E4 → V} (hB : ∀ i, ContDiffOn ℝ ∞ (B i) csPunctured)
    {O : Set E4} (hO : O ⊆ csPunctured) (s : ℝ) (hs : 0 < s) :
    ∀ i, ContDiffOn ℝ ∞ (dilationRows B s i) O := by
  intro i
  have hL : ContDiff ℝ ∞ (fun x : E4 => s • x) := contDiff_id.const_smul s
  exact (((hB i).comp hL.contDiffOn (fun x hx => smul_ne_zero hs.ne' (hO hx))).const_smul s)

/-- Same cut, same gauge, same positive stereographic radius and same integer.
The only limiting assertion is along the actual selected late annular sequence. -/
def B2764SelectedSequenceClause (NGlue : ℕ) (r s : ℕ → ℝ)
    (B : Fin 4 → E4 → V) (a : ℕ → Fin 4 → E4 → V) (g : ℕ → E4 → SU2) : Prop :=
  ∃ k : ℕ → ℤ,
    (∀ l, NGlue ≤ l →
      0 < s l * r l ∧
      ActualSignedSelectedDegree (dilationRows B (s l)) (a l) (g l) (r l) (k l) ∧
      ambientConnNativeRead 0 (r l) (matrixRows (dilationRows B (s l))) =
        ambientConnNativeRead 0 (s l * r l) (matrixRows B)) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N : ℕ, NGlue ≤ N ∧ ∀ l, N ≤ l →
      |ambientConnNativeRead 0 (s l * r l) (matrixRows B) - (k l : ℝ)| ≤
        ((24 * annularReadBoundConstant ^ 2 + 32 * annularReadBoundConstant ^ 3) /
          (8 * Real.pi ^ 2)) * ε ^ 2)

private theorem original_selected_L6_trace_sequence_supplies_its_own_degree_bound
    (O : Set E4) (hO : IsOpen O) (hNonzero : O ⊆ csPunctured)
    (NGlue : ℕ) (r s : ℕ → ℝ) (B : Fin 4 → E4 → V)
    (a : ℕ → Fin 4 → E4 → V) (g : ℕ → E4 → SU2)
    (hs : ∀ l, 0 < s l) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) csPunctured)
    (hcut : ∀ l, NGlue ≤ l → 0 < r l ∧ r l ≤ 1 ∧ ∀ p : S3, cutPoint (r l) p ∈ O)
    (ha : ∀ l, NGlue ≤ l → ∀ i, ContDiffOn ℝ ∞ (a l i) O)
    (hg : ∀ l, NGlue ≤ l → ContDiffOn ℝ ∞ (fun z => (g l z : Matrix2)) O)
    (hRel : ∀ l, NGlue ≤ l → ∀ x ∈ O, ∀ m,
      derivativeRow (fun z => (g l z : Matrix2)) m x =
        overlapRelativeRow (fun z => (g l z : Matrix2)) (a l) (dilationRows B (s l)) m x)
    (hSmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, NGlue ≤ N ∧ ∀ l, N ≤ l →
      size6 (normalTrace (a l) (r l)) ε ∧
      (∀ i, size6 (tangentTrace (a l) (r l) i) ε) ∧
      ∀ i j, size6 (tangentJet (a l) (r l) i j) ε) :
    B2764SelectedSequenceClause NGlue r s B a g := by
  classical
  have hPeriods (l : ℕ) (hl : NGlue ≤ l) :
      ∃ k : ℤ, ActualSignedSelectedDegree (dilationRows B (s l)) (a l) (g l) (r l) k :=
    selected_cut_carries_original_signed_degree O hO _ _ _ _ (hcut l hl).1 (hcut l hl).2.2
      (dilationRows_smooth hB hNonzero _ (hs l)) (hg l hl) (hRel l hl)
  let ks : ℕ → ℤ := fun l => if hl : NGlue ≤ l then Classical.choose (hPeriods l hl) else 0
  have hk (l : ℕ) (hl : NGlue ≤ l) :
      ActualSignedSelectedDegree (dilationRows B (s l)) (a l) (g l) (r l) (ks l) := by
    simpa [ks, dite_eq_left hl] using Classical.choose_spec (hPeriods l hl)
  have hPhys (l : ℕ) (hl : NGlue ≤ l) :
      ambientConnNativeRead 0 (r l) (matrixRows (dilationRows B (s l))) =
        ambientConnNativeRead 0 (s l * r l) (matrixRows B) :=
    selected_read_is_on_its_original_physical_radius B (s l) (r l) (hs l) (hcut l hl).1 hB
  refine ⟨ks, fun l hl => ⟨mul_pos (hs l) (hcut l hl).1, hk l hl, hPhys l hl⟩, ?_⟩
  intro ε hε hε₁
  obtain ⟨N,hN,hRows⟩ := hSmall ε hε
  refine ⟨N,hN,fun l hl => ?_⟩
  let hb := hN.trans hl
  obtain ⟨hNorm,hTan,hDer⟩ := hRows l hl
  rw [← hPhys l hb]
  exact original_selected_cut_has_quadratically_small_Chern_Simons_error
    O hO (dilationRows B (s l)) (a l) (g l) (r l) ε (hcut l hb).1 (hcut l hb).2.1
    hε.le hε₁ (hcut l hb).2.2 (dilationRows_smooth hB hNonzero _ (hs l)) (ha l hb) (hg l hb)
    (hRel l hb) hNorm hTan hDer (ks l) (hk l hb)


open Bundle
open scoped BoundedContinuousFunction Matrix
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf NativeCoulombStageBounds stageEnergy)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits (IsActualOverlapCompactExhaustion)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits (ExhaustedOverlapRowsOf)
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (stageCurvature)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitOrderedJet)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open ASDGeometry (pairFirst pairSecond complementaryPair)
open S4StereographicTransitionPositive (transition jacobian)

def ExpectedWholeB2764 : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (ν ell : ℕ) [NeZero ν] (K₀ O U : Set E4) (θ : E4 → ℝ) (g₀ : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (M E₀ : ℝ),
    let raw := fun n => nativeObservedEnergyDensity g₀ (A n) (J n)
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g₀ (A n) (J n)
    let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
    let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
    let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
    let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (raw n x))
    let cutoffMeasure := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
    IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    Measurable g₀ →
    (∀ i j, ContinuousOn (fun x => g₀ x i j) K₀ ∧ ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
    (∀ x ∈ K₀, (g₀ x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ E₀ → (∀ n, (∫ x in K₀, raw n x) ≤ E₀) →
    0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
      eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
    ∃ (XAtlas : Submodule ℝ (Jet 2)) (trAtlas : BoundaryTrace 2 XAtlas)
      (εAtlas δAtlas EAtlas QAtlas C₃Atlas C₆Atlas C_secAtlas : ℝ),
      actualTraceGraph XAtlas trAtlas ∧ IsClosed (XAtlas : Set (Jet 2)) ∧ CompleteSpace XAtlas ∧
      0 < εAtlas ∧ 0 < δAtlas ∧ 0 < EAtlas ∧ 0 ≤ QAtlas ∧ 0 < C₃Atlas ∧ 0 < C₆Atlas ∧ 0 < C_secAtlas ∧
    ∀ (x₀ : E4) (a₀ budget : ℝ) (z₀ : ℕ → E4) (r₀ : ℕ → ℝ),
      let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
      x₀ ∈ U → g₀ x₀ = 1 → 0 < a₀ → 0 < budget →
      (∀ (k : ℤ) x, x ∈ U → centered k x ∈ U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (centered k x))) →
      Tendsto z₀ atTop (𝓝 x₀) → Tendsto r₀ atTop (𝓝 0) →
      (∃ᶠ n in atTop, ENNReal.ofReal a₀ ≤ observed n (Metric.closedBall (z₀ n) (r₀ n))) →
    (∀ n, EqOn (e n) (raw n) U) ∧
    ∃ (s₀ : ℕ → ℕ) (mass : Measure E4) (N : ℕ)
      (cover : Finset E4) (α R : ℝ) (y : ℕ → E4) (ρ : ℕ → ℝ),
      let baseIndex := fun n => s₀ (n + N)
      let baseMap := fun n (x : E4) => y n + ρ n • x
      let baseEnergy := fun n x => (ρ n)^4 * e (baseIndex n) (baseMap n x)
      let window := Metric.closedBall (0 : E4) 8
      StrictMono s₀ ∧ IsFiniteMeasure mass ∧
      mass K₀ᶜ = 0 ∧ mass Set.univ ≤ ENNReal.ofReal E₀ ∧ ENNReal.ofReal a₀ ≤ mass {x₀} ∧
      (∀ φ : E4 →ᵇ ℝ, Tendsto (fun n => ∫ x, φ x ∂(cutoffMeasure (s₀ n)))
        atTop (𝓝 (∫ x, φ x ∂mass))) ∧
      0 < α ∧ α < εAtlas^2 ∧ α < (mass {x₀}).toReal ∧ 0 < R ∧ (cover.card : ℝ) * α < budget ∧
      (cover : Set E4) ⊆ window ∧ (∀ x ∈ window, ∃ z ∈ cover, x ∈ Metric.ball z 1) ∧
      Tendsto y atTop (𝓝 x₀) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ n, y n ∈ Metric.closedBall x₀ R ∧ 0 < ρ n ∧ ρ n ≤ R ∧
        Metric.closedBall (y n) (ρ n) ⊆ U ∧
        (∫ x in Metric.closedBall (y n) (ρ n), e (baseIndex n) x) = α ∧
        ∀ w ∈ Metric.closedBall x₀ R, ∀ h ≤ ρ n,
          cutoffMeasure (baseIndex n) (Metric.closedBall w h) ≤ ENNReal.ofReal α) ∧
      (∀ n, Integrable (baseEnergy n) (volume : Measure E4)) ∧
      (∀ n (Q : Set E4), MeasurableSet Q →
        (∫ x in Q, baseEnergy n x) = (∫ x in baseMap n '' Q, e (baseIndex n) x)) ∧
      (∀ᶠ n in atTop, ∀ x ∈ window, baseMap n x ∈ Metric.closedBall x₀ R) ∧
      (∀ᶠ n in atTop, ∀ z ∈ window, ∀ h : ℝ, h ≤ 1 →
        (∫ x in Metric.closedBall z h, baseEnergy n x) ≤ α) ∧
      (∀ᶠ n in atTop, (∫ x in window, baseEnergy n x) ≤ (cover.card : ℝ) * α) ∧
      (∀ (Cpt : Set E4) (radius : E4 → ℝ), IsCompact Cpt →
        (∀ c ∈ Cpt, 0 < radius c ∧ radius c ≤ 1 / 8) →
        let base := baseMap
        let l := fun n c => ρ n * radius c
        let ψ := fun n c (x : E4) => base n c + l n c • x
        let eChart := fun n c x => (l n c)^4 * e (baseIndex n) (ψ n c x)
        let plateauCoord := Metric.closedBall (0 : E4) 1
        let core := Metric.closedBall (0 : E4) (1 / 8)
        let chart := fun c (x : E4) => c + radius c • x
        let small := fun c => core ∩ chart c ⁻¹' plateauCoord
        ∃ (centers : Finset E4) (N : ℕ) (fAtlas : ℕ → E4 → E4 → ℝ)
          (sAtlas : (↑centers : Set E4) → ℕ → NativeCoulombStage XAtlas),
          let tail := fun n : ℕ => n + N
          (centers : Set E4) ⊆ Cpt ∧
          Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
          StrictMono tail ∧ (∀ n, (∫ x in Cpt, baseEnergy (tail n) x) ≤ (centers.card : ℝ) * α) ∧
        (∀ c (hc : c ∈ centers),
          ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → MetricField)
            (d : ℕ → E4 → ℝ) (normal : ℕ → Sphere → Fin 4 → ℝ)
            (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
            (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
            (Ain a : ℕ → Fin 4 → XAtlas) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
            let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
            let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
            let fixed := ∀ n (k : ℤ), integerDeck ν k (base n c - x₀) = base n c - x₀
            (∀ n, sAtlas ⟨c, hc⟩ n =
              { a := a n
                a₄ := a₄ n
                aGauge := aGauge n
                rawCurvature := fun i j x => F n i j x
                ξ := fun x p => (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p
                q := q n
                G := G n
                gm := gm n
                d := d n
                normal := normal n
                scale := l (tail n) c
                Γ := Γ n
                e := eChart (tail n) c }) ∧
            (fixed → localOrder = ν) ∧ (¬ fixed → localOrder = 1) ∧
            (∀ n k x, ψ (tail n) c (integerDeck localOrder k x) =
              x₀ + integerDeck localOrder k (ψ (tail n) c x - x₀)) ∧
            (∀ n, 0 < l (tail n) c ∧ l (tail n) c ≤ 1 ∧ ψ (tail n) c '' ClosedBall ⊆ U) ∧
            (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
            (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ (tail n) c x) ∧
              q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
            (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
            (∀ n, Measurable (gm n)) ∧
            (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
            (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
            (∀ n x j i k, x ∈ Metric.closedBall (0 : E4) (3 / 16) →
              Γ n x j i k = OriginalMovedRescalingCombinesItsActualMetricAndForcing.nativeChristoffel (q n) x j i k) ∧
            (∀ εAtlas' : ℝ, 0 < εAtlas' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
              ‖gm n x - 1‖ ≤ εAtlas') ∧
            (∀ εAtlas' : ℝ, 0 < εAtlas' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
              ∀ i j, ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ εAtlas') ∧
            (∀ εAtlas' : ℝ, 0 < εAtlas' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
              ∀ i j k, ‖Γ n x j i k‖ ≤ εAtlas') ∧
            (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x =>
              l (tail n) c • A (baseIndex (tail n)) i (ψ (tail n) c x)) ∧
            (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ] fun x =>
              (l (tail n) c)^2 • J (baseIndex (tail n)) j i (ψ (tail n) c x)) ∧
            (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x =>
              (l (tail n) c)^2 • F₀ (baseIndex (tail n)) (ψ (tail n) c x) i j) ∧
            (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
              ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
            (∀ n (k : ℤ), (fun x => aGauge n (integerDeck localOrder k x)) =ᵐ[μ]
              fun x => integerLift localOrder ell k * aGauge n x * (integerLift localOrder ell k)⁻¹) ∧
            (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
              (aGauge n x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
                matrixRead ((a n i).val.1 x) * (aGauge n x : Matrix2)) ∧
            (∀ n, ‖a₄ n‖ ≤ δAtlas ∧ traceNormal trAtlas (normal n) (a n) =ᵐ[σ] (0 : Sphere → V) ∧
              metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
              SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) EAtlas 8 QAtlas C₃Atlas C₆Atlas C_secAtlas M) ∧
            (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
            (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
            (∀ n p, MemLp (fun x => (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p)
              ⊤ (physicalVolume Ball (d n)) ∧
              eLpNorm (fun x => (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p)
                ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((l (tail n) c)^2 * M)) ∧
            (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
              let ξ := (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p
              ‖ξ‖ ≤ (l (tail n) c)^2 * M ∧
                positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ) ∧
            (∀ n, f n =ᵐ[μ] eChart (tail n) c) ∧
            (∀ n, Integrable (eChart (tail n) c) (volume : Measure E4) ∧
              (∫ x in Ball, eChart (tail n) c x) < εAtlas^2) ∧
            (∀ n, (∫ x in Metric.closedBall (0 : E4) (1 / 8), f n x) =
              (∫ x in Metric.closedBall (0 : E4) (1 / 8), eChart (tail n) c x)) ∧
            (∀ n (B : Set E4), MeasurableSet B →
              (∫ x in B, eChart (tail n) c x) =
                (∫ x in ψ (tail n) c '' B, e (baseIndex (tail n)) x)) ∧
            (∀ n x, fAtlas n c x = f n x)) ∧
        (plateauCoord ⊆ Cpt →
          ∃ (c : E4) (t : ℕ → ℕ) (β : ℝ) (hc : c ∈ centers),
            StrictMono t ∧
            0 < α / (centers.card : ℝ) ∧ α / (centers.card : ℝ) ≤ β ∧ β ≤ α ∧
            MeasurableSet (small c) ∧ small c ⊆ Ball ∧
            (∀ n, ψ (tail (t n)) c '' small c =
              Metric.closedBall (y (tail (t n))) (ρ (tail (t n))) ∩
                Metric.closedBall (base (tail (t n)) c) (ρ (tail (t n)) * radius c / 8)) ∧
            (∀ n, (∫ x in small c, fAtlas (t n) c x) =
              (∫ x in ψ (tail (t n)) c '' small c, e (baseIndex (tail (t n))) x)) ∧
            (∀ n, α / (centers.card : ℝ) ≤ (∫ x in small c, fAtlas (t n) c x)) ∧
            (∀ n, (∫ x in core, fAtlas (t n) c x) =
              (∫ x in ψ (tail (t n)) c '' core, e (baseIndex (tail (t n))) x)) ∧
            Tendsto (fun n => ∫ x in core, fAtlas (t n) c x) atTop (𝓝 β) ∧
            ∃ (r : ℕ → ℕ)
              (L : (↑centers : Set E4) → NativeCoulombLimit (Metric.closedBall (0 : E4) (3 / 16)) m),
              StrictMono r ∧
              (∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) core basisColor
                (sAtlas i ∘ t ∘ r) (L i)) ∧
              (∀ i n x, stageEnergy (sAtlas i n) x = fAtlas n i.val x) ∧
              (∫ x in core, coordinateTwoSquare (actualCommonLimitCurvature basisColor (L ⟨c, hc⟩) x)) =
                β ∧
              ¬ (∀ᵐ x ∂((volume : Measure E4).restrict core), ∀ i j,
                actualCommonLimitCurvature basisColor (L ⟨c, hc⟩) x i j = 0))) ∧
       (∀ (r : ℝ), 0 < r → r ≤ 1 / 8 →
          let I := ℕ × DeckGroup ν
          let K := Metric.closedBall (0 : E4) (3 / 16)
          let P := Metric.closedBall (0 : E4) (1 / 8)
          ∃ (Odeck : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (z : I → E4)
            (N localOrder : I → ℕ) (_ : ∀ i, NeZero (localOrder i))
            (s : I → ℕ → NativeCoulombStage XAtlas) (v : I → ℕ → GaugeSecondJet)
            (Ain : I → ℕ → Fin 4 → XAtlas) (f : I → ℕ → E4 → ℝ),
            (∀ (k : ℤ) x, Odeck (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) ∧
            (∀ x : E4, Odeck 1 x = x) ∧
            (∀ γ δ x, Odeck (γ * δ) x = Odeck γ (Odeck δ x)) ∧
            (∀ n γ δ, z (n, γ * δ) = Odeck γ (z (n, δ))) ∧
            (∀ x : E4, ∃ i : I, x ∈ Metric.ball (z i) (r / 8)) ∧
            (∀ c : I,
              let l := fun n => ρ n * r
              let ψ := fun n (x : E4) => baseMap n (z c) + l n • x
              let eChart := fun n x => (l n)^4 * e (baseIndex n) (ψ n x)
              let fixed := ∀ n (k : ℤ), integerDeck ν k (baseMap n (z c) - x₀) = baseMap n (z c) - x₀
              let tail := fun n : ℕ => n + N c
              NativeCoulombStageBounds basisColor K EAtlas 8 QAtlas C₃Atlas C₆Atlas
                C_secAtlas δAtlas M (s c) ∧
              (fixed → localOrder c = ν) ∧ (¬ fixed → localOrder c = 1) ∧
              (∀ n, (s c n).scale = l (tail n) ∧ (s c n).e = eChart (tail n) ∧
                0 < l (tail n) ∧ l (tail n) ≤ 1 ∧ ψ (tail n) '' ClosedBall ⊆ U) ∧
              (∀ n x, x ∈ ClosedBall → (s c n).q x = g₀ (ψ (tail n) x)) ∧
              (∀ n k x, ψ (tail n) (integerDeck (localOrder c) k x) =
                x₀ + integerDeck (localOrder c) k (ψ (tail n) x - x₀)) ∧
              (∀ n i, (fun x => (Ain c n i).val.1 x) =ᵐ[μ] fun x =>
                l (tail n) • A (baseIndex (tail n)) i (ψ (tail n) x)) ∧
              (∀ n j i, (fun x => (Ain c n i).val.2 j x) =ᵐ[μ] fun x =>
                (l (tail n))^2 • J (baseIndex (tail n)) j i (ψ (tail n) x)) ∧
              (∀ n i j, (s c n).rawCurvature i j =ᵐ[μ] fun x =>
                (l (tail n))^2 • F₀ (baseIndex (tail n)) (ψ (tail n) x) i j) ∧
              (∀ n, weakMatrixSecond (v c n) ∧
                ((fun x : E4 => (v c n).1 x) =ᵐ[μ] fun x => ((s c n).aGauge x : Matrix2))) ∧
              (∀ n k, (fun x : E4 => (s c n).aGauge (integerDeck (localOrder c) k x)) =ᵐ[μ]
                fun x => integerLift (localOrder c) ell k * (s c n).aGauge x * (integerLift (localOrder c) ell k)⁻¹) ∧
              (∀ n, ∀ᵐ x ∂μ, ∀ i, (v c n).2.1 i x =
                ((s c n).aGauge x : Matrix2) * matrixRead ((Ain c n i).val.1 x) -
                  matrixRead (((s c n).a i).val.1 x) * ((s c n).aGauge x : Matrix2)) ∧
              (∀ n x, stageEnergy (s c n) x = f c n x) ∧
              (∀ n, Integrable (eChart (tail n)) (volume : Measure E4) ∧
                (∫ x in Ball, eChart (tail n) x) < εAtlas^2) ∧
              (∀ n, (∫ x in P, f c n x) = (∫ x in P, eChart (tail n) x)) ∧
              (∀ n (B : Set E4), MeasurableSet B →
                (∫ x in B, eChart (tail n) x) = (∫ x in ψ (tail n) '' B, e (baseIndex (tail n)) x))) ∧
            ∃ (centers : Finset E4) (offset : ℕ) (fAtlas : ℕ → E4 → E4 → ℝ)
              (sAtlas : (↑centers : Set E4) → ℕ → NativeCoulombStage XAtlas)
              (c₀ : E4) (hc₀ : c₀ ∈ centers) (t₀ r₀ : ℕ → ℕ) (β : ℝ)
              (L₀ : (↑centers : Set E4) → NativeCoulombLimit K m)
              (v₀ : ℕ → GaugeSecondJet) (Ain₀ : ℕ → Fin 4 → XAtlas)
              (localOrder₀ : ℕ) (_ : NeZero localOrder₀),
              let i₀ : (↑centers : Set E4) := ⟨c₀, hc₀⟩
              let tail := fun n : ℕ => n + offset
              let l := fun n => ρ n * r
              let ψ₀ := fun n (x : E4) => baseMap n c₀ + l n • x
              let eChart₀ := fun n x => (l n)^4 * e (baseIndex n) (ψ₀ n x)
              let fixed₀ := ∀ n (k : ℤ), integerDeck ν k (baseMap n c₀ - x₀) = baseMap n c₀ - x₀
              let startAll := fun i : Option I => i.elim offset N
              let stageAll := fun i : Option I => i.elim (sAtlas i₀) s
              let centerAll := fun i : Option I => i.elim c₀ z
              let t := fun n => t₀ (r₀ n) + offset
              (centers : Set E4) ⊆ Metric.closedBall (0 : E4) 1 ∧
              StrictMono t₀ ∧ StrictMono r₀ ∧
              0 < α / (centers.card : ℝ) ∧ α / (centers.card : ℝ) ≤ β ∧ β ≤ α ∧
              (∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) P
                basisColor (sAtlas i ∘ t₀ ∘ r₀) (L₀ i)) ∧
              (∀ i n x, stageEnergy (sAtlas i n) x = fAtlas n i.val x) ∧
              (∀ i, NativeCoulombStageBounds basisColor K EAtlas 8 QAtlas C₃Atlas C₆Atlas
                C_secAtlas δAtlas M (sAtlas i)) ∧
              (∀ n, (sAtlas i₀ n).scale = l (tail n) ∧ (sAtlas i₀ n).e = eChart₀ (tail n) ∧
                0 < l (tail n) ∧ l (tail n) ≤ 1 ∧ ψ₀ (tail n) '' ClosedBall ⊆ U) ∧
              (∀ n x, x ∈ ClosedBall → (sAtlas i₀ n).q x = g₀ (ψ₀ (tail n) x)) ∧
              (fixed₀ → localOrder₀ = ν) ∧ (¬ fixed₀ → localOrder₀ = 1) ∧
              (∀ n k x, ψ₀ (tail n) (integerDeck localOrder₀ k x) =
                x₀ + integerDeck localOrder₀ k (ψ₀ (tail n) x - x₀)) ∧
              (∀ n k, (fun x : E4 => (sAtlas i₀ n).aGauge (integerDeck localOrder₀ k x)) =ᵐ[μ]
                fun x => integerLift localOrder₀ ell k * (sAtlas i₀ n).aGauge x * (integerLift localOrder₀ ell k)⁻¹) ∧
              (∀ n i, (fun x => (Ain₀ n i).val.1 x) =ᵐ[μ] fun x =>
                l (tail n) • A (baseIndex (tail n)) i (ψ₀ (tail n) x)) ∧
              (∀ n j i, (fun x => (Ain₀ n i).val.2 j x) =ᵐ[μ] fun x =>
                (l (tail n))^2 • J (baseIndex (tail n)) j i (ψ₀ (tail n) x)) ∧
              (∀ n i j, (sAtlas i₀ n).rawCurvature i j =ᵐ[μ] fun x =>
                (l (tail n))^2 • F₀ (baseIndex (tail n)) (ψ₀ (tail n) x) i j) ∧
              (∀ n, weakMatrixSecond (v₀ n) ∧
                ((fun x : E4 => (v₀ n).1 x) =ᵐ[μ] fun x => ((sAtlas i₀ n).aGauge x : Matrix2))) ∧
              (∀ n, ∀ᵐ x ∂μ, ∀ i, (v₀ n).2.1 i x =
                ((sAtlas i₀ n).aGauge x : Matrix2) * matrixRead ((Ain₀ n i).val.1 x) -
                  matrixRead (((sAtlas i₀ n).a i).val.1 x) * ((sAtlas i₀ n).aGauge x : Matrix2)) ∧
              (∀ n B, MeasurableSet B →
                (∫ x in B, eChart₀ (tail n) x) = ∫ x in ψ₀ (tail n) '' B, e (baseIndex (tail n)) x) ∧
              (∀ x : E4, ∃ i : Option I, x ∈ Metric.ball (centerAll i) (r / 8)) ∧
              ∃ (r₁ : ℕ → ℕ) (start : Option I → ℕ) (L : Option I → NativeCoulombLimit K m),
                StrictMono r₁ ∧ start none = 0 ∧
                L none = ⟨(L₀ i₀).reps ∘ r₁, (L₀ i₀).value, (L₀ i₀).jet⟩ ∧
                (∀ i n, startAll i ≤ t (r₁ (start i + n))) ∧
                (∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) P basisColor
                  (fun n => stageAll i (t (r₁ (start i + n)) - startAll i)) (L i)) ∧
                NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) P basisColor
                  (sAtlas i₀ ∘ t₀ ∘ r₀ ∘ r₁) (L none) ∧
                (∫ x in P, coordinateTwoSquare (actualCommonLimitCurvature basisColor (L none) x)) = β ∧
                ¬ (∀ᵐ x ∂((volume : Measure E4).restrict P), ∀ i j,
                  actualCommonLimitCurvature basisColor (L none) x i j = 0) ∧
                let g := t ∘ r₁
                let T := fun i j (x : E4) => r⁻¹ • (centerAll i - centerAll j) + x
                let Uloc := Metric.ball (0 : E4) (1 / 8)
                let W := fun ij : Option I × Option I => Uloc ∩ T ij.1 ij.2 ⁻¹' Uloc
                let stored := fun i n => stageAll i (g n - startAll i)
                let u := fun i n => (stored i n).aGauge
                let a := fun i n k (x : E4) => ((stored i n).a k).val.1 x
                let J := fun i n l k (x : E4) => ((stored i n).a k).val.2 l x
                let h := fun (ij : Option I × Option I) n =>
                  overlapGaugeValue (u ij.1 n) (u ij.2 n ∘ T ij.1 ij.2)
                let b := fun i j n k x => a j n k (T i j x)
                let jb := fun i j n l k x => J j n l k (T i j x)
                let H₁ := fun (ij : Option I × Option I) n =>
                  overlapRelativeRow (h ij n) (a ij.1 n) (b ij.1 ij.2 n)
                let H₂ := fun (ij : Option I × Option I) n =>
                  overlapRelativeSecondRow (h ij n) (a ij.1 n) (b ij.1 ij.2 n) (J ij.1 n) (jb ij.1 ij.2 n)
                let ψ := fun n i (x : E4) => baseMap n (centerAll i) + (ρ n * r) • x
                (∀ i j, IsOpen (W (i,j)) ∧ T i j '' W (i,j) = W (j,i)) ∧
                (∀ n i j x, ψ n j (T i j x) = ψ n i x) ∧
                (∀ i j k x, T j k (T i j x) = T i k x) ∧
                (∀ ij n x, h ij n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                (∀ i n x, h (i,i) n x = 1) ∧
                (∀ i j k n x, h (i,j) n x * h (j,k) n (T i j x) = h (i,k) n x) ∧
                ∃ (Kex : (Option I × Option I) → ℕ → Set E4)
                  (C : (Option I × Option I) → ℝ),
                  (∀ ij, IsActualOverlapCompactExhaustion (W ij) (Kex ij) ∧ 0 ≤ C ij) ∧
                  (∀ ij, ∀ᶠ n in atTop,
                    let ν := (volume : Measure E4).restrict (W ij)
                    MatrixOverlapJet (W ij) (h ij n) (H₁ ij n) (H₂ ij n) ∧
                    (eLpNorm (h ij n) 6 ν).toReal ≤ C ij ∧
                    (∀ k, (eLpNorm (H₁ ij n k) 6 ν).toReal ≤ C ij) ∧
                    ∀ l k, (eLpNorm (H₂ ij n l k) 6 ν).toReal ≤ C ij) ∧
                  ∃ (r₂ : ℕ → ℕ) (startH : (Option I × Option I) → ℕ)
                    (Lh : ∀ ij n, OverlapWindowLimit (Kex ij n))
                    (H : (Option I × Option I) → E4 → Matrix2)
                    (DH : (Option I × Option I) → Fin 4 → E4 → Matrix2),
                    let Lr (i : Option I) : NativeCoulombLimit K m :=
                      ⟨(L i).reps ∘ (fun n => r₂ (start i + n) - start i), (L i).value, (L i).jet⟩
                    let aLim := fun i => nativeLimitValue basisColor (L i)
                    let bLim := fun i j k x => aLim j k (T i j x)
                    StrictMono r₂ ∧
                    (∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) P basisColor
                      (fun n => stored i (r₂ (start i + n))) (Lr i)) ∧
                    ExhaustedOverlapRowsOf W Kex
                      (fun ij n => h ij (r₂ (startH ij + n)))
                      (fun ij n => H₁ ij (r₂ (startH ij + n))) Lh H DH ∧
                    (∀ ij x, x ∈ W ij → H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                    (∀ i x, x ∈ W (i,i) → H (i,i) x = 1) ∧
                    (∀ i j k x, x ∈ W (i,j) → T i j x ∈ W (j,k) → x ∈ W (i,k) →
                      H (i,j) x * H (j,k) (T i j x) = H (i,k) x) ∧
                    (∀ i k, ContDiffOn ℝ ∞ (aLim i k) (Metric.ball (0 : E4) (3 / 16))) ∧
                    (∀ i j, ContDiffOn ℝ ∞ (H (i,j)) (W (i,j)) ∧
                      (∀ k, ContDiffOn ℝ ∞ (DH (i,j) k) (W (i,j))) ∧
                      ∀ k x, x ∈ W (i,j) →
                        derivativeRow (H (i,j)) k x = DH (i,j) k x ∧
                        derivativeRow (H (i,j)) k x = overlapRelativeRow (H (i,j)) (aLim i) (bLim i j) k x) ∧
                    (∫ x in P, coordinateTwoSquare (actualCommonLimitCurvature basisColor (Lr none) x)) = β ∧
                    ¬ (∀ᵐ x ∂((volume : Measure E4).restrict P), ∀ i j,
                      actualCommonLimitCurvature basisColor (Lr none) x i j = 0) ∧
                    (let ι := Option I
                      let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
                      let F := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
                      let I := 𝓘(ℝ, E)
                      let s := fun (_ : ι) => r
                      let f := fun (i : ι) (x : E4) => centerAll i + s i • x
                      let p := fun (i : ι) (y : E4) => (s i)⁻¹ • (y - centerAll i)
                      let Uphys := fun i => f i '' Uloc
                      let h := fun (i j : ι) x => H (i, j) (p i x)
                      let C := aLim
                      let B := fun i k y => (s i)⁻¹ • C i k (p i y)
                      let coeff := fun i (a b : Fin 2) (y v : E4) =>
                        ∑ k : Fin 4, v k • (matrixRead (B i k y)) a b
                      (∀ i y, y ∈ Uphys i → ∀ k l : Fin 4,
                        KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature
                          (fun k y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B i k y))
                          (fun j k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B i k y)) j) k l y =
                        (s i)⁻¹ ^ 2 • KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature
                          (fun k x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C i k x))
                          (fun j k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C i k x)) j) k l (p i y)) ∧
                      (let μP := (volume : Measure E4).restrict P
                       let μW := (volume : Measure E4).restrict Uloc
                       let O := Metric.ball (0 : E4) (3 / 16)
                       let Jcl := fun i d k => derivativeRow (C i k) d
                       let Jweak := fun i => nativeLimitOrderedJet basisColor (Lr i)
                       let Fweak := fun i => actualCommonLimitCurvature basisColor (Lr i)
                       let Fcl := fun i x => curvatureRow (fun k => C i k x) (fun d k => Jcl i d k x)
                       let Bq := fun i k x => matrixRead (C i k x)
                       let Bp := fun i k y => matrixRead (B i k y)
                       let Fq := fun i => nativeMatrixCurvature (Bq i)
                         (fun d k => derivativeRow (Bq i k) d)
                       let Fp := fun i => nativeMatrixCurvature (Bp i)
                         (fun d k => derivativeRow (Bp i k) d)
                       μW = μP ∧
                       (∀ i,
                         (∀ᵐ x ∂μP, ∀ d k, Jcl i d k x = Jweak i d k x) ∧
                         (∀ᵐ x ∂μP, ∀ k l, Fcl i x k l = Fweak i x k l) ∧
                         (∀ x ∈ O, ∀ k l, Fq i k l x = matrixRead (Fcl i x k l)) ∧
                         (∀ k l, ContDiffOn ℝ ∞ (Fq i k l) O ∧
                           MemLp (fun x => Fcl i x k l) 2 μP) ∧
                         (∀ x ∈ Uloc, ∀ q,
                           Fq i (pairFirst q) (pairSecond q) x +
                             Fq i (pairFirst (complementaryPair q))
                               (pairSecond (complementaryPair q)) x = 0) ∧
                         (∀ k l, Tendsto (fun n =>
                           eLpNorm (fun x => stageCurvature (stored i (r₂ (start i + n))) x k l -
                             Fcl i x k l) 2 μP) atTop (𝓝 0)) ∧
                         (∫ x in Uloc, coordinateTwoSquare (Fcl i x)) =
                           (∫ x in P, coordinateTwoSquare (Fweak i x))) ∧
                       (∀ i y, y ∈ Uphys i → ∀ q,
                           Fp i (pairFirst q) (pairSecond q) y +
                             Fp i (pairFirst (complementaryPair q))
                               (pairSecond (complementaryPair q)) y = 0) ∧
                       (∫ x in Uloc, coordinateTwoSquare (Fcl none x)) = β ∧
                       (∃ y ∈ Uphys none, ∃ k l, Fp none k l y ≠ 0)) ∧
                      ∃ indexAt : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ι, (∀ x, x ∈ Uphys (indexAt x)) ∧
                      (let Jcl := fun i d k => derivativeRow (C i k) d
                       let Fcl := fun i x => curvatureRow (fun k => C i k x) (fun d k => Jcl i d k x)
                       let Fv := fun i y k l => (s i)⁻¹ ^ 2 • Fcl i (p i y) k l
                       let Bp := fun i k y => matrixRead (B i k y)
                       let Fp := fun i => nativeMatrixCurvature (Bp i)
                         (fun d k => derivativeRow (Bp i k) d)
                       let fEnergy := fun y => coordinateTwoSquare (Fv (indexAt y) y)
                       (∀ i, IsOpen (Uphys i)) ∧
                       (∀ i y, y ∈ Uphys i →
                         (∀ k l, matrixRead (Fv i y k l) = Fp i k l y ∧ Fv i y k l = -Fv i y l k) ∧
                         ∀ q, Fv i y (pairFirst q) (pairSecond q) +
                           Fv i y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                       (∀ i j y, y ∈ Uphys i → y ∈ Uphys j → ∀ k l,
                         matrixRead (Fv i y k l) = h i j y * matrixRead (Fv j y k l) * (h i j y)ᴴ) ∧
                       (∀ i y, y ∈ Uphys i → fEnergy y = coordinateTwoSquare (Fv i y)) ∧
                       Continuous fEnergy ∧ (∀ y, 0 ≤ fEnergy y) ∧
                       (∀ i, (fun x => coordinateTwoSquare (actualCommonLimitCurvature basisColor (Lr i) x))
                         =ᵐ[(volume : Measure E4).restrict P] fun x => (s i)^4 * fEnergy (f i x)) ∧
                       (∀ i (Q : Set E4), MeasurableSet Q → Q ⊆ P →
                         (∫ y in f i '' Q, fEnergy y) = (∫ x in Q, coordinateTwoSquare (Fcl i x))) ∧
                       (∫ y in Uphys none, fEnergy y) = β ∧
                       (let q := fun n => baseEnergy (g (r₂ n))
                        (∀ n, Integrable (q n) (volume : Measure E4) ∧
                          (∀ x, 0 ≤ q n x) ∧ (∫ x, q n x ∂(volume : Measure E4)) ≤ E₀) ∧
                        (∀ i n, startAll i ≤ g (r₂ (start i + n)) ∧
                          ∀ x, (stored i (r₂ (start i + n))).e x =
                            (s i)^4 * q (start i + n) (f i x)) ∧
                        (∀ i (Q : Set E4), MeasurableSet Q → Q ⊆ f i '' P →
                          Tendsto (fun n => ∫ y in Q, ‖q n y - fEnergy y‖ ∂(volume : Measure E4))
                            atTop (𝓝 0)) ∧
                        (∀ (Q : Set E4), IsCompact Q →
                          Tendsto (fun n => ∫ y in Q, ‖q n y - fEnergy y‖ ∂(volume : Measure E4))
                            atTop (𝓝 0)) ∧
                        Integrable fEnergy (volume : Measure E4) ∧
                        0 < β ∧ β ≤ (∫ y, fEnergy y ∂(volume : Measure E4)) ∧
                        (∫ y, fEnergy y ∂(volume : Measure E4)) ≤ E₀ ∧
                        (∀ n, (∫ x in Metric.closedBall (0 : E4) 1, q n x) = α) ∧
                        (∫ x in Metric.closedBall (0 : E4) 1, fEnergy x) = α ∧
                        (∀ (S : Set E4), IsCompact S →
                          (∀ᶠ n in atTop, ∀ z ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
                            (∫ x in Metric.closedBall z a, q n x) ≤ α) ∧
                          (∀ z ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
                            (∫ x in Metric.closedBall z a, fEnergy x) ≤ α)) ∧
                        0 < α ∧ α ≤ (∫ y, fEnergy y ∂(volume : Measure E4)) ∧
                        (let Pstar := {x : E4 | x ≠ 0}
                         let Uinf := fun (i : ι) => Pstar ∩ transition ⁻¹' Uphys i
                         let Ainf := fun (i : ι) (k : Fin 4) (x : E4) =>
                           ∑ a : Fin 4, jacobian x a k • Bp i a (transition x)
                         let Finf := fun (i : ι) (x : E4) (k l : Fin 4) =>
                           ∑ a : Fin 4, ∑ b : Fin 4,
                             (jacobian x a k * jacobian x b l) • Fv i (transition x) a b
                         let Ginf := fun (i : ι) =>
                           nativeMatrixCurvature (Ainf i) (fun j k => derivativeRow (Ainf i k) j)
                         let fInf := fun (x : E4) => ((‖x‖ ^ 2)⁻¹) ^ 4 * fEnergy (transition x)
                         let exterior := fun (t : ℝ) => {y : E4 | t < ‖y‖}
                         let punctured := fun (t : ℝ) => {x : E4 | x ≠ 0 ∧ ‖x‖ < t}
                         Function.Involutive transition ∧
                         (∀ i, IsOpen (Uinf i)) ∧ (∀ x ∈ Pstar, x ∈ Uinf (indexAt (transition x))) ∧
                         (∀ i k, ContDiffOn ℝ ∞ (Ainf i k) (Uinf i)) ∧
                         (∀ i x, x ∈ Uinf i →
                           (∀ k l, matrixRead (Finf i x k l) = Ginf i k l x ∧
                             Finf i x k l = -Finf i x l k) ∧
                           (∀ p : Fin 6, Finf i x (pairFirst p) (pairSecond p) +
                             Finf i x (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0) ∧
                           coordinateTwoSquare (Finf i x) = fInf x) ∧
                         (∀ i j x, x ∈ Uinf i → x ∈ Uinf j → ∀ k l,
                           matrixRead (Finf i x k l) =
                             h i j (transition x) * matrixRead (Finf j x k l) * (h i j (transition x))ᴴ) ∧
                         (∀ Q : Set E4, MeasurableSet Q → Q ⊆ Pstar →
                           IntegrableOn fInf Q (volume : Measure E4) ∧
                           (∫ x in Q, fInf x ∂(volume : Measure E4)) =
                             ∫ y in transition '' Q, fEnergy y ∂(volume : Measure E4)) ∧
                         (∀ t : ℝ, 0 < t → transition '' punctured t⁻¹ = exterior t ∧
                           (∫ x in punctured t⁻¹, fInf x ∂(volume : Measure E4)) =
                             ∫ y in exterior t, fEnergy y ∂(volume : Measure E4)) ∧
                         (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
                           ∀ Q : Set E4, MeasurableSet Q → Q ⊆ punctured δ →
                             0 ≤ (∫ x in Q, fInf x ∂(volume : Measure E4)) ∧
                             (∫ x in Q, fInf x ∂(volume : Measure E4)) < ε)) ∧
                        (∃ (Gu : ι → E4 → SU2) (Av : Fin 4 → E4 → V),
                         let Am := fun k x => matrixRead (Av k x)
                         let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
                         let Fglobal := fun y k l => actualAd ((Gu (indexAt y) y)⁻¹) (Fv (indexAt y) y k l)
                         Gu (indexAt 0) 0 = 1 ∧
                         (∀ i, ContDiffOn ℝ ∞ (fun x => (Gu i x : Matrix2)) (Uphys i)) ∧
                         (∀ i j x, x ∈ Uphys i → x ∈ Uphys j →
                           (Gu i x : Matrix2) = h i j x * (Gu j x : Matrix2)) ∧
                         (∀ k, ContDiff ℝ ∞ (Av k)) ∧
                         (∀ i y, y ∈ Uphys i → ∀ k,
                           Am k y = (((Gu i y)⁻¹ : SU2) : Matrix2) *
                             (Bp i k y * (Gu i y : Matrix2) +
                               derivativeRow (fun z => (Gu i z : Matrix2)) k y)) ∧
                         (∀ i y, y ∈ Uphys i → ∀ k l,
                           Fglobal y k l = actualAd ((Gu i y)⁻¹) (Fv i y k l)) ∧
                         (∀ y, (∀ k l, matrixRead (Fglobal y k l) = Fm k l y ∧
                           Fglobal y k l = -Fglobal y l k) ∧
                           ∀ p : Fin 6, Fglobal y (pairFirst p) (pairSecond p) +
                           Fglobal y (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0) ∧
                         (∀ y, coordinateTwoSquare (Fglobal y) = fEnergy y) ∧
                         Integrable (fun y => coordinateTwoSquare (Fglobal y)) (volume : Measure E4) ∧
                         (let Fnormal := fun (k l : Fin 4) (x : E4) => Fglobal x k l
                            ∃ (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (tr : KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.BoundaryTrace 2 X) (δg ε C : ℝ),
                              KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.actualTraceGraph X tr ∧ IsClosed (X : Set (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) ∧ CompleteSpace X ∧
                              0 < δg ∧ 0 < ε ∧ 0 < C ∧
                              ∀ (ρ : ℝ), 0 < ρ →
                                let a : ℝ := 1/4
                                let a' : ℝ := 1/2
                                let b' : ℝ := 1
                                let b : ℝ := 2
                                let band := {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | a' ≤ ‖x‖ ∧ ‖x‖ ≤ b'}
                                let outer := {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | a < ‖x‖ ∧ ‖x‖ < b}
                                let B := fun i x => ∑ j : Fin 4, KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian x j i • Av j (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.transition x)
                                let Gv := fun i j x =>
                                  ∑ k : Fin 4, ∑ l : Fin 4, (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian x k i * KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian x l j) • Fnormal k l (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.transition x)
                                let Br := fun (r : ℝ) i x => r • B i (r • x)
                                let Gr := fun (r : ℝ) i j x => r ^ 2 • Gv i j (r • x)
                                let g : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField := fun _ => 1
                                let d : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ := fun _ => 1
                                ∃ (s δ : ℝ) (centers : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), 0 < s ∧ s ≤ 1 ∧ 0 < δ ∧ δ * b ≤ ρ⁻¹ ∧
                                  (centers : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) ⊆ band ∧ band ⊆ ⋃ c ∈ centers, Metric.ball c (s / 8) ∧
                                  (∀ c ∈ centers, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => c + s • x) '' KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.ClosedBall ⊆ outer) ∧
                                  ∃ R : ℝ, 0 < R ∧ R < δ ∧
                                  (⋃ n : ℕ, {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | (R / (2 : ℝ)^n) / 2 ≤ ‖x‖ ∧ ‖x‖ < R / (2 : ℝ)^n}) =
                                    Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) R \ {0} ∧
                                  (∀ n : ℕ, {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | (R / (2 : ℝ)^n) / 2 ≤ ‖x‖ ∧ ‖x‖ < R / (2 : ℝ)^n} ⊆
                                    ⋃ c ∈ centers, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (R / (2 : ℝ)^n) • (c + s • x)) ''
                                      Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1/8)) ∧
                                  (let rad := fun n : ℕ => R / (2 : ℝ)^n
                                   let ann := fun n : ℕ => {x : E4 | rad n / 4 < ‖x‖ ∧ ‖x‖ < 2 * rad n}
                                   let patch := fun n (c x : E4) => rad n • (c + s • x)
                                   let invEnergy := fun (x : E4) => coordinateTwoSquare (fun i j => Gv i j x)
                                   let patchEnergy := fun n (c x : E4) =>
                                     coordinateTwoSquare (fun i j => (rad n * s)^2 • Gv i j (patch n c x))
                                   (∀ x : E4, x ≠ 0 →
                                     invEnergy x = ((‖x‖ ^ 2)⁻¹) ^ 4 * fEnergy (transition x)) ∧
                                   Measurable invEnergy ∧
                                   IntegrableOn invEnergy (Metric.ball (0 : E4) (2 * R))
                                     (volume : Measure E4) ∧
                                   (∀ n, 0 < rad n ∧ rad n ≤ R ∧ rad (n+1) = rad n / 2) ∧
                                   (∀ n, IsOpen (ann n)) ∧
                                   (∀ n m, n + 3 ≤ m → Disjoint (ann n) (ann m)) ∧
                                   (∀ n c, c ∈ centers → patch n c '' ClosedBall ⊆ ann n) ∧
                                   (∀ n m c b, c ∈ centers → b ∈ centers →
                                     let M := fun x : E4 => s⁻¹ • (((rad n / rad m) • (c + s • x)) - b)
                                     (∀ x, patch m b (M x) = patch n c x) ∧
                                     (∀ x, s⁻¹ • (((rad m / rad n) • (b + s • M x)) - c) = x)) ∧
                                   (∀ n c, c ∈ centers → ∀ Q : Set E4, MeasurableSet Q → Q ⊆ ClosedBall →
                                     IntegrableOn (patchEnergy n c) Q (volume : Measure E4) ∧
                                     (∫ x in Q, patchEnergy n c x ∂(volume : Measure E4)) =
                                       ∫ y in patch n c '' Q, invEnergy y ∂(volume : Measure E4)) ∧
                                   (∑' n : ℕ, ∑ c ∈ centers, ∫⁻ x in ClosedBall,
                                       ENNReal.ofReal (patchEnergy n c x) ∂(volume : Measure E4)) ≤
                                     (3 : ℝ≥0∞) * (centers.card : ℝ≥0∞) *
                                       (∫⁻ x in Metric.ball (0 : E4) (2 * R),
                                         ENNReal.ofReal (invEnergy x) ∂(volume : Measure E4)) ∧
                                   (∑' n : ℕ, ∑ c ∈ centers, ∫⁻ x in ClosedBall,
                                       ENNReal.ofReal (patchEnergy n c x) ∂(volume : Measure E4)) < ⊤ ∧
                                   Summable (fun n : ℕ => ∑ c ∈ centers, ∫ x in ClosedBall,
                                     patchEnergy n c x ∂(volume : Measure E4))) ∧
                                  ∃ (N₀ : ℕ) (Eboot Zboot Qboot Cboot₃ Cboot₆ CbootSec Csup : ℝ),
                                    let Late := {n : ℕ // N₀ ≤ n} × {c : E4 // c ∈ centers}
                                    ∃ (Ulate : Late → E4 → SU2) (Alate : Late → Fin 4 → E4 → V),
                                    0 < Eboot ∧ 0 ≤ Zboot ∧ 0 ≤ Qboot ∧ 0 < Cboot₃ ∧ 0 < Cboot₆ ∧ 0 < CbootSec ∧ 0 < Csup ∧
                                  (∀ (n : ℕ), let r := R / (2 : ℝ)^n
                                    ∀ (c : E4) (hc : c ∈ centers),
                                    let ψ := fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => c + s • x
                                    let J := fun l k x =>
                                      fderiv ℝ (Br r k) x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis l)
                                    let H := fun i j x => s ^ 2 • Gr r i j (ψ x)
                                    let energy := fun x => KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (fun i j => H i j x)
                                    ∃ (Ain a : Fin 4 → X) (Fchart : KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots.Curvature 2)
                                      (v : KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet) (U : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) (a₄ : Fin 4 → Lp KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V 4 KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ),
                                      (∀ i, (fun x => (Ain i).val.1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => s • Br r i (ψ x)) ∧
                                      (∀ j i, (fun x => (Ain i).val.2 j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => s ^ 2 • J j i (ψ x)) ∧
                                      (∀ i j, (fun x => Fchart i j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] H i j) ∧
                                      Integrable energy KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ ∧
                                      KnotHolonomy.ProofExecution20261113.OriginalWeakCurvatureKeepsItsActualWeightedEnergy.actualWeakBallCurvatureEnergy g d Fchart = ENNReal.ofReal (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) ∧
                                      (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) < ε ^ 2 ∧
                                      KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.weakMatrixSecond v ∧ Measurable U ∧
                                      ((fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => v.1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) ∧
                                      (∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i, v.2.1 i x =
                                        (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((Ain i).val.1 x) -
                                          KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((a i).val.1 x) * (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) ∧
                                      KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.traceNormal tr (KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows.normalFromGram g) a =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.σ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Sphere → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
                                      KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.metricDelta d g (fun i => (a i).val) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
                                      (∀ i, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => a₄ i x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (a i).val.1 x) ∧
                                      ‖a₄‖ < δg ∧ ‖(fun i => (a i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) ∧
                                      (∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i j,
                                        KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun k => (a k).val.1 x) (fun l k => (a k).val.2 l x) i j =
                                          KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (U x) (H i j x)) ∧
                                        (∀ (hn : N₀ ≤ n), SamePhysicalLocalW16 basisColor a a₄
                                          (fun _ => 1) Eboot Zboot Qboot Cboot₃ Cboot₆ CbootSec 0 ∧
                                          ∃ Asmooth : Fin 4 → E4 → V,
                                            let Osmall := Metric.ball (0 : E4) (3 / 16)
                                            let Wsmall := Metric.ball (0 : E4) (1 / 8)
                                            let μsmall := (volume : Measure E4).restrict Wsmall
                                            let Jsmooth := fun j k => derivativeRow (Asmooth k) j
                                            let Fsmooth := fun x =>
                                              curvatureRow (fun k => Asmooth k x) (fun j k => Jsmooth j k x)
                                            (∀ k, ContDiffOn ℝ ∞ (Asmooth k) Osmall) ∧
                                            (∀ k x, x ∈ Wsmall →
                                              ‖Asmooth k x‖ ≤ Csup * (‖a₄‖ + ‖a₄‖ ^ 2)) ∧
                                            (∀ j k, MemLp (Jsmooth j k) 6 μsmall ∧
                                              (eLpNorm (Jsmooth j k) 6 μsmall).toReal ≤ Csup * (‖a₄‖ + ‖a₄‖ ^ 2)) ∧
                                            (∀ᵐ x ∂μsmall, (∀ k, Asmooth k x = (a k).val.1 x) ∧
                                              (∀ j k, Jsmooth j k x = (a k).val.2 j x) ∧
                                              ∀ i j, Fsmooth x i j = actualAd (U x) (H i j x)) ∧
                                            (∀ x ∈ Wsmall, (∑ i : Fin 4, Jsmooth i i x) = 0 ∧
                                              ∀ p : Fin 6, Fsmooth x (pairFirst p) (pairSecond p) +
                                                Fsmooth x (pairFirst (complementaryPair p))
                                                  (pairSecond (complementaryPair p)) = 0) ∧
                                            ∃ Usharp : E4 → SU2,
                                              let mat := fun x => (Usharp x : Matrix2)
                                              let source := fun k x => s • Br r k (ψ x)
                                              ContDiffOn ℝ ∞ mat Wsmall ∧
                                              mat =ᵐ[μsmall] (fun x => (U x : Matrix2)) ∧
                                              (∀ x ∈ Wsmall, ∀ k,
                                                derivativeRow mat k x =
                                                  mat x * matrixRead (source k x) -
                                                  matrixRead (Asmooth k x) * mat x) ∧
                                              (∀ᵐ x ∂μsmall, ∀ k,
                                                derivativeRow mat k x = v.2.1 k x) ∧
                                              (∀ x ∈ Wsmall, ∀ i j,
                                                Fsmooth x i j = actualAd (Usharp x) (H i j x)) ∧
                                              Usharp = Ulate (⟨n, hn⟩, ⟨c, hc⟩) ∧
                                              Asmooth = Alate (⟨n, hn⟩, ⟨c, hc⟩))) ∧
                                  (let rad := fun n : ℕ => R / (2 : ℝ)^n
                                   let patch := fun n (c x : E4) => rad n • (c + s • x)
                                   let punctured := fun (t : ℝ) => {x : E4 | x ≠ 0 ∧ ‖x‖ < t}
                                   let scale := fun i : Late => rad i.1.1 * s
                                   let center := fun i : Late => rad i.1.1 • i.2.1
                                   let W : Set E4 := Metric.ball (0 : E4) (1 / 8)
                                   let P := fun (i : Late) (x : E4) => center i + scale i • x
                                   let Q := fun (i : Late) (y : E4) => (scale i)⁻¹ • (y - center i)
                                   let Wphys := fun i => P i '' W
                                   let Flate := fun (i : Late) (x : E4) =>
                                     curvatureRow (fun k => Alate i k x)
                                       (fun j k => derivativeRow (Alate i k) j x)
                                   let physicalGauge := fun i y => Ulate i (Q i y)
                                   let physicalA := fun i k y => (scale i)⁻¹ • Alate i k (Q i y)
                                   let physicalF := fun i y k l => ((scale i)^2)⁻¹ • Flate i (Q i y) k l
                                   let hlate := fun i j y => physicalGauge i y * (physicalGauge j y)⁻¹
                                   let Jphys := fun i j k => derivativeRow (physicalA i k) j
                                   let actualFphys := fun i y =>
                                     curvatureRow (fun k => physicalA i k y) (fun j k => Jphys i j k y)
                                   let originalDensity := fun y => coordinateTwoSquare (fun k l => Gv k l y)
                                   let Eann := fun n : ℕ => ∑ c ∈ centers, ∫ x in ClosedBall,
                                     coordinateTwoSquare (fun k l => (rad n * s)^2 • Gv k l (patch n c x))
                                       ∂(volume : Measure E4)
                                   let αbound := fun n => C * Real.sqrt (Eann n)
                                   let qbound := fun n => Csup * (αbound n + (αbound n)^2)
                                   let μW := (volume : Measure E4).restrict W
                                   let Pann := fun (i : Late) (x : E4) => i.2.1 + s • x
                                   let Aann := fun (i : Late) k z => rad i.1.1 • physicalA i k (rad i.1.1 • z)
                                   let Jann := fun (i : Late) j k x => derivativeRow (Aann i k) j (Pann i x)
                                   (∀ n, 0 ≤ Eann n) ∧
                                   Tendsto Eann atTop (𝓝 0) ∧ Tendsto qbound atTop (𝓝 0) ∧
                                   (∀ i k x, x ∈ W →
                                     ‖Alate i k x‖ ≤ qbound i.1.1 ∧
                                     Aann i k (Pann i x) = s⁻¹ • Alate i k x ∧
                                     ‖Aann i k (Pann i x)‖ ≤ s⁻¹ * qbound i.1.1) ∧
                                   (∀ i j k, MemLp (derivativeRow (Alate i k) j) 6 μW ∧
                                     (eLpNorm (derivativeRow (Alate i k) j) 6 μW).toReal ≤ qbound i.1.1 ∧
                                     (∀ x ∈ W, Jann i j k x =
                                       (s^2)⁻¹ • derivativeRow (Alate i k) j x) ∧
                                     MemLp (Jann i j k) 6 μW ∧
                                     (eLpNorm (Jann i j k) 6 μW).toReal ≤ (s^2)⁻¹ * qbound i.1.1) ∧
                                   (∀ i x, P i x = patch i.1.1 i.2.1 x) ∧
                                   (∀ i x, Q i (P i x) = x) ∧
                                   (∀ i y, P i (Q i y) = y) ∧
                                   (∀ i, IsOpen (Wphys i)) ∧
                                   punctured (rad N₀) ⊆ ⋃ i, Wphys i ∧
                                   (∀ i, Wphys i ⊆ punctured ρ⁻¹) ∧
                                   (∀ i, ContDiffOn ℝ ∞ (fun y => (physicalGauge i y : Matrix2)) (Wphys i)) ∧
                                   (∀ i y, y ∈ Wphys i → ∀ k,
                                     derivativeRow (fun z => (physicalGauge i z : Matrix2)) k y =
                                       (physicalGauge i y : Matrix2) * matrixRead (B k y) -
                                         matrixRead (physicalA i k y) * (physicalGauge i y : Matrix2)) ∧
                                   (∀ i y, y ∈ Wphys i → ∀ k l,
                                     physicalF i y k l = actualAd (physicalGauge i y) (Gv k l y)) ∧
                                   (∀ i, Wphys i ⊆ Metric.ball (0 : E4) (2 * R)) ∧
                                   (∀ i k, ContDiffOn ℝ ∞ (physicalA i k) (Wphys i)) ∧
                                   (∀ i y, y ∈ Wphys i →
                                     (∀ j k, Jphys i j k y = ((scale i)^2)⁻¹ •
                                       derivativeRow (Alate i k) j (Q i y)) ∧
                                     (∀ k l, actualFphys i y k l = physicalF i y k l) ∧
                                     (∑ k : Fin 4, Jphys i k k y) = 0 ∧
                                     (∀ p : Fin 6, actualFphys i y (pairFirst p) (pairSecond p) +
                                       actualFphys i y (pairFirst (complementaryPair p))
                                         (pairSecond (complementaryPair p)) = 0) ∧
                                     coordinateTwoSquare (actualFphys i y) = originalDensity y) ∧
                                   (∀ i (D : Set E4), MeasurableSet D → D ⊆ Wphys i →
                                     IntegrableOn (fun y => coordinateTwoSquare (actualFphys i y)) D
                                       (volume : Measure E4) ∧
                                     (∫ y in D, coordinateTwoSquare (actualFphys i y) ∂(volume : Measure E4)) =
                                       ∫ y in D, originalDensity y ∂(volume : Measure E4)) ∧
                                   (∀ i j, ContDiffOn ℝ ∞
                                     (fun y => (hlate i j y : Matrix2)) (Wphys i ∩ Wphys j)) ∧
                                   (∀ i y, hlate i i y = 1) ∧
                                   (∀ i j k y, hlate i j y * hlate j k y = hlate i k y) ∧
                                   (∀ i j y, y ∈ Wphys i → y ∈ Wphys j → ∀ k,
                                     derivativeRow (fun z => (hlate i j z : Matrix2)) k y =
                                       (hlate i j y : Matrix2) * matrixRead (physicalA j k y) -
                                         matrixRead (physicalA i k y) * (hlate i j y : Matrix2)) ∧
                                   (∀ i j y, y ∈ Wphys i → y ∈ Wphys j → ∀ k l,
                                     physicalF i y k l = actualAd (hlate i j y) (physicalF j y k l)) ∧
                                   (let D := fun (i j : Late) =>
                                      (fun z : E4 => rad i.1.1 • z) ⁻¹' (Wphys i ∩ Wphys j)
                                    let hAnn := fun (i j : Late) (z : E4) => hlate i j (rad i.1.1 • z)
                                    let Aref := fun (i j : Late) (k : Fin 4) (z : E4) =>
                                      rad i.1.1 • physicalA j k (rad i.1.1 • z)
                                    ∃ Ktrans : ℝ, 0 < Ktrans ∧
                                      (∀ i j, IsOpen (D i j) ∧ Convex ℝ (D i j) ∧
                                        ContDiffOn ℝ ∞ (fun z => (hAnn i j z : Matrix2)) (D i j)) ∧
                                      (∀ i j z, z ∈ D i j →
                                        i.1.1 < j.1.1 + 3 ∧ j.1.1 < i.1.1 + 3 ∧
                                        rad i.1.1 / rad j.1.1 ≤ 4) ∧
                                      (∀ i j z, z ∈ D i j → ∀ k,
                                        derivativeRow (fun x => (hAnn i j x : Matrix2)) k z =
                                          (hAnn i j z : Matrix2) * matrixRead (Aref i j k z) -
                                            matrixRead (Aann i k z) * (hAnn i j z : Matrix2)) ∧
                                      (∀ i j z, z ∈ D i j → ∀ k,
                                        ‖derivativeRow (fun x => (hAnn i j x : Matrix2)) k z‖ ≤
                                          (Ktrans / s) * (qbound i.1.1 + qbound j.1.1)) ∧
                                      (∀ i j z w, z ∈ D i j → w ∈ D i j →
                                        ‖(hAnn i j z : Matrix2) - (hAnn i j w : Matrix2)‖ ≤
                                          (Ktrans / s) * (qbound i.1.1 + qbound j.1.1) * ‖z-w‖) ∧
                                      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ N in atTop,
                                        ∀ i j : Late, N ≤ i.1.1 → N ≤ j.1.1 →
                                        ∀ z w, z ∈ D i j → w ∈ D i j →
                                          ‖(hAnn i j z : Matrix2) - (hAnn i j w : Matrix2)‖ ≤ ε' * ‖z-w‖) ∧
                                      (∀ i z, hAnn i i z = 1) ∧
                                      (∀ i j k z,
                                        hAnn i j z * hAnn j k ((rad i.1.1 / rad j.1.1) • z) = hAnn i k z) ∧
                                      (∀ i j z,
                                        hAnn j i ((rad i.1.1 / rad j.1.1) • z) = (hAnn i j z)⁻¹) ∧
                                      (let I := Fin 5 × {c : E4 // c ∈ centers}
                                       let Ω := {x : E4 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
                                       let baseRad := fun n : ℕ => rad (N₀ + n + 2)
                                       let LateAt : ℕ → I → Late := fun n i =>
                                         (⟨N₀ + n + i.1.val, by omega⟩, i.2)
                                       let Bfix := fun (i : I) =>
                                         (fun z : E4 => (((2 : ℝ) ^ i.1.val) / 4) • z) ⁻¹'
                                           ((fun x : E4 => i.2.1 + s • x) '' W)
                                       let g := fun (n : ℕ) (i j : I) (z : E4) =>
                                         hlate (LateAt n i) (LateAt n j) (baseRad n • z)
                                       (∀ n i, Bfix i = (fun z : E4 => baseRad n • z) ⁻¹' (Wphys (LateAt n i))) ∧
                                       (∀ i, IsOpen (Bfix i) ∧ Convex ℝ (Bfix i)) ∧
                                       Ω ⊆ ⋃ i, Bfix i ∧
                                       ∃ (k : ℕ → ℕ) (gLim : I → I → SU2), StrictMono k ∧
                                         (∀ i j, TendstoUniformlyOn (fun l z => g (k l) i j z)
                                           (fun _ : E4 => gLim i j) atTop (Ω ∩ (Bfix i ∩ Bfix j))) ∧
                                         (∀ i, gLim i i = 1) ∧
                                         (∀ i j, (Ω ∩ (Bfix i ∩ Bfix j)).Nonempty →
                                           gLim j i = (gLim i j)⁻¹) ∧
                                         (∀ i j l, (Ω ∩ (Bfix i ∩ (Bfix j ∩ Bfix l))).Nonempty →
                                           gLim i j * gLim j l = gLim i l) ∧
                                         ∃ (frame : I → E4 → SU2) (anchor : E4) (i₀ : I),
                                           IsSimplyConnected Ω ∧ anchor ∈ Ω ∩ Bfix i₀ ∧
                                           frame i₀ anchor = 1 ∧
                                           (∀ i z, z ∈ Ω ∩ Bfix i →
                                             ∀ᶠ y in 𝓝 z, frame i y = frame i z) ∧
                                           (∀ i j z, z ∈ Ω ∩ (Bfix i ∩ Bfix j) →
                                             frame i z = gLim i j * frame j z) ∧
                                           (∀ i j,
                                             TendstoUniformlyOn
                                               (fun l z => (frame i z)⁻¹ * g (k l) i j z * frame j z)
                                               (fun _ : E4 => (1 : SU2)) atTop
                                               (Ω ∩ (Bfix i ∩ Bfix j))) ∧
                                           ∃ (NGlue : ℕ) (weight : I → E4 → ℝ)
                                             (corr : ℕ → I → E4 → SU2) (gauge : ℕ → E4 → SU2),
                                             let Ωg := {z : E4 | (9 / 16 : ℝ) < ‖z‖ ∧ ‖z‖ < 15 / 16}
                                             let g0 := fun (l : ℕ) (i : I) (z : E4) =>
                                               (frame i z)⁻¹ *
                                                 physicalGauge (LateAt (k l) i) (baseRad (k l) • z)
                                             let h0 := fun (l : ℕ) (i j : I) (z : E4) =>
                                               (frame i z)⁻¹ * g (k l) i j z * frame j z
                                             let avg := fun (l : ℕ) (i : I) (z : E4) =>
                                               ∑ j : I, weight j z • (h0 l i j z : Matrix2)
                                             (∀ i, ContDiff ℝ ∞ (weight i) ∧
                                               (∀ z, 0 ≤ weight i z) ∧ tsupport (weight i) ⊆ Ω ∩ Bfix i) ∧
                                             (∀ z ∈ Ωg, ∑ i : I, weight i z = 1) ∧
                                             (∀ l i z, NGlue ≤ l → z ∈ Ωg ∩ Bfix i →
                                               0 < (avg l i z).det.re ∧
                                               (corr l i z : Matrix2) =
                                                 (Real.sqrt (avg l i z).det.re)⁻¹ • avg l i z ∧
                                               gauge l z = (corr l i z)⁻¹ * g0 l i z) ∧
                                             (∀ l, NGlue ≤ l →
                                               ContDiffOn ℝ ∞ (fun z => (gauge l z : Matrix2)) Ωg) ∧
                                             (∀ i, TendstoUniformlyOn (fun l z => (corr l i z : Matrix2))
                                               (fun _ : E4 => (1 : Matrix2)) atTop (Ωg ∩ Bfix i)) ∧
                                             (∀ i a, TendstoUniformlyOn
                                               (fun l z => derivativeRow (fun y => (corr l i y : Matrix2)) a z)
                                               (fun _ : E4 => (0 : Matrix2)) atTop (Ωg ∩ Bfix i)) ∧
                                             ∃ (aAnn : ℕ → Fin 4 → E4 → V),
                                               let closedBand := {z : E4 | (5 / 8 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 7 / 8}
                                               let bandVolume := (volume : Measure E4).restrict closedBand
                                               let nativeA := fun (l : ℕ) k₀ z =>
                                                 baseRad (k l) • B k₀ (baseRad (k l) • z)
                                               let nativeF := fun (l : ℕ) z p q =>
                                                 (baseRad (k l)) ^ 2 • Gv p q (baseRad (k l) • z)
                                               let Fgauge := fun (l : ℕ) z p q =>
                                                 actualAd (gauge l z) (nativeF l z p q)
                                               closedBand ⊆ Ωg ∧
                                               (∀ l, NGlue ≤ l →
                                                 (∀ j, ContDiffOn ℝ ∞ (aAnn l j) Ωg) ∧
                                                 (∀ z ∈ Ωg, ∀ j,
                                                   derivativeRow (fun y => (gauge l y : Matrix2)) j z =
                                                     overlapRelativeRow (fun y => (gauge l y : Matrix2))
                                                       (aAnn l) (nativeA l) j z) ∧
                                                 (∀ z ∈ Ωg, ∀ p q,
                                                   Fgauge l z p q =
                                                     curvatureRow (fun j => aAnn l j z)
                                                       (fun i j => derivativeRow (aAnn l j) i z) p q) ∧
                                                 (∀ z ∈ Ωg, ∀ i : Fin 6,
                                                   Fgauge l z (pairFirst i) (pairSecond i) +
                                                     Fgauge l z (pairFirst (complementaryPair i))
                                                       (pairSecond (complementaryPair i)) = 0) ∧
                                                 (∀ z ∈ Ωg, coordinateTwoSquare (Fgauge l z) =
                                                   (baseRad (k l)) ^ 4 * originalDensity (baseRad (k l) • z))) ∧
                                               (∀ ε' : ℝ, 0 < ε' → ∃ N : ℕ, NGlue ≤ N ∧ ∀ l, N ≤ l →
                                                 (∀ j z, z ∈ closedBand → ‖aAnn l j z‖ ≤ ε') ∧
                                                 (∀ j, MemLp (aAnn l j) 6 bandVolume ∧
                                                   (eLpNorm (aAnn l j) 6 bandVolume).toReal ≤ ε') ∧
                                                 (∀ i j, MemLp (derivativeRow (aAnn l j) i) 6 bandVolume ∧
                                                   (eLpNorm (derivativeRow (aAnn l j) i) 6 bandVolume).toReal ≤ ε')) ∧
                                               ∃ (cutRadius : ℕ → Set.Ioi (0 : ℝ)),
                                                 let S := Metric.sphere (0 : E4) 1
                                                 let surf : Measure S := (volume : Measure E4).toSphere
                                                 let rcut := fun l => (cutRadius l : ℝ)
                                                 let cutPoint := fun l (θ : S) => rcut l • θ.1
                                                 let coeffTrace := fun l i (θ : S) => aAnn l i (cutPoint l θ)
                                                 let cutJet := fun l j i z => derivativeRow (aAnn l i) j z
                                                 let dTrace := fun l j i (θ : S) => rcut l •
                                                   (cutJet l j i (cutPoint l θ) -
                                                     θ.1 j • ∑ k₀ : Fin 4, θ.1 k₀ • cutJet l k₀ i (cutPoint l θ))
                                                 let normalTrace := fun l (θ : S) => ∑ i : Fin 4, θ.1 i • coeffTrace l i θ
                                                 let tangentialTrace := fun l i (θ : S) => coeffTrace l i θ - θ.1 i • normalTrace l θ
                                                 let projection := fun (j i : Fin 4) (θ : S) =>
                                                   (if j = i then (1 : ℝ) else 0) - θ.1 j * θ.1 i
                                                 let dNormal := fun l j (θ : S) => ∑ i : Fin 4,
                                                   (projection j i θ • coeffTrace l i θ + θ.1 i • dTrace l j i θ)
                                                 let dTangential := fun l j i (θ : S) =>
                                                   dTrace l j i θ - projection j i θ • normalTrace l θ - θ.1 i • dNormal l j θ
                                                 let clutchRead := fun l (θ : S) => gauge l (cutPoint l θ)
                                                 let size₆ := fun (f : S → V) (ε : ℝ) =>
                                                   MemLp f 6 surf ∧ (eLpNorm f 6 surf).toReal ≤ ε
                                                 (∀ l, NGlue ≤ l →
                                                   (5 / 8 : ℝ) < rcut l ∧ rcut l < (7 / 8 : ℝ) ∧
                                                   (∀ θ : S, cutPoint l θ ∈ closedBand) ∧
                                                   Continuous (fun θ => (clutchRead l θ : Matrix2)) ∧
                                                   (∀ i θ, coeffTrace l i θ =
                                                     tangentialTrace l i θ + θ.1 i • normalTrace l θ)) ∧
                                                 (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, NGlue ≤ N ∧ ∀ l, N ≤ l →
                                                   size₆ (normalTrace l) ε ∧
                                                   (∀ i, size₆ (tangentialTrace l i) ε) ∧
                                                   (∀ j, size₆ (dNormal l j) ε) ∧
                                                   (∀ j i, size₆ (dTangential l j i) ε)) ∧
                                                  B2764SelectedSequenceClause NGlue rcut (fun l => baseRad (k l)) B aAnn gauge))))))) ∧
                      ∃ aForm : ι → Fin 2 → Fin 2 → (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) → TangentSpace I y →L[ℝ] ℂ,
                      let form := fun (i : ι) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : TangentSpace I x) =>
                        Matrix.of (fun a b : Fin 2 => aForm i a b x v)
                      (∀ i a b (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : TangentSpace I y), aForm i a b y v = coeff i a b y v) ∧ (∀ i a b, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
                        (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (⟨y, aForm i a b y⟩ :
                          Bundle.TotalSpace (E →L[ℝ] ℂ) (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => TangentSpace I y →L[ℝ] ℂ))) (Uphys i)) ∧ (∀ (i j : ι) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), x ∈ Uphys i → x ∈ Uphys j → ∀ v : TangentSpace I x,
                        Matrix.of (fun a b : Fin 2 =>
                          (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => h i j y a b) x v)) =
                            h i j x * form j x v - form i x v * h i j x) ∧
                      ∃ (Zℝ : VectorBundleCore ℝ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 F ι) (Zℂ : VectorBundleCore ℂ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 F ι),
                      Zℝ.baseSet = Uphys ∧ Zℂ.baseSet = Uphys ∧
                      Zℝ.indexAt = indexAt ∧ Zℂ.indexAt = indexAt ∧
                      (∀ i j x (v : F), Zℂ.coordChange i j x v = Matrix.toEuclideanLin (h j i x) v) ∧
                      (∀ i j x (v : F), Zℝ.coordChange i j x v = Zℂ.coordChange i j x v) ∧
                      Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore ∧
                      ∃ sm : Zℝ.IsContMDiff 𝓘(ℝ, E) ∞, ∃ Δ : F [⋀^Fin 2]→L[ℂ] ℂ,
                        (∀ v w : F, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) ∧
                        Δ ≠ 0 ∧
                        (∀ v w : F, ‖Δ ![v,w]‖ ^ 2 =
                          ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2) ∧
                        (∀ i j x, x ∈ Uphys i → x ∈ Uphys j → ∀ v w : F,
                          inner ℂ (Zℂ.coordChange i j x v) (Zℂ.coordChange i j x w) = inner ℂ v w ∧
                          Δ ![Zℂ.coordChange i j x v, Zℂ.coordChange i j x w] = Δ ![v,w])
                        ∧ ∃ N : KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4,
                          N.Fiber = Zℝ.Fiber ∧
                          HEq N.totalTopology Zℝ.toTopologicalSpace ∧
                          HEq N.fiberBundle Zℝ.fiberBundle ∧
                          HEq N.realVectorBundle Zℝ.vectorBundle ∧
                          HEq N.complexVectorBundle Zℂ.vectorBundle ∧
                          (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.normedFiber x) (inferInstance : NormedAddCommGroup F)) ∧
                          (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.hermitianFiber x) (inferInstance : InnerProductSpace ℂ F)) ∧
                          (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.realNormedFiber x) (inferInstance : NormedSpace ℝ F)) ∧
                          (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.determinant x) Δ) ∧
                          ∃ A : CovariantDerivative I F N.Fiber,
                            CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
                            (∀ (f : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℂ) (σ : (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) → N.Fiber x),
                              ContMDiff I 𝓘(ℝ, ℂ) ∞ f →
                              ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
                                (fun x => Bundle.TotalSpace.mk' F x (σ x)) →
                              ∀ (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : TangentSpace I x),
                                A (fun y => f y • σ y) x v =
                                  f x • A σ x v + (mvfderiv I f x v) • σ x) ∧
                            (letI : Zℝ.IsContMDiff I ∞ := sm;
                             letI : ∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, NormedAddCommGroup (Zℝ.Fiber x) :=
                               fun _ => inferInstanceAs (NormedAddCommGroup F);
                             letI : ∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, NormedSpace ℝ (Zℝ.Fiber x) :=
                               fun _ => inferInstanceAs (NormedSpace ℝ F);
                             ∃ AZ : CovariantDerivative I F Zℝ.Fiber,
                               HEq A AZ ∧
                               CovariantDerivative.ContMDiffCovariantDerivative AZ ∞ ∧
                               ∀ (i : ι) (σ : (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) → Zℝ.Fiber x) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), x ∈ Uphys i →
                                 MDifferentiableAt I (I.prod 𝓘(ℝ, F))
                                   (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (⟨y, σ y⟩ : Zℝ.TotalSpace)) x →
                                 ∀ v : TangentSpace I x,
                                   ((Zℝ.localTriv i) (⟨x, AZ σ x v⟩ : Zℝ.TotalSpace)).2 =
                                     (show F from fderiv ℝ
                                       (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => ((Zℝ.localTriv i) (⟨y, σ y⟩ : Zℝ.TotalSpace)).2) x v) +
                                     Matrix.toEuclideanLin (form i x v)
                                       (((Zℝ.localTriv i) (⟨x, σ x⟩ : Zℝ.TotalSpace)).2)))) ∧
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec βLower βLimit : ℝ)
      (localOrder : ℕ) (τ t : ℕ → ℕ) (Y : ℕ → E4) (r : ℕ → ℝ)
      (q G gm : ℕ → MetricField) (d : ℕ → E4 → ℝ)
      (normal : ℕ → Sphere → Fin 4 → ℝ) (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
      (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
      (aLim : Fin 4 → E4 → V) (jLim : Fin 4 → Fin 4 → E4 → V),
      let sourceIndex := fun n => baseIndex (τ n)
      let ψ := fun n (x : E4) => Y n + r n • x
      let eStage := fun n x => (r n)^4 * e (sourceIndex n) (ψ n x)
      let ξ := fun n x p => (r n)^2 • ξ₀ (sourceIndex n) (ψ n x) p
      let K := Metric.closedBall (0 : E4) (3 / 16)
      let P := Metric.closedBall (0 : E4) (1 / 8)
      let OLoc := Metric.ball (0 : E4) (3 / 16)
      let μK : Measure E4 := volume.restrict K
      let μP : Measure E4 := volume.restrict P
      let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
      let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
      let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
      let orbit := fun n (γ : ZMod ν) => centered (Int.ofNat γ.val) (Y n)
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ (cover.card : ℝ) * α < ε^2 ∧
      0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
      0 < localOrder ∧ 0 < βLower ∧ βLower ≤ βLimit ∧ βLimit ≤ α ∧
      StrictMono τ ∧ StrictMono sourceIndex ∧ StrictMono t ∧
      Tendsto Y atTop (𝓝 x₀) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, 0 < r n ∧ r n ≤ 1 ∧ r n ≤ 8 * ρ (τ n) ∧ ψ n '' ClosedBall ⊆ U) ∧
      (∀ n (B : Set E4), MeasurableSet B →
        (∫ x in B, eStage n x) = (∫ x in ψ n '' B, e (sourceIndex n) x)) ∧
      (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
      (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ n x) ∧
        q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
      (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
      (∀ n, Measurable (gm n)) ∧
      (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
      (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
      (∀ n x j i k, x ∈ K → Γ n x j i k = nativeChristoffel (q n) x j i k) ∧
      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ K, ‖gm n x - 1‖ ≤ ε') ∧
      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ i j,
        ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ ε') ∧
      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k, ‖Γ n x j i k‖ ≤ ε') ∧
      (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x => r n • A (sourceIndex n) i (ψ n x)) ∧
      (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ]
        fun x => (r n)^2 • J (sourceIndex n) j i (ψ n x)) ∧
      (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x => (r n)^2 • F₀ (sourceIndex n) (ψ n x) i j) ∧
      (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
        ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
      (∀ n (k : ℤ), (fun x : E4 => aGauge n (integerDeck localOrder k x)) =ᵐ[μ]
        fun x => integerLift localOrder ell k * aGauge n x * (integerLift localOrder ell k)⁻¹) ∧
      (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
        (aGauge n x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
          matrixRead ((a n i).val.1 x) * (aGauge n x : Matrix2)) ∧
      (∀ n, ‖a₄ n‖ ≤ δ ∧ traceNormal tr (normal n) (a n) =ᵐ[σ] (0 : Sphere → V) ∧
        metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
        SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M) ∧
      (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
      (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
      (∀ n p, MemLp (fun x => ξ n x p) ⊤ (physicalVolume Ball (d n)) ∧
        eLpNorm (fun x => ξ n x p) ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((r n)^2 * M)) ∧
      (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
        ‖ξ n x p‖ ≤ (r n)^2 * M ∧
        positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ n x p) ∧
      (∀ n, Integrable (eStage n) (volume : Measure E4) ∧ βLower ≤ (∫ x in P, eStage n x)) ∧
      (∀ n, f n =ᵐ[μ] eStage n) ∧
      OriginalNativeAffineWeakRows K OLoc aLim jLim ∧
      (∀ᵐ x ∂((volume : Measure E4).restrict OLoc), (∑ i : Fin 4, jLim i i x) = 0) ∧
      (∀ᵐ x ∂μK, ∀ p, nativePairRead (FLim x) p +
        nativePairRead (FLim x) (ASDGeometry.complementaryPair p) = 0) ∧
      (∀ n i j, MemLp (fun x => Fg (t n) x i j) 2 μP) ∧
      (∀ i j, MemLp (fun x => FLim x i j) 2 μP) ∧
      (∀ i j, Tendsto (fun n => eLpNorm (fun x => Fg (t n) x i j - FLim x i j) 2 μP) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫ x, ‖f (t n) x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
      (∀ n, βLower ≤ (∫ x in P, f (t n) x)) ∧
      (∫ x in P, coordinateTwoSquare (FLim x)) = βLimit ∧
      ¬ (∀ᵐ x ∂μP, ∀ i j, FLim x i j = 0) ∧
      Tendsto (fun n => ∫ x in P, eStage (t n) x) atTop (𝓝 βLimit) ∧
      ((∃ (l k j : ℕ → ℕ) (C : ℝ) (centres : Finset E4)
          (radius : E4 → ℝ) (c uLim : E4),
          let z := fun p => x₀ + ASDGeometry.tangentialProjection (y (l p) - x₀)
          let L : ℝ := 8 * (C + 1)
          let scale := fun p => L * ρ (l p)
          let u := fun p => (scale p)⁻¹ • (y (l p) - z p)
          let axisMap := fun p (x : E4) => z p + scale p • x
          let axisEnergy := fun p x => (scale p)^4 * e (baseIndex (l p)) (axisMap p x)
          let axisP := fun p => Metric.closedBall (u p) L⁻¹
          let core := Metric.closedBall c (radius c / 8)
          StrictMono l ∧ StrictMono k ∧ StrictMono j ∧ 0 ≤ C ∧
          (∀ p, ‖y (l p) - z p‖ ≤ C * ρ (l p)) ∧
          Tendsto (u ∘ k) atTop (𝓝 uLim) ∧
          c ∈ centres ∧ 0 < radius c ∧ radius c ≤ L⁻¹ ∧
          βLower = α / (centres.card : ℝ) ∧
          (∀ n, τ n = l (k (j n)) ∧
            Y n = z (k (j n)) + scale (k (j n)) • c ∧ r n = scale (k (j n)) * radius c) ∧
          (∀ n, axisMap (k (j n)) '' axisP (k (j n)) = Metric.closedBall (y (τ n)) (ρ (τ n))) ∧
          (∀ n, βLower ≤ ∫ x in axisP (k (j n)) ∩ core, axisEnergy (k (j n)) x) ∧
          ((ASDGeometry.normalProjection c = 0 ∧ localOrder = ν ∧
            ∀ n (h : ℤ) x, ψ n (integerDeck ν h x) = centered h (ψ n x)) ∨
           (ASDGeometry.normalProjection c ≠ 0 ∧ localOrder = 1 ∧
            ∀ n,
              (∀ γ γ' : ZMod ν, γ ≠ γ' →
                Disjoint (Metric.closedBall (orbit n γ) (r n))
                  (Metric.closedBall (orbit n γ') (r n))) ∧
              ∀ (γ : ZMod ν) (x : E4), x ∈ Metric.closedBall (orbit n γ) (r n) →
                ASDGeometry.normalProjection (x - x₀) ≠ 0))) ∨
        (Tendsto (fun n => ‖ASDGeometry.normalProjection (y n - x₀)‖ / ρ n) atTop atTop ∧
          localOrder = 1 ∧ βLower = α ∧ βLimit = α ∧
          (∀ n, Y n = y (τ n) ∧ r n = 8 * ρ (τ n) ∧
            ψ n '' P = Metric.closedBall (y (τ n)) (ρ (τ n))) ∧
          (∀ n, (∫ x in P, eStage n x) = α) ∧
          (∀ H : ℝ, 0 ≤ H → ∀ᶠ n in atTop,
            (∀ γ γ' : ZMod ν, γ ≠ γ' →
              Disjoint (Metric.closedBall (orbit n γ) (H * ρ (τ n)))
                (Metric.closedBall (orbit n γ') (H * ρ (τ n)))) ∧
            ∀ (γ : ZMod ν) (x : E4), x ∈ Metric.closedBall (orbit n γ) (H * ρ (τ n)) →
              ASDGeometry.normalProjection (x - x₀) ≠ 0))) ∧
      (∀ (Cpt : Set E4) (radius : E4 → ℝ), IsCompact Cpt →
        (∀ c ∈ Cpt, 0 < radius c ∧ radius c ≤ 1 / 8) →
        ∃ centers : Finset E4, (centers : Set E4) ⊆ Cpt ∧
          (∀ c ∈ centers, 0 < radius c ∧ radius c ≤ 1 / 8) ∧
          Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
          (∀ᶠ n in atTop, ∀ c ∈ centers,
            ψ n '' Metric.closedBall c (radius c) ⊆ U ∩ Metric.closedBall x₀ R ∧
            (∫ x in Metric.closedBall c (radius c), eStage n x) =
              (∫ x in Metric.closedBall (ψ n c) (r n * radius c), e (sourceIndex n) x) ∧
            (∫ x in Metric.closedBall c (radius c), eStage n x) ≤ α) ∧
          (∀ᶠ n in atTop, (∫ x in Cpt, eStage n x) ≤ (centers.card : ℝ) * α))

open Lean Meta Elab Tactic in
private def B2764_isTargetLet (anchor : Name) : Expr → Bool
  | .letE name _ _ _ _ => name.eraseMacroScopes == anchor
  | _ => false

open Lean Meta Elab Tactic in
private def B2764_isAttachment (anchor : Name) (target : Expr) : Bool :=
  B2764_isTargetLet anchor target &&
    (target.find? (fun e => e.isConstOf ``B2764SelectedSequenceClause)).isSome

open Lean Meta Elab Tactic in
private def B2764_containsAttachment (anchor : Name) (target : Expr) : Bool :=
  (target.find? (B2764_isAttachment anchor)).isSome

open Lean Meta Elab Tactic in
private def B2764_carrySpine (anchor : Name) (limit : Nat) (initial : MVarId)
    (source : Expr) : MetaM (List MVarId) :=
  Nat.rec (motive := fun _ => MVarId → Expr → MetaM (List MVarId))
    (fun _ _ => throwError "The fixed contract's witness path exceeded its depth")
    (fun remaining visit goal prior => goal.withContext do
      let priorType ← inferType prior
      let target := (← instantiateMVars (← goal.getType)).headBeta.consumeMData
      if B2764_isAttachment anchor target then
        let (_, next) ← goal.note `hPreviousTail prior (some priorType)
        return [next]
      if !B2764_containsAttachment anchor target then
        unless ← isDefEq target priorType do
          throwError "An original branch changed before the attachment:{indentExpr target}"
        goal.assign prior
        return []
      match target with
      | .letE name _ _ _ _ =>
        let (_, next) ← goal.intro name
        visit next prior
      | .forallE _ domain _ _ =>
        let .forallE _ priorDomain _ _ ← whnf priorType
          | throwError "An original universal binder changed"
        unless ← isDefEq domain priorDomain do
          throwError "An original premise changed:{indentExpr domain}"
        let (x, next) ← goal.intro1P
        visit next (mkApp prior (mkFVar x))
      | _ =>
        let head := target.getAppFn
        let args := target.getAppArgs
        let old ← whnf priorType
        if head.isConstOf ``_root_.And then
          unless old.getAppFn.isConstOf ``_root_.And do
            throwError "An original conjunction changed"
          let oldLeft := mkProj ``_root_.And 0 prior
          let oldRight := mkProj ``_root_.And 1 prior
          let leftUnchanged := !B2764_containsAttachment anchor args[0]!
          let kept := if leftUnchanged then oldLeft else oldRight
          let changed := if leftUnchanged then oldRight else oldLeft
          let keptType := if leftUnchanged then args[0]! else args[1]!
          unless ← isDefEq keptType (← inferType kept) do
            throwError "An unchanged conjunct differs from its original proof"
          let keepName :=
            if B2764_isTargetLet `rad keptType && (keptType.find? (B2764_isTargetLet `invEnergy)).isSome then
              `hShell
            else
              .num `retained remaining
          let (hKept, next) ← goal.note keepName kept (some keptType)
          next.withContext do
            let args := (← next.getType).headBeta.getAppArgs
            let extra ← mkFreshExprSyntheticOpaqueMVar (if leftUnchanged then args[1]! else args[0]!)
            next.assign (mkAppN (mkConst ``_root_.And.intro) #[args[0]!, args[1]!,
              if leftUnchanged then mkFVar hKept else extra,
              if leftUnchanged then extra else mkFVar hKept])
            visit extra.mvarId! changed
        else if head.isConstOf ``_root_.Exists then
          unless old.getAppFn.isConstOf ``_root_.Exists do
            throwError "An original existence binder changed"
          let .lam name domain _ _ := args[1]!.consumeMData
            | throwError "An original witness binder is missing"
          let .lam _ oldDomain _ _ := old.getAppArgs[1]!.consumeMData
            | throwError "The preserved witness binder is missing"
          unless ← isDefEq domain oldDomain do
            throwError "The preserved witness has a different type"
          let (h, next) ← goal.note (.num `retainedExists remaining) prior (some old)
          let #[branch] ← next.cases h #[{varNames := [name, .num `retainedBody remaining]}]
            | throwError "Cannot recover the preserved witness"
          branch.mvarId.withContext do
            let witness := branch.fields[0]!
            let keep := (← branch.mvarId.getType).headBeta.consumeMData
            let args := keep.getAppArgs
            let child ← mkFreshExprSyntheticOpaqueMVar ((mkApp args[1]! witness).headBeta)
            branch.mvarId.assign (mkAppN (mkConst ``_root_.Exists.intro keep.getAppFn.constLevels!)
              #[args[0]!, args[1]!, witness, child])
            visit child.mvarId! branch.fields[1]!
        else if head.isConstOf ``_root_.Or then
          unless old.getAppFn.isConstOf ``_root_.Or do
            throwError "An original alternative changed"
          let (h, next) ← goal.note (.num `retainedOr remaining) prior (some old)
          let branches ← next.cases h
          unless branches.size == 2 do throwError "The original alternatives were not preserved"
          let mut goals := []
          for branch in branches do
            let added ← branch.mvarId.withContext do
              let isLeft := branch.ctorName == some ``_root_.Or.inl
              let args := (← branch.mvarId.getType).headBeta.getAppArgs
              let child ← mkFreshExprSyntheticOpaqueMVar (if isLeft then args[0]! else args[1]!)
              branch.mvarId.assign (mkApp3 (mkConst (if isLeft then ``_root_.Or.inl else ``_root_.Or.inr))
                args[0]! args[1]! child)
              visit child.mvarId! branch.fields[0]!
            goals := goals ++ added
          return goals
        else
          throwError "Unexpected fixed-contract node on the witness path:{indentExpr target}")
    limit initial source

open Lean Meta Elab Tactic in
elab "carry_prior_to_B2764_selected_degree" h:ident "at" endpoint:ident : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let prior ← elabTerm h none
    let some target ← unfoldDefinition? (← goal.getType) true
      | throwError "The complete target contract is missing"
    let todo ← B2764_carrySpine endpoint.getId.eraseMacroScopes 2048 (← goal.change target) prior
    unless todo.length == 1 do
      throwError "Expected exactly one attachment, found {todo.length}"
    replaceMainGoal todo



private theorem attach_original_selected_degree_to_unchanged_annular_trace
    (h : OriginalSmallAnnularGaugeSelectsItsActualFullTraceSphere.ExpectedActualFullTraceSphereOfSmallAnnularGauge) :
    ExpectedWholeB2764 := by
  carry_prior_to_B2764_selected_degree h at closedBand
  intro closedBand bandVolume nativeA nativeF Fgauge
  obtain ⟨hClosedBand, hRows, hOnBand, cutRadius, hCutRows, hCutSmall⟩ := hPreviousTail
  refine ⟨hClosedBand, hRows, hOnBand, cutRadius, ?_⟩
  intro S surf rcut cutPoint coeffTrace cutJet dTrace normalTrace tangentialTrace
    projection dNormal dTangential clutchRead size₆
  refine ⟨hCutRows, hCutSmall, ?_⟩
  have hΩg : IsOpen Ωg :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hpunctured : Ωg ⊆ csPunctured := by
    intro z hz h0
    have h : (9 / 16 : ℝ) < ‖z‖ := hz.1
    rw [h0, norm_zero] at h
    norm_num at h
  have hs (l : ℕ) : 0 < baseRad (k l) := by
    dsimp [baseRad, rad]
    have hp : 0 < R := by assumption
    positivity
  have hB : ∀ i, ContDiffOn ℝ ∞ (B i) csPunctured :=
    positive_stereographic_rows_smooth Av (by assumption)
  have hCut (l : ℕ) (hl : NGlue ≤ l) :
      0 < rcut l ∧ rcut l ≤ 1 ∧ ∀ p : S3, rcut l • (p : E4) ∈ Ωg :=
    ⟨lt_trans (by norm_num) (hCutRows l hl).1,
      (hCutRows l hl).2.1.le.trans (by norm_num),
      fun p => hClosedBand ((hCutRows l hl).2.2.1 p)⟩
  have hGauge : ∀ l, NGlue ≤ l → ContDiffOn ℝ ∞ (fun x => (gauge l x : Matrix2)) Ωg := by assumption
  apply original_selected_L6_trace_sequence_supplies_its_own_degree_bound Ωg hΩg hpunctured
    NGlue rcut (fun l => baseRad (k l)) B aAnn gauge hs hB hCut
    (fun l hl => (hRows l hl).1) hGauge (fun l hl => (hRows l hl).2.1)
  intro ε hε
  obtain ⟨N, hN, hLate⟩ := hCutSmall ε hε
  refine ⟨N, hN, fun l hl => ?_⟩
  obtain ⟨hNorm,hTan,_,hDer⟩ := hLate l hl
  have hσ : sphereSurfaceMeasure = surf := sphereSurfaceMeasure_eq_toSphere
  have hNormEq : KnotHolonomy.ProofExecution20261113.OriginalSelectedAnnularSpheresHaveTheirActualSmallDegreeError.normalTrace
      (aAnn l) (rcut l) = normalTrace l := rfl
  have hTanEq (i : Fin 4) : tangentTrace (aAnn l) (rcut l) i = tangentialTrace l i := rfl
  have hJetEq (i j : Fin 4) : tangentJet (aAnn l) (rcut l) i j = dTangential l i j := rfl
  simp only [size6, hσ, hNormEq, hTanEq, hJetEq]
  exact ⟨hNorm, hTan, hDer⟩

theorem the_same_actual_zero_background_annular_gauges_select_their_native_degree_small_spheres :
    ExpectedWholeB2764 :=
  attach_original_selected_degree_to_unchanged_annular_trace
    OriginalSmallAnnularGaugeSelectsItsActualFullTraceSphere.the_actual_small_annular_gauge_selects_its_actual_full_trace_sphere

open Lean in
run_cmd do
  let env ← getEnv
  let std := #[``Classical.choice, ``Quot.sound, ``propext]
  let n := ``the_same_actual_zero_background_annular_gauges_select_their_native_degree_small_spheres
  let some decl := env.find? n | throwError "B2764 missing exact whole original selected period"
  let some v := decl.value? (allowOpaque := true) | throwError "B2764 missing theorem proof"
  let ax ← collectAxioms n
  unless decl.isTheorem && decl.levelParams.isEmpty &&
    decl.type == .const ``ExpectedWholeB2764 [] && !decl.type.hasSorry && !v.hasSorry && !v.hasMVar &&
    std.all ax.contains && ax.all std.contains && !(← getOptions).getBool `debug.skipKernelTC false do
    throwError "B2764 wrong frozen contract or recursive axiom profile: {ax}"
  for (child,parent,origin) in #[
    (n, ``OriginalSmallAnnularGaugeSelectsItsActualFullTraceSphere.the_actual_small_annular_gauge_selects_its_actual_full_trace_sphere,
      `KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeSelectsItsActualFullTraceSphere),
    (``selected_cut_carries_original_signed_degree,
      ``the_same_smooth_native_sphere_has_its_actual_signed_integer_cs_period,
      `KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod),
    (``original_selected_cut_has_quadratically_small_Chern_Simons_error,
      ``the_same_smooth_gauge_degree_feeds_its_actual_intrinsic_coulomb_read_bound,
      `KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod),
    (``originalPositiveFrame_spec, ``frame_orientation,
      `KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature),
    (``attach_original_selected_degree_to_unchanged_annular_trace, ``sphereSurfaceMeasure_eq_toSphere,
      `KnotHolonomy.Dots.Development.SphereIntegration.NativeMeasure)] do
    unless (env.getModuleIdxFor? parent).map (fun idx => env.header.moduleNames[idx]!) == some origin do
      throwError "B2764 mismatched original binary provider {parent}"
    let some cc := env.find? child | throwError "B2764 missing child {child}"
    let some vv := cc.value? (allowOpaque := true) | throwError "B2764 missing child proof {child}"
    let count ← IO.mkRef (0:Nat)
    let scan : BaseIO Unit := vv.forEach fun e => do
      if (e.isApp && e.getAppFn.isConstOf parent) || e.isConstOf parent then count.modify (· + 1)
    liftM scan
    let hits ← count.get
    unless hits > 0 do throwError "B2764 unused original provider {parent} in {child}"
    logInfo m!"B2764_ACTUAL_CALL child={child} parent={parent} origin={origin} count={hits}"
  logInfo "B2764_EXACT_ORIGINAL_TRACE_BEFORE_SKEW_AND_SIGNED_DEGREE_STD3"

end KnotHolonomy.ProofExecution20261113.OriginalSelectedAnnularSpheresHaveTheirActualSmallDegreeError
