import KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings
import KnotHolonomy.ProofExecution20261113.OriginalEveryRegularScalarProbeHasOnePhysicalOrientationSignLocally

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow

universe u

open private chart_tangent_gram chart_metric_columns from
  KnotHolonomy.ProofExecution20261113.OriginalMetricFrameAndTheChartHaveOneActualSignedDensity

/- The metric frame is defined using precisely this positive square root.
   Symmetry is needed on its inverse as well, since that factor appears to
   the left of the Gram matrix after transposing the columns. -/
private theorem normalize_native_gram
    (H : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.PosDef) :
    let R := (CFC.sqrt H)⁻¹;
    Rᵀ * H * R = 1 := by
  intro R
  let S : Matrix (Fin 4) (Fin 4) ℝ := CFC.sqrt H
  have hn : 0 ≤ H := hH.posSemidef.nonneg
  have hsym : Sᵀ = S := by
    have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  have hsq : S * S = H := CFC.sqrt_mul_sqrt_self H hn
  have hu : IsUnit S := (CFC.isUnit_sqrt_iff H hn).mpr hH.isUnit
  have hd : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hu
  have hr : Rᵀ = R := by
    change (S⁻¹)ᵀ = S⁻¹
    rw [Matrix.transpose_nonsing_inv, hsym]
  have hl : R * S = 1 := Matrix.nonsing_inv_mul S hd
  have hr' : S * R = 1 := Matrix.mul_nonsing_inv S hd
  rw [hr, ← hsq, ← Matrix.mul_assoc, hl, Matrix.one_mul, hr']

private theorem normalize_chart_gram
    (H A T D : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.PosDef)
    (hGram : H = Tᵀ * A * T) (hD : D = T * (CFC.sqrt H)⁻¹) :
    Dᵀ * A * D = 1 := by
  let R : Matrix (Fin 4) (Fin 4) ℝ := (CFC.sqrt H)⁻¹
  have hcolumns : D = T * R := hD
  calc
    Dᵀ * A * D = (Rᵀ * Tᵀ) * A * (T * R) := by
      rw [hcolumns, Matrix.transpose_mul]
    _ = Rᵀ * (Tᵀ * A * T) * R := by simp only [Matrix.mul_assoc]
    _ = Rᵀ * H * R := by rw [← hGram]
    _ = 1 := normalize_native_gram H hH

/- The trace and the determinant identity carry the same orientation
   coefficient. Its square drops out without requiring it to be constant
   on the chosen ball. Only the product with the signed density is fixed. -/
private theorem signed_pairing
    (y t : Model 4) (v : Fin 4 → ℝ) (ε ρ d s a : ℝ)
    (hε : ε * ε = 1) (hs : (ε * ρ) * d = s)
    (hv : ∀ i, v i = ε * t i)
    (hdet : (∑ i : Fin 4, y i * v i) = d * a) :
    ρ * ⟪y, t⟫_ℝ = s * a := by
  have hinner : ⟪y, t⟫_ℝ = ∑ i : Fin 4, y i * t i := by
    simp only [PiLp.inner_apply, Real.inner_apply]
  have hrow : (∑ i : Fin 4, y i * v i) = ε * ⟪y, t⟫_ℝ := by
    rw [hinner, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv, mul_left_comm]
  calc
    ρ * ⟪y, t⟫_ℝ = (ε * ε) * (ρ * ⟪y, t⟫_ℝ) := by rw [hε, one_mul]
    _ = (ε * ρ) * (ε * ⟪y, t⟫_ℝ) := by ring
    _ = (ε * ρ) * (d * a) := by rw [← hrow, hdet]
    _ = s * a := by rw [← mul_assoc, hs]

/-- In the selected chart a single sign works for every row and every
    covector at every point of a closed ball. The only pointwise frame
    information used is the actual metric normalization and orientation. -/
theorem one_metric_chart_reads_the_selected_covector_and_every_cyclic_row :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let a : Fin 4 → Fin 4 := ![1,0,0,0];
    let d : Fin 4 → Fin 4 := ![2,3,1,2];
    let u : Fin 4 → Fin 4 := ![3,2,3,1];
    let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
      B ![f (a i),f (d i),f (u i)];
    ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧ Metric.closedBall z r ⊆ c.target ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ w ∈ Metric.closedBall z r,
          let D := mat (F w);
          let A := ASDGeometry.chartMetricGram G g p w;
          0 < ρ w ∧ (ε (c.symm w) * ρ w) * Matrix.det D = s ∧ Dᵀ * A * D = 1 ∧
          ∀ y : Model 4,
            let Y := fun i : Fin 4 => ∑ k : Fin 4, D⁻¹ k i * y k;
            ∃ L : Model 4 →L[ℝ] ℝ,
              (∀ i, L (b i) = Y i) ∧ (∀ i, L (F w i) = y i) ∧
              (∀ i, (Y i) ^ 2 ≤ A i i * ‖y‖ ^ 2) ∧
              (∀ h : Model 4 →L[ℝ] ℝ,
                ⟪y, (WithLp.toLp 2 (fun i => h (F w i)) : Model 4)⟫_ℝ =
                  ∑ i : Fin 4, ∑ j : Fin 4, A⁻¹ i j * Y j * h (b i)) ∧
              ∀ (R : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (t : Model 4),
                (∀ i, W R (F w) i = ε (c.symm w) * t i) →
                ρ w * ⟪y, t⟫_ℝ = s * (∑ i : Fin 4, Y i * W R b i) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g ε e hS hFrames p c j F mat ρ b a d u W z hz
  obtain ⟨r, hr, hsub, s, hs, hball⟩ :=
    (OriginalEveryRegularScalarProbeHasOnePhysicalOrientationSignLocally.every_regular_scalar_probe_has_one_physical_orientation_sign_locally
      S hS hFrames p).2.2 z hz
  refine ⟨r, hr, hsub, s, hs, ?_⟩
  intro w hw D A
  obtain ⟨hρ, hsign⟩ := hball w hw
  let q := c.symm w
  let H : Matrix (Fin 4) (Fin 4) ℝ := ASDGeometry.metricGram G g q
  let T : Matrix (Fin 4) (Fin 4) ℝ :=
    mat (fun i => j q (ASDGeometry.tangentFrame G q i))
  have hH : H.PosDef :=
    @CFCMetricReadout.metricGram_posDef 4 P _
      (ASDGeometry.complementCharts G) (ASDGeometry.complementManifold G) g q
  have hGram : H = Tᵀ * A * T := chart_tangent_gram G g p w (hsub hw)
  have hD : D = T * (CFC.sqrt H)⁻¹ := chart_metric_columns G g q (j q)
  have hunit : Dᵀ * A * D = 1 :=
    normalize_chart_gram H A T D hH hGram hD
  refine ⟨hρ, hsign, hunit, ?_⟩
  intro y Y
  obtain ⟨L, hb, hf, hbound, hpair, halt⟩ :=
    OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings.a_regular_metric_frame_has_one_coordinate_covector_and_three_pairings
      (F w) A hunit y
  refine ⟨L, hb, hf, hbound, hpair, ?_⟩
  intro R t ht
  have hε : ε q * ε q = 1 := by
    dsimp only [ε]
    split <;> simp
  exact signed_pairing y t (W R (F w)) (ε q) (ρ w) (Matrix.det D) s
    (∑ i : Fin 4, Y i * W R b i) hε hsign ht (halt R)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let a : Fin 4 → Fin 4 := ![1,0,0,0];
    let d : Fin 4 → Fin 4 := ![2,3,1,2];
    let u : Fin 4 → Fin 4 := ![3,2,3,1];
    let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
      B ![f (a i),f (d i),f (u i)];
    ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧ Metric.closedBall z r ⊆ c.target ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ w ∈ Metric.closedBall z r,
          let D := mat (F w);
          let A := ASDGeometry.chartMetricGram G g p w;
          0 < ρ w ∧ (ε (c.symm w) * ρ w) * Matrix.det D = s ∧ Dᵀ * A * D = 1 ∧
          ∀ y : Model 4,
            let Y := fun i : Fin 4 => ∑ k : Fin 4, D⁻¹ k i * y k;
            ∃ L : Model 4 →L[ℝ] ℝ,
              (∀ i, L (b i) = Y i) ∧ (∀ i, L (F w i) = y i) ∧
              (∀ i, (Y i) ^ 2 ≤ A i i * ‖y‖ ^ 2) ∧
              (∀ h : Model 4 →L[ℝ] ℝ,
                ⟪y, (WithLp.toLp 2 (fun i => h (F w i)) : Model 4)⟫_ℝ =
                  ∑ i : Fin 4, ∑ j : Fin 4, A⁻¹ i j * Y j * h (b i)) ∧
              ∀ (R : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (t : Model 4),
                (∀ i, W R (F w) i = ε (c.symm w) * t i) →
                ρ w * ⟪y, t⟫_ℝ = s * (∑ i : Fin 4, Y i * W R b i) := one_metric_chart_reads_the_selected_covector_and_every_cyclic_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow
