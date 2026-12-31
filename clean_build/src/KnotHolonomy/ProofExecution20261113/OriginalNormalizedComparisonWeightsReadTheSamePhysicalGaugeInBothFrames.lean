import KnotHolonomy.ProofExecution20261113.OriginalWeightedComparisonsHaveTheSameEquivariantSpecialUnitaryNormalization

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
set_option maxRecDepth 18000
open OriginalWeightedComparisonsHaveTheSameEquivariantSpecialUnitaryNormalization
open private isClosed_SU2 mem_closed_on_open_of_ae from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedComparisonWeightsReadTheSamePhysicalGaugeInBothFrames

universe u

/-- Undo a frame change in the specified order. In particular the left
frame is cancelled on the left and the right frame on the right. -/
private theorem cancel_both_frames
    (L R : SU2) (B C : Matrix2)
    (h : B = (L : Matrix2) * C * (R : Matrix2)) :
    C = star (L : Matrix2) * B * star (R : Matrix2) := by
  have hL : star (L : Matrix2) * (L : Matrix2) = 1 :=
    L.property.1.1
  have hR : (R : Matrix2) * star (R : Matrix2) = 1 :=
    R.property.1.2
  have hleft : star (L : Matrix2) * B = C * (R : Matrix2) := by
    rw [h, ← mul_assoc, ← mul_assoc, hL, one_mul]
  rw [hleft, mul_assoc, hR, mul_one]

/-- At a point admitting the finite representation, use the determinant
of the physical reading to normalize the original sum. The transformed
sum is another real blend with exactly the same weights. -/
private theorem physical_reading_of_blend
    {ι : Type u} [Fintype ι]
    (w : ι → ℝ) (U : ι → SU2)
    (H Q : Matrix2) (L R : SU2)
    (hQ : Q = ∑ i, w i • (U i : Matrix2))
    (hH : H = (L : Matrix2) * Q * (R : Matrix2))
    (hpos : 0 < H.det.re) :
    let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
    N H ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    0 < Q.det.re ∧ N Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    N H = (L : Matrix2) * N Q * (R : Matrix2) ∧
    N Q = star (L : Matrix2) * N H * star (R : Matrix2) := by
  intro N
  have hmain :=
    a_finite_real_blend_normalizes_in_both_frames_with_arbitrarily_small_value_and_first_row_errors.{u}
  have hframe := hmain.1 L R Q
  have hdet : H.det = Q.det := by
    rw [hH]
    exact hframe.1
  have hQpos : 0 < Q.det.re := by
    rw [← hdet]
    exact hpos
  have hsumpos : 0 < (∑ i, w i • (U i : Matrix2)).det.re := by
    rw [← hQ]
    exact hQpos
  have hblend := hmain.2.1 w U hsumpos
  have hQunit : N Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [hQ]
    exact hblend.1
  let T : ι → SU2 := fun i => L * U i * R
  have hsum : (∑ i, w i • (T i : Matrix2)) = H := by
    calc
      (∑ i, w i • (T i : Matrix2)) =
          (L : Matrix2) * (∑ i, w i • (U i : Matrix2)) * (R : Matrix2) :=
        (hblend.2 L R).1
      _ = (L : Matrix2) * Q * (R : Matrix2) := by
        rw [← hQ]
      _ = H := hH.symm
  have htpos : 0 < (∑ i, w i • (T i : Matrix2)).det.re := by
    rw [hsum]
    exact hpos
  have hHunit : N H ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [← hsum]
    exact (hmain.2.1 w T htpos).1
  have hread : N H = (L : Matrix2) * N Q * (R : Matrix2) := by
    rw [hH]
    exact hframe.2
  exact ⟨hHunit, hQpos, hQunit, hread,
    cancel_both_frames L R (N H) (N Q) hread⟩

/-- No regularity of the moving frames, real weights, or the original
reading is required. The witnesses for the finite sums are taken only
at the points of the given full measure set. -/
private theorem almost_everywhere_physical_reading
    {ι : Type u} [Fintype ι]
    (W : Set E4) (w : ι → E4 → ℝ)
    (H Q : E4 → Matrix2) (L R : E4 → SU2)
    (hW : IsOpen W) (hpos : ∀ x ∈ W, 0 < (H x).det.re)
    (hae : ∀ᵐ x ∂(volume : Measure E4).restrict W,
      (∃ U : ι → SU2, Q x = ∑ i, w i x • (U i : Matrix2)) ∧
      H x = (L x : Matrix2) * Q x * (R x : Matrix2)) :
    let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
    ∀ᵐ x ∂(volume : Measure E4).restrict W,
      N (H x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      0 < (Q x).det.re ∧
      N (Q x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      N (H x) = (L x : Matrix2) * N (Q x) * (R x : Matrix2) ∧
      N (Q x) = star (L x : Matrix2) * N (H x) * star (R x : Matrix2) := by
  intro N
  filter_upwards [hae, ae_restrict_mem hW.measurableSet] with x hx hxW
  obtain ⟨⟨U, hQ⟩, hH⟩ := hx
  exact physical_reading_of_blend (fun i => w i x) U
    (H x) (Q x) (L x) (R x) hQ hH (hpos x hxW)

/-- The choice of radius precedes both the open set and the function.
No first derivative of either moving frame enters the chain rule. -/
private theorem one_radius_for_open_windows
    (ε : ℝ) (hε : 0 < ε) :
    let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
    let e := S4StereographicMetric.basis
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (W : Set E4) (H : E4 → Matrix2),
        IsOpen W → ContDiffOn ℝ 1 H W →
        (∀ x ∈ W, ‖H x - 1‖ < δ ∧
          ∀ k, ‖fderiv ℝ H x (e k)‖ < δ) →
        ContDiffOn ℝ 1 (N ∘ H) W ∧
        ∀ x ∈ W, 0 < (H x).det.re ∧ ‖N (H x) - 1‖ < ε ∧
          ∀ k, fderiv ℝ (N ∘ H) x (e k) =
              fderiv ℝ N (H x) (fderiv ℝ H x (e k)) ∧
            ‖fderiv ℝ (N ∘ H) x (e k)‖ < ε := by
  intro N e
  have hmain :=
    a_finite_real_blend_normalizes_in_both_frames_with_arbitrarily_small_value_and_first_row_errors.{0}
  obtain ⟨δ, hδ, hnear⟩ := hmain.2.2 ε hε
  refine ⟨δ, hδ, ?_⟩
  intro W H hW hH hsmall
  have hlocal (x : E4) (hx : x ∈ W) :
      ContDiffAt ℝ 1 (N ∘ H) x ∧
      0 < (H x).det.re ∧ ‖N (H x) - 1‖ < ε ∧
      ∀ k, fderiv ℝ (N ∘ H) x (e k) =
          fderiv ℝ N (H x) (fderiv ℝ H x (e k)) ∧
        ‖fderiv ℝ (N ∘ H) x (e k)‖ < ε := by
    obtain ⟨hbase, hdirs⟩ := hsmall x hx
    have hHx : ContDiffAt ℝ 1 H x :=
      hH.contDiffAt (hW.mem_nhds hx)
    obtain ⟨hdet, _, hvalue, _, hchain⟩ := hnear (H x) hbase
    obtain ⟨hreg, hrows⟩ := hchain H x rfl hHx
    refine ⟨hreg, hdet, hvalue, ?_⟩
    intro k
    have hk : ‖fderiv ℝ H x (e k)‖ < δ :=
      hdirs k
    exact hrows (e k) hk
  constructor
  · intro x hx
    exact (hlocal x hx).1.contDiffWithinAt
  · intro x hx
    exact (hlocal x hx).2

/-- Only the continuous normalized reading is promoted from almost
everywhere to everywhere. -/
private theorem continuous_reading_in_SU2
    (W : Set E4) (H : E4 → Matrix2) (N : Matrix2 → Matrix2)
    (hW : IsOpen W)
    (hreg : ContDiffOn ℝ 1 (N ∘ H) W)
    (hae : ∀ᵐ x ∂(volume : Measure E4).restrict W,
      N (H x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∀ x ∈ W, N (H x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hcont : ContinuousOn (N ∘ H) W :=
    hreg.continuousOn
  have hclosed :
      IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) :=
    isClosed_SU2
  exact mem_closed_on_open_of_ae hW hcont hclosed hae

theorem on_every_open_window_one_radius_gives_the_actual_normalized_gauge_and_all_its_first_rows :
  let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M;
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {ι : Type u} [Fintype ι] (W : Set E4) (w : ι → E4 → ℝ)
      (H Q : E4 → Matrix2) (L R : E4 → SU2),
      let μ₀ := (volume : Measure E4).restrict W
      let e := S4StereographicMetric.basis
      IsOpen W → ContDiffOn ℝ 1 H W →
      (∀ x ∈ W, ‖H x - 1‖ < δ ∧ ∀ k, ‖fderiv ℝ H x (e k)‖ < δ) →
      (∀ᵐ x ∂μ₀, (∃ U : ι → SU2, Q x = ∑ i, w i x • (U i : Matrix2)) ∧
        H x = (L x : Matrix2) * Q x * (R x : Matrix2)) →
      ContDiffOn ℝ 1 (N ∘ H) W ∧
      (∀ x ∈ W, 0 < (H x).det.re ∧ N (H x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ‖N (H x) - 1‖ < ε ∧
        ∀ k, fderiv ℝ (N ∘ H) x (e k) = fderiv ℝ N (H x) (fderiv ℝ H x (e k)) ∧
          ‖fderiv ℝ (N ∘ H) x (e k)‖ < ε) ∧
      ∀ᵐ x ∂μ₀, 0 < (Q x).det.re ∧ N (Q x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        N (H x) = (L x : Matrix2) * N (Q x) * (R x : Matrix2) ∧
        N (Q x) = star (L x : Matrix2) * N (H x) * star (R x : Matrix2) := by
  intro N ε hε
  obtain ⟨δ, hδ, hwindow⟩ := one_radius_for_open_windows ε hε
  refine ⟨δ, hδ, ?_⟩
  intro ι inst W w H Q L R μ₀ e hW hH hsmall hae
  obtain ⟨hreg, hpoint⟩ := hwindow W H hW hH hsmall
  have hpos : ∀ x ∈ W, 0 < (H x).det.re := by
    intro x hx
    exact (hpoint x hx).1
  have hread :=
    almost_everywhere_physical_reading W w H Q L R hW hpos hae
  have hunitAE : ∀ᵐ x ∂μ₀,
      N (H x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    filter_upwards [hread] with x hx
    exact hx.1
  have hunit : ∀ x ∈ W,
      N (H x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    continuous_reading_in_SU2 W H N hW hreg hunitAE
  refine ⟨hreg, ?_, ?_⟩
  · intro x hx
    obtain ⟨hdet, hvalue, hrows⟩ := hpoint x hx
    refine ⟨hdet, hunit x hx, hvalue, ?_⟩
    intro k
    exact hrows k
  · filter_upwards [hread] with x hx
    exact hx.2

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedComparisonWeightsReadTheSamePhysicalGaugeInBothFrames
