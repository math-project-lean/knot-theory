import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
import Mathlib.MeasureTheory.Function.Holder

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option Elab.async false
set_option maxHeartbeats 350000
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualStrongFirstJets

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ Jet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative (Closed readClosed)
open OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows (FirstJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows matrixRead)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (V direction)

def ExpectedActualContinuousClosedReadsHaveTheirBoundedCarriers : Prop :=
  letI : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W],
    ∃ T : C(Closed, W) →L[ℝ] Lp W ∞ μ,
      (∀ F, (fun x : E4 => T F x) =ᵐ[μ] readClosed F) ∧
      ∀ F, ‖T F‖ ≤ ‖F‖

def ExpectedActualFixedSmoothDilationHasUniformMatrixCoefficients : Prop :=
  letI : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  ∀ A : Fin 4 → E4 → V, (∀ i, ContDiff ℝ ∞ (A i)) →
    ∃ M : ℝ → Fin 4 → C(Closed, Matrix2), Continuous M ∧
      ∀ (r : ℝ) i (x : Closed), M r i x = matrixRead (dilatedConnection r A i x)

def ExpectedActualSameDilationHasStrongFirstMatrixRows : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  ∀ (t : ℕ → Icc (0 : ℝ) 1) (r : ℝ) (A : Fin 4 → E4 → V)
    (G : ℕ → Jet Matrix2) (U : ℕ → E4 → SU2) (Ulim : E4 → SU2)
    (f : ℕ → C(Closed, Matrix2)) (F : C(Closed, Matrix2))
    (a : ℕ → Fin 4 → FirstJet) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
    (v₃ : Fin 4 → Lp V 3 μ) (v₄ : Fin 4 → Lp V 4 μ),
    Tendsto (fun n => (t n : ℝ)) atTop (𝓝 r) →
    (∀ i, ContDiff ℝ ∞ (A i)) →
    Tendsto f atTop (𝓝 F) →
    (∀ n, readClosed (f n) =ᵐ[μ] fun x => (U n x : Matrix2)) →
    ((fun x : E4 => (Ulim x : Matrix2)) =ᵐ[μ] readClosed F) →
    (∀ n, (fun x : E4 => (G n).1 x) =ᵐ[μ] fun x => (U n x : Matrix2)) →
    Tendsto (fun n i => (a n i).1) atTop (𝓝 v₃) →
    Tendsto a₄ atTop (𝓝 v₄) →
    (∀ n i, (fun x : E4 => a₄ n i x) =ᵐ[μ] fun x => (a n i).1 x) →
    (∀ i, (fun x : E4 => v₃ i x) =ᵐ[μ] fun x => v₄ i x) →
    (∀ n, ∀ᵐ x ∂μ, actualGaugeRows (U n x)
      (fun i => dilatedConnection (t n) A i x)
      (fun k i => direction (dilatedConnection (t n) A i) k x)
      (fun i => (G n).2.1 i x) (fun k i => (G n).2.2 i k x)
      (fun i => (a n i).1 x) (fun k i => (a n i).2 k x)) →
    ∃ (u₃ : Lp Matrix2 3 μ) (P₃ : Fin 4 → Lp Matrix2 3 μ)
      (P₄ : ℕ → Fin 4 → Lp Matrix2 4 μ) (Q₄ : Fin 4 → Lp Matrix2 4 μ),
      ((fun x : E4 => u₃ x) =ᵐ[μ] fun x => (Ulim x : Matrix2)) ∧
      Tendsto (fun n => (G n).1) atTop (𝓝 u₃) ∧
      (∀ i, (fun x : E4 => P₃ i x) =ᵐ[μ] fun x =>
        (Ulim x : Matrix2) * matrixRead (dilatedConnection r A i x) -
          matrixRead (v₃ i x) * (Ulim x : Matrix2)) ∧
      (∀ n i, (fun x : E4 => P₄ n i x) =ᵐ[μ] fun x => (G n).2.1 i x) ∧
      (∀ i, (fun x : E4 => P₃ i x) =ᵐ[μ] fun x => Q₄ i x) ∧
      Tendsto (fun n => (G n).2.1) atTop (𝓝 P₃) ∧ Tendsto P₄ atTop (𝓝 Q₄)

private instance : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_ball_lt_top

private theorem ae_mem_closed : ∀ᵐ x ∂μ, x ∈ (Metric.closedBall (0 : E4) 1) := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4))
    (Metric.isOpen_ball (x := (0 : E4)) (ε := 1)).measurableSet] with x hx
  exact Metric.ball_subset_closedBall hx

private theorem closed_read_bound [CompactSpace Closed]
    {W : Type u} [NormedAddCommGroup W] (F : C(Closed, W)) :
    ∀ᵐ x ∂μ, ‖readClosed F x‖ ≤ ‖F‖ := by
  filter_upwards [ae_mem_closed] with x hx
  simpa only [readClosed, dite_eq_left hx] using F.norm_coe_le_norm ⟨x, hx⟩

private theorem closed_read_measurable
    {W : Type u} [NormedAddCommGroup W] (F : C(Closed, W)) :
    AEStronglyMeasurable (readClosed F) μ := by
  apply ContinuousOn.aestronglyMeasurable _ Metric.isOpen_ball.measurableSet
  apply ContinuousOn.mono _ Metric.ball_subset_closedBall
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert F.continuous using 1
  ext x
  simp only [Set.domRestrict_apply, readClosed, dite_eq_left x.property]

private theorem closed_reads_into_lp [CompactSpace Closed]
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ T : C(Closed, W) →L[ℝ] Lp W p μ,
      (∀ F, (fun x : E4 => T F x) =ᵐ[μ] readClosed F) ∧
      ∀ F, ‖T F‖ ≤ (measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹ * ‖F‖ := by
  let hF (F : C(Closed, W)) : MemLp (readClosed F) p μ :=
    MemLp.of_bound (closed_read_measurable F) ‖F‖ (closed_read_bound F)
  let read (F : C(Closed, W)) : Lp W p μ := (hF F).toLp (readClosed F)
  have hRead (F : C(Closed, W)) : (fun x : E4 => read F x) =ᵐ[μ] readClosed F :=
    MemLp.coeFn_toLp (hF F)
  let T₀ : C(Closed, W) →ₗ[ℝ] Lp W p μ :=
    { toFun := read
      map_add' := by
        intro F G
        apply Lp.ext
        filter_upwards [hRead (F + G), hRead F, hRead G,
          Lp.coeFn_add (read F) (read G), ae_mem_closed] with x hFG hFx hGx hLp hx
        change read (F + G) x = (read F + read G) x
        rw [hFG, hLp]
        change readClosed (F + G) x = read F x + read G x
        rw [hFx, hGx]
        simp only [readClosed, dite_eq_left hx, ContinuousMap.add_apply]
      map_smul' := by
        intro c F
        apply Lp.ext
        filter_upwards [hRead (c • F), hRead F, Lp.coeFn_smul c (read F), ae_mem_closed]
          with x hcF hFx hLp hx
        change read (c • F) x = (c • read F) x
        rw [hcF, hLp]
        change readClosed (c • F) x = c • read F x
        rw [hFx]
        simp only [readClosed, dite_eq_left hx, ContinuousMap.smul_apply] }
  have hNorm (F : C(Closed, W)) :
      ‖T₀ F‖ ≤ (measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹ * ‖F‖ := by
    apply Lp.norm_le_of_ae_bound (norm_nonneg F)
    filter_upwards [hRead F, closed_read_bound F] with x h₁ h₂
    change ‖read F x‖ ≤ ‖F‖
    rw [h₁]
    exact h₂
  exact ⟨T₀.mkContinuous _ hNorm, hRead, hNorm⟩

theorem the_actual_continuous_closed_reads_have_their_bounded_carriers :
    ExpectedActualContinuousClosedReadsHaveTheirBoundedCarriers.{u} := by
  let : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  intro W _ _
  obtain ⟨T, hT, hN⟩ := closed_reads_into_lp W ∞
  exact ⟨T, hT, fun F => by simpa using hN F⟩

theorem the_actual_fixed_smooth_dilation_has_uniform_matrix_coefficients :
    ExpectedActualFixedSmoothDilationHasUniformMatrixCoefficients := by
  let : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  intro A hA
  obtain ⟨read, _, hRead, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  let joint (i : Fin 4) : C(ℝ × Closed, Matrix2) :=
    ⟨fun q => read (q.1 • A i (q.1 • (q.2 : E4))),
      read.continuous.comp <| continuous_fst.smul <|
        (hA i).continuous.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))⟩
  refine ⟨fun r i => (joint i).curry r, continuous_pi fun i => (joint i).curry.continuous, ?_⟩
  intro r i x
  change read (r • A i (r • (x : E4))) = matrixRead (dilatedConnection r A i x)
  exact hRead _

private def first_product {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (mulR : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2) (read : V →L[ℝ] Matrix2)
    (u : Lp Matrix2 ∞ μ) (m : Lp Matrix2 p μ) (a : Lp V p μ) : Lp Matrix2 p μ :=
  (mulR.holderL μ ∞ p p) u m - (mulR.flip.holderL μ ∞ p p) u (read.compLpL p μ a)

private theorem first_product_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (mulR : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2) (read : V →L[ℝ] Matrix2)
    {U : ℕ → Lp Matrix2 ∞ μ} {u : Lp Matrix2 ∞ μ}
    {M : ℕ → Lp Matrix2 p μ} {m : Lp Matrix2 p μ}
    {A : ℕ → Lp V p μ} {a : Lp V p μ}
    (hU : Tendsto U atTop (𝓝 u)) (hM : Tendsto M atTop (𝓝 m))
    (hA : Tendsto A atTop (𝓝 a)) :
    Tendsto (fun n => first_product mulR read (U n) (M n) (A n)) atTop
      (𝓝 (first_product mulR read u m a)) := by
  let B := Lp Matrix2 ∞ μ × Lp Matrix2 p μ
  let left (z : B) : Lp Matrix2 p μ := (mulR.holderL μ ∞ p p) z.1 z.2
  let right (z : B) : Lp Matrix2 p μ := (mulR.flip.holderL μ ∞ p p) z.1 z.2
  have hLeft : Continuous left :=
    ((mulR.holderL μ ∞ p p).continuous.comp continuous_fst).clm_apply continuous_snd
  have hRight : Continuous right :=
    ((mulR.flip.holderL μ ∞ p p).continuous.comp continuous_fst).clm_apply continuous_snd
  let R := read.compLpL p μ
  have hReadA : Tendsto (fun n => R (A n)) atTop (𝓝 (R a)) :=
    (R.continuous.tendsto a).comp hA
  have hLT : Tendsto left (𝓝 (u, m)) (𝓝 (left (u, m))) := hLeft.tendsto _
  have hRT : Tendsto right (𝓝 (u, R a)) (𝓝 (right (u, R a))) := hRight.tendsto _
  have hL : Tendsto (fun n => left (U n, M n)) atTop (𝓝 (left (u, m))) :=
    hLT.comp (hU.prodMk_nhds hM)
  have hR : Tendsto (fun n => right (U n, R (A n))) atTop (𝓝 (right (u, R a))) :=
    hRT.comp (hU.prodMk_nhds hReadA)
  exact hL.sub hR

private theorem first_product_read {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (mulR : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2) (read : V →L[ℝ] Matrix2)
    (hMul : ∀ X Y, mulR X Y = X * Y) (hRead : ∀ z, read z = matrixRead z)
    (u : Lp Matrix2 ∞ μ) (m : Lp Matrix2 p μ) (a : Lp V p μ)
    {U M : E4 → Matrix2} {A : E4 → V}
    (hu : (fun x : E4 => u x) =ᵐ[μ] U) (hm : (fun x : E4 => m x) =ᵐ[μ] M)
    (ha : (fun x : E4 => a x) =ᵐ[μ] A) :
    (fun x : E4 => first_product mulR read u m a x) =ᵐ[μ]
      fun x => U x * M x - matrixRead (A x) * U x := by
  filter_upwards [Lp.coeFn_sub ((mulR.holderL μ ∞ p p) u m)
      ((mulR.flip.holderL μ ∞ p p) u (read.compLpL p μ a)),
    mulR.coeFn_holder (r := p) u m, mulR.flip.coeFn_holder (r := p) u (read.compLpL p μ a),
    read.coeFn_compLpL (μ := μ) a, hu, hm, ha] with x hs hl hr hReadA hux hmx hax
  rw [first_product, hs]
  change ((mulR.holderL μ ∞ p p) u m) x -
    ((mulR.flip.holderL μ ∞ p p) u (read.compLpL p μ a)) x = _
  change (mulR.holder p u m) x = _ at hl
  change (mulR.flip.holder p u (read.compLpL p μ a)) x = _ at hr
  change (mulR.holder p u m) x - (mulR.flip.holder p u (read.compLpL p μ a)) x = _
  rw [hl, hr]
  change mulR (u x) (m x) - mulR ((read.compLpL p μ a) x) (u x) = _
  rw [hReadA, hux, hmx, hax, hMul, hMul]
  exact congrArg (fun m => U x * M x - m * U x) (hRead (A x))

private theorem closed_coefficient_read [CompactSpace Closed]
    {p : ℝ≥0∞} (T : C(Closed, Matrix2) → Lp Matrix2 p μ)
    (hT : ∀ F, (fun x : E4 => T F x) =ᵐ[μ] readClosed F)
    (F : C(Closed, Matrix2)) (φ : E4 → Matrix2)
    (hF : ∀ x : Closed, F x = φ x) :
    (fun x : E4 => T F x) =ᵐ[μ] φ := by
  filter_upwards [hT F, ae_mem_closed] with x h hx
  rw [h]
  simpa only [readClosed, dite_eq_left hx] using hF ⟨x, hx⟩

theorem the_same_actual_dilation_has_strong_first_matrix_rows :
    ExpectedActualSameDilationHasStrongFirstMatrixRows := by
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  intro t r A G U Ulim f F a a₄ v₃ v₄ ht hA hf hU hUlim hG ha₃ ha₄ haRead hvRead hRows
  obtain ⟨Ttop, hTtop, _⟩ := the_actual_continuous_closed_reads_have_their_bounded_carriers Matrix2
  obtain ⟨T₃, hT₃, _⟩ := closed_reads_into_lp Matrix2 3
  obtain ⟨T₄, hT₄, _⟩ := closed_reads_into_lp Matrix2 4
  obtain ⟨M, hM, hMRead⟩ := the_actual_fixed_smooth_dilation_has_uniform_matrix_coefficients A hA
  obtain ⟨mulR, _, _, hMul, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨read, _, hRead, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  let u₃ := T₃ F
  let as₃ (n : ℕ) (i : Fin 4) := (a n i).1
  let P₃ (n : ℕ) (i : Fin 4) :=
    first_product mulR read (Ttop (f n)) (T₃ (M (t n) i)) (as₃ n i)
  let Q₃ (i : Fin 4) := first_product mulR read (Ttop F) (T₃ (M r i)) (v₃ i)
  let P₄ (n : ℕ) (i : Fin 4) :=
    first_product mulR read (Ttop (f n)) (T₄ (M (t n) i)) (a₄ n i)
  let Q₄ (i : Fin 4) := first_product mulR read (Ttop F) (T₄ (M r i)) (v₄ i)
  have hUtop (n : ℕ) : (fun x : E4 => Ttop (f n) x) =ᵐ[μ] fun x => (U n x : Matrix2) :=
    (hTtop (f n)).trans (hU n)
  have hutop : (fun x : E4 => Ttop F x) =ᵐ[μ] fun x => (Ulim x : Matrix2) :=
    (hTtop F).trans hUlim.symm
  have hConvergeU : Tendsto (fun n => Ttop (f n)) atTop (𝓝 (Ttop F)) :=
    Ttop.continuous.continuousAt.tendsto.comp hf
  have hConvergeM (i : Fin 4) : Tendsto (fun n => M (t n) i) atTop (𝓝 (M r i)) :=
    ((continuous_apply i).comp hM).continuousAt.tendsto.comp ht
  have hProduct₃ : Tendsto P₃ atTop (𝓝 Q₃) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact first_product_tendsto mulR read hConvergeU
      (T₃.continuous.continuousAt.tendsto.comp (hConvergeM i)) (tendsto_pi_nhds.mp ha₃ i)
  have hProduct₄ : Tendsto P₄ atTop (𝓝 Q₄) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact first_product_tendsto mulR read hConvergeU
      (T₄.continuous.continuousAt.tendsto.comp (hConvergeM i)) (tendsto_pi_nhds.mp ha₄ i)
  have hValue (n : ℕ) : (G n).1 = T₃ (f n) :=
    Lp.ext ((hG n).trans ((hT₃ (f n)).trans (hU n)).symm)
  have hPhysical (n : ℕ) (i : Fin 4) :
      (fun x : E4 => (G n).2.1 i x) =ᵐ[μ] fun x =>
        (U n x : Matrix2) * matrixRead (dilatedConnection (t n) A i x) -
          matrixRead ((a n i).1 x) * (U n x : Matrix2) := by
    filter_upwards [hRows n] with x hx
    exact (OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.the_same_gauge_rows_recover_their_actual_derivatives
      (U n x) _ _ _ _ _ _ hx).1 i
  have hJet₃ (n : ℕ) : (G n).2.1 = P₃ n := by
    funext i
    apply Lp.ext
    exact (hPhysical n i).trans (first_product_read mulR read hMul hRead _ _ _
      (hUtop n) (closed_coefficient_read T₃ hT₃ _ _ (hMRead (t n) i)) .rfl).symm
  have hJet₄ (n : ℕ) (i : Fin 4) :
      (fun x : E4 => P₄ n i x) =ᵐ[μ] fun x => (G n).2.1 i x :=
    (first_product_read mulR read hMul hRead _ _ _ (hUtop n)
      (closed_coefficient_read T₄ hT₄ _ _ (hMRead (t n) i)) (haRead n i)).trans (hPhysical n i).symm
  have hQ₃ (i : Fin 4) :
      (fun x : E4 => Q₃ i x) =ᵐ[μ] fun x =>
        (Ulim x : Matrix2) * matrixRead (dilatedConnection r A i x) -
          matrixRead (v₃ i x) * (Ulim x : Matrix2) :=
    first_product_read mulR read hMul hRead _ _ _ hutop
      (closed_coefficient_read T₃ hT₃ _ _ (hMRead r i)) .rfl
  have hQ₄ (i : Fin 4) :
      (fun x : E4 => Q₄ i x) =ᵐ[μ] fun x =>
        (Ulim x : Matrix2) * matrixRead (dilatedConnection r A i x) -
          matrixRead (v₃ i x) * (Ulim x : Matrix2) :=
    first_product_read mulR read hMul hRead _ _ _ hutop
      (closed_coefficient_read T₄ hT₄ _ _ (hMRead r i)) (hvRead i).symm
  refine ⟨u₃, Q₃, P₄, Q₄, (hT₃ F).trans hUlim.symm,
    ?_, hQ₃, hJet₄, fun i => (hQ₃ i).trans (hQ₄ i).symm, ?_, hProduct₄⟩
  · simp only [hValue]
    change Tendsto (T₃ ∘ f) atTop (𝓝 (T₃ F))
    exact (T₃.continuous.tendsto F).comp hf
  · simp only [hJet₃]
    exact hProduct₃

end KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualStrongFirstJets

#print axioms KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualStrongFirstJets.the_actual_continuous_closed_reads_have_their_bounded_carriers
#print axioms KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualStrongFirstJets.the_actual_fixed_smooth_dilation_has_uniform_matrix_coefficients
#print axioms KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualStrongFirstJets.the_same_actual_dilation_has_strong_first_matrix_rows
