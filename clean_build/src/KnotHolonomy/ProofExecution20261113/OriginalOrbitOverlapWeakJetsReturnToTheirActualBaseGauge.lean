import KnotHolonomy.ProofExecution20261113.OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
import KnotHolonomy.ProofExecution20261113.OriginalCoulombAtlasHasItsActualAffineOverlapJets
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrbitOverlapWeakJetsReturnToTheirActualBaseGauge

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
  (OrbitIndex orbitStageChart orbitStageBack orbitStageOverlap)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapRelativeRow overlapRelativeSecondRow overlapRelativeW26)

def ExpectedActualOrbitOverlapAndBaseDomainsAreTheSameAffineWindows : Prop :=
  ∀ (ν : ℕ) (I : Type u) (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (c : I → E4) (r : I → ℝ) (i j : OrbitIndex ν I),
    let U := Metric.ball (0 : E4) (1 / 8)
    let chart := orbitStageChart O c r
    let back := orbitStageBack O c r
    let V := fun q => chart q '' U
    let W := orbitStageOverlap O c r i j
    (∀ i, 0 < r i) →
    IsOpen W ∧ IsOpen (V i ∩ V j) ∧
    chart i '' W = V i ∩ V j ∧ back i '' (V i ∩ V j) = W ∧
    (∀ x, back i (chart i x) = x) ∧ ∀ x, chart i (back i x) = x

def ExpectedActualOrbitOverlapWeakJetsReturnToTheirIdenticalBaseGauge : Prop :=
  ∀ (ν : ℕ) (I : Type u) (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (c : I → E4) (r : I → ℝ) (i j : OrbitIndex ν I)
    (h : E4 → SU2) (H : E4 → Matrix2)
    (D : Fin 4 → E4 → Matrix2) (Q : Fin 4 → Fin 4 → E4 → Matrix2),
    let U := Metric.ball (0 : E4) (1 / 8)
    let back := orbitStageBack O c r
    let V := fun q => orbitStageChart O c r q '' U
    let W := orbitStageOverlap O c r i j
    let H' := fun x => (h x : Matrix2)
    let D' := fun k x => (r i.2)⁻¹ • D k (back i x)
    let Q' := fun l k x => ((r i.2)⁻¹)^2 • Q l k (back i x)
    (∀ i, 0 < r i) →
    (∀ x ∈ V i ∩ V j, H' x = H (back i x)) →
    MatrixOverlapJet W H D Q →
    MatrixOverlapJet (V i ∩ V j) H' D' Q'

def ExpectedActualBaseGaugeUsesItsTwoNativeConnectionReads : Prop :=
  ∀ (ν : ℕ) (I : Type u) (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (c : I → E4) (r : I → ℝ) (i j : OrbitIndex ν I)
    (h : E4 → SU2) (H : E4 → Matrix2)
    (A : OrbitIndex ν I → Fin 4 → E4 → V)
    (J : OrbitIndex ν I → Fin 4 → Fin 4 → E4 → V),
    let U := Metric.ball (0 : E4) (1 / 8)
    let chart := orbitStageChart O c r
    let back := orbitStageBack O c r
    let V := fun q => chart q '' U
    let T := back j ∘ chart i
    let W := orbitStageOverlap O c r i j
    let A₀ := fun q k x => (r q.2)⁻¹ • A q k (back q x)
    let J₀ := fun q l k x => ((r q.2)⁻¹)^2 • J q l k (back q x)
    let b := fun k x => (r i.2 / r j.2) • A j k (T x)
    let K := fun l k x => (r i.2 / r j.2)^2 • J j l k (T x)
    let H' := fun x => (h x : Matrix2)
    (∀ i, 0 < r i) →
    (∀ x ∈ V i ∩ V j, H' x = H (back i x)) →
    overlapRelativeW26 W H (A i) b (J i) K →
    overlapRelativeW26 (V i ∩ V j) H' (A₀ i) (A₀ j) (J₀ i) (J₀ j) ∧
    (∀ x ∈ V i ∩ V j, ∀ k,
      overlapRelativeRow H' (A₀ i) (A₀ j) k x =
        (r i.2)⁻¹ • overlapRelativeRow H (A i) b k (back i x)) ∧
    ∀ x ∈ V i ∩ V j, ∀ l k,
      overlapRelativeSecondRow H' (A₀ i) (A₀ j) (J₀ i) (J₀ j) l k x =
        ((r i.2)⁻¹)^2 • overlapRelativeSecondRow H (A i) b (J i) K l k (back i x)


open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_domains_transport_their_same_open_sets
    the_actual_affine_overlap_pulls_its_ordered_second_matrix_rows
    the_actual_relative_formula_scales_its_literal_first_and_second_rows)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapWeakDerivative)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)

private theorem orbit_stage_inverse {ν : ℕ} {I : Type u}
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ)
    (q : OrbitIndex ν I) (hr : 0 < r q.2) :
    Function.LeftInverse (orbitStageBack O c r q) (orbitStageChart O c r q) ∧
    Function.RightInverse (orbitStageBack O c r q) (orbitStageChart O c r q) := by
  constructor <;> intro x <;> unfold orbitStageBack orbitStageChart
  · rw [show O q.1 (c q.2) + r q.2 • x - O q.1 (c q.2) = r q.2 • x by abel,
      smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel

private theorem orbit_stage_back_affine {ν : ℕ} {I : Type u}
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ) (q : OrbitIndex ν I) :
    orbitStageBack O c r q =
      (fun x => -((r q.2)⁻¹ • O q.1 (c q.2)) + (r q.2)⁻¹ • x) := by
  funext x
  unfold orbitStageBack
  rw [smul_sub, sub_eq_add_neg, add_comm]

theorem the_actual_orbit_overlap_and_base_domains_are_the_same_affine_windows :
    ExpectedActualOrbitOverlapAndBaseDomainsAreTheSameAffineWindows.{u} := by
  intro ν I O c r i j U chart back V W hr
  obtain ⟨hiLeft', hiRight'⟩ := orbit_stage_inverse O c r i (hr i.2)
  have hiLeft (x : E4) : back i (chart i x) = x := hiLeft' x
  have hiRight (x : E4) : chart i (back i x) = x := hiRight' x
  have hV (q : OrbitIndex ν I) : IsOpen (V q) := by
    obtain ⟨hqLeft', hqRight⟩ := orbit_stage_inverse O c r q (hr q.2)
    have hqLeft (x : E4) : back q (chart q x) = x := hqLeft' x
    have hPreimage : V q = back q ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change back q (chart q y) ∈ U
        rw [hqLeft y]
        exact hy
      · intro hx
        exact ⟨back q x, hx, hqRight x⟩
    rw [hPreimage]
    apply Metric.isOpen_ball.preimage
    change Continuous (orbitStageBack O c r q)
    rw [orbit_stage_back_affine]
    fun_prop
  obtain ⟨hW, _, _, hImage, _, _⟩ :=
    the_actual_affine_overlap_domains_transport_their_same_open_sets
      (O i.1 (c i.2)) (O j.1 (c j.2)) (r i.2) (r j.2) U U
      (hr i.2) (hr j.2) Metric.isOpen_ball Metric.isOpen_ball
  have hChartImage : chart i '' W = V i ∩ V j := hImage
  refine ⟨hW, (hV i).inter (hV j), hChartImage, ?_, hiLeft, hiRight⟩
  rw [← hChartImage]
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [hiLeft y]
    exact hy
  · intro hx
    exact ⟨chart i x, ⟨x, hx, rfl⟩, hiLeft x⟩

private theorem weak_matrix_row_congr {S : Set E4} {f f' D D' : E4 → Matrix2} {k : Fin 4}
    (hf : f =ᵐ[volume.restrict S] f') (hD : D =ᵐ[volume.restrict S] D')
    (h : overlapWeakDerivative S f D k) : overlapWeakDerivative S f' D' k := by
  intro φ hφ hCompact hSupports
  obtain ⟨hLeft, hRight, hIntegral⟩ := h φ hφ hCompact hSupports
  have hTestD := hD.mono fun x hx => congrArg (fun M : Matrix2 => φ x • M) hx
  have hTestF := hf.mono fun x hx => congrArg (fun M : Matrix2 => direction φ k x • M) hx
  refine ⟨hLeft.congr (hTestD.mono fun _ hx => congrArg norm hx),
    hRight.congr (hTestF.mono fun _ hx => congrArg norm hx), ?_⟩
  rw [← integral_congr_ae hTestD, ← integral_congr_ae hTestF]
  exact hIntegral

private theorem matrix_overlap_jet_congr {S : Set E4} {f f' : E4 → Matrix2}
    {D D' : Fin 4 → E4 → Matrix2} {Q Q' : Fin 4 → Fin 4 → E4 → Matrix2}
    (hf : f =ᵐ[volume.restrict S] f') (hD : ∀ k, D k =ᵐ[volume.restrict S] D' k)
    (hQ : ∀ l k, Q l k =ᵐ[volume.restrict S] Q' l k)
    (h : MatrixOverlapJet S f D Q) : MatrixOverlapJet S f' D' Q' := by
  exact ⟨MemLp.ae_eq hf h.1,
    fun k => ⟨MemLp.ae_eq (hD k) (h.2.1 k).1, weak_matrix_row_congr hf (hD k) (h.2.1 k).2⟩,
    fun l k => ⟨MemLp.ae_eq (hQ l k) (h.2.2 l k).1, weak_matrix_row_congr (hD k) (hQ l k) (h.2.2 l k).2⟩⟩

theorem the_actual_orbit_overlap_weak_jets_return_to_their_identical_base_gauge :
    ExpectedActualOrbitOverlapWeakJetsReturnToTheirIdenticalBaseGauge.{u} := by
  intro ν I O c r i j h H D Q U back V W H' D' Q' hr hRead hJet
  obtain ⟨_, hOpen, _, hWindow, _, _⟩ :=
    the_actual_orbit_overlap_and_base_domains_are_the_same_affine_windows ν I O c r i j hr
  let s := (r i.2)⁻¹
  let z := -(s • O i.1 (c i.2))
  have hAffine : back i = (fun x => z + s • x) := orbit_stage_back_affine O c r i
  have hSource : MatrixOverlapJet ((fun x => z + s • x) '' (V i ∩ V j)) H D Q := by
    rw [← hAffine, hWindow]
    exact hJet
  have hPulled : MatrixOverlapJet (V i ∩ V j) (H ∘ back i) D' Q' := by
    change MatrixOverlapJet (V i ∩ V j) (H ∘ back i)
      (fun k x => s • D k (back i x)) (fun l k x => s^2 • Q l k (back i x))
    rw [hAffine]
    exact the_actual_affine_overlap_pulls_its_ordered_second_matrix_rows z s (V i ∩ V j) H D Q
      (inv_pos.mpr (hr i.2)) hOpen hSource.1 hSource.2.1 hSource.2.2
  have hReadAE : H ∘ back i =ᵐ[volume.restrict (V i ∩ V j)] H' :=
    (ae_restrict_mem hOpen.measurableSet).mono fun x hx => (hRead x hx).symm
  exact matrix_overlap_jet_congr hReadAE (fun _ => EventuallyEq.rfl) (fun _ _ => EventuallyEq.rfl) hPulled

theorem the_actual_base_gauge_uses_its_two_native_connection_reads :
    ExpectedActualBaseGaugeUsesItsTwoNativeConnectionReads.{u} := by
  intro ν I O c r i j h H A J U chart back V T W A₀ J₀ b K H' hr hRead hRows
  let s := (r i.2)⁻¹
  let z := -(s • O i.1 (c i.2))
  have hAffine : back i = (fun x => z + s • x) := orbit_stage_back_affine O c r i
  obtain ⟨_, hOpen, _, _, _, hiRight'⟩ :=
    the_actual_orbit_overlap_and_base_domains_are_the_same_affine_windows ν I O c r i j hr
  have hiRight (x : E4) : chart i (back i x) = x := hiRight' x
  have hRatio : s * (r i.2 / r j.2) = (r j.2)⁻¹ := by
    dsimp only [s]
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (hr i.2).ne', one_mul]
  have hAR (k : Fin 4) (x : E4) : A₀ j k x = s • b k (back i x) := by
    change (r j.2)⁻¹ • A j k (back j x) =
      s • ((r i.2 / r j.2) • A j k (back j (chart i (back i x))))
    rw [hiRight x, smul_smul, hRatio]
  have hJR (l k : Fin 4) (x : E4) : J₀ j l k x = s^2 • K l k (back i x) := by
    change ((r j.2)⁻¹)^2 • J j l k (back j x) =
      s^2 • ((r i.2 / r j.2)^2 • J j l k (back j (chart i (back i x))))
    rw [hiRight x, smul_smul, ← mul_pow, hRatio]
  obtain ⟨hScaledFirst, hScaledSecond⟩ :=
    the_actual_relative_formula_scales_its_literal_first_and_second_rows z s H (A i) b (J i) K
  have hFirst (x : E4) (hx : x ∈ V i ∩ V j) (k : Fin 4) :
      overlapRelativeRow H' (A₀ i) (A₀ j) k x =
        s • overlapRelativeRow H (A i) b k (back i x) := by
    calc
      _ = overlapRelativeRow (H ∘ back i) (A₀ i) (fun k x => s • b k (back i x)) k x := by
        simp only [overlapRelativeRow, Function.comp_apply, hRead x hx, hAR]
      _ = _ := by
        change overlapRelativeRow (H ∘ back i) (fun k y => s • A i k (back i y))
          (fun k y => s • b k (back i y)) k x = s • overlapRelativeRow H (A i) b k (back i x)
        rw [hAffine]
        exact hScaledFirst k x
  have hSecond (x : E4) (hx : x ∈ V i ∩ V j) (l k : Fin 4) :
      overlapRelativeSecondRow H' (A₀ i) (A₀ j) (J₀ i) (J₀ j) l k x =
        s^2 • overlapRelativeSecondRow H (A i) b (J i) K l k (back i x) := by
    calc
      _ = overlapRelativeSecondRow (H ∘ back i) (A₀ i) (fun k x => s • b k (back i x))
          (J₀ i) (fun l k x => s^2 • K l k (back i x)) l k x := by
        simp only [overlapRelativeSecondRow, overlapRelativeRow, Function.comp_apply,
          hRead x hx, hAR, hJR]
      _ = _ := by
        change overlapRelativeSecondRow (H ∘ back i) (fun k y => s • A i k (back i y))
          (fun k y => s • b k (back i y)) (fun l k y => s^2 • J i l k (back i y))
          (fun l k y => s^2 • K l k (back i y)) l k x =
          s^2 • overlapRelativeSecondRow H (A i) b (J i) K l k (back i x)
        rw [hAffine]
        exact hScaledSecond l k x
  have hJet :=
    the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet W H (A i) b (J i) K hRows
  have hPulled := the_actual_orbit_overlap_weak_jets_return_to_their_identical_base_gauge
    ν I O c r i j h H (overlapRelativeRow H (A i) b)
      (overlapRelativeSecondRow H (A i) b (J i) K) hr hRead hJet
  have hMem : ∀ᵐ x ∂(volume.restrict (V i ∩ V j)), x ∈ V i ∩ V j :=
    ae_restrict_mem hOpen.measurableSet
  refine ⟨?_, hFirst, hSecond⟩
  change MatrixOverlapJet (V i ∩ V j) H' (overlapRelativeRow H' (A₀ i) (A₀ j))
    (overlapRelativeSecondRow H' (A₀ i) (A₀ j) (J₀ i) (J₀ j))
  exact matrix_overlap_jet_congr EventuallyEq.rfl
    (fun k => hMem.mono fun x hx => (hFirst x hx k).symm)
    (fun l k => hMem.mono fun x hx => (hSecond x hx l k).symm) hPulled


end KnotHolonomy.ProofExecution20261113.OriginalOrbitOverlapWeakJetsReturnToTheirActualBaseGauge
