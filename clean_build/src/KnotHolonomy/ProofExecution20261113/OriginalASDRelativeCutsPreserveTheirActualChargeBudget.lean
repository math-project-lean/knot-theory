import KnotHolonomy.ProofExecution20261113.OriginalASDRoundBubblesBoundTheirActualProtectedExtraction
import KnotHolonomy.ProofExecution20261113.OriginalClutchFrameChangesPreserveItsIntegralDegreeAndWinding

noncomputable section

open Set Function Filter Manifold Bundle MeasureTheory
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.Topology.CircleFundamentalGroup unitInterval
open scoped BigOperators ENNReal Manifold Matrix _root_.Topology
open scoped Matrix.Norms.Elementwise unitInterval

set_option autoImplicit false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeCutsPreserveTheirActualChargeBudget

private theorem sum_filter_eq_sum {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (g : A → B) (w : A → ℝ) :
    (∑ p : B, ∑ a ∈ Finset.univ.filter (fun a => g a = p), w a) = ∑ a : A, w a := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

private theorem relative_cut_int_sum_cancel
    {ι : Type*} [Fintype ι] {nParts nFaces : ℕ}
    (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
    (T : Fin nFaces → ℝ) (q : ι → ℤ) (qb qr : Fin nParts → ℤ)
    (hStokes : ∀ p : Fin nParts,
      (qb p : ℝ) - (qr p : ℝ) =
        (∑ b ∈ Finset.univ.filter (fun b => part b = p), (q b : ℝ)) +
        (∑ f ∈ Finset.univ.filter (fun f => left f = p), T f) -
        (∑ f ∈ Finset.univ.filter (fun f => right f = p), T f)) :
    (∑ p : Fin nParts, qb p) - (∑ p : Fin nParts, qr p) = ∑ i : ι, q i := by
  have hReal :
      (((∑ p : Fin nParts, qb p) - (∑ p : Fin nParts, qr p) : ℤ) : ℝ) =
        ((∑ i : ι, q i : ℤ) : ℝ) := by
    calc
      (((∑ p : Fin nParts, qb p) - (∑ p : Fin nParts, qr p) : ℤ) : ℝ)
          = ∑ p : Fin nParts, ((qb p : ℝ) - (qr p : ℝ)) := by
            push_cast
            rw [Finset.sum_sub_distrib]
      _ = ∑ p : Fin nParts,
            ((∑ b ∈ Finset.univ.filter (fun b => part b = p), (q b : ℝ)) +
             (∑ f ∈ Finset.univ.filter (fun f => left f = p), T f) -
             (∑ f ∈ Finset.univ.filter (fun f => right f = p), T f)) :=
            Finset.sum_congr rfl fun p _ => hStokes p
      _ = (∑ p : Fin nParts, ∑ b ∈ Finset.univ.filter (fun b => part b = p), (q b : ℝ)) +
          (∑ p : Fin nParts, ∑ f ∈ Finset.univ.filter (fun f => left f = p), T f) -
          (∑ p : Fin nParts, ∑ f ∈ Finset.univ.filter (fun f => right f = p), T f) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ b : ι, (q b : ℝ)) + (∑ f : Fin nFaces, T f) - (∑ f : Fin nFaces, T f) := by
            rw [sum_filter_eq_sum part (fun b => (q b : ℝ)),
              sum_filter_eq_sum left T, sum_filter_eq_sum right T]
      _ = ∑ b : ι, (q b : ℝ) := add_sub_cancel_right _ _
      _ = ((∑ i : ι, q i : ℤ) : ℝ) := by push_cast; rfl
  exact Int.cast_injective hReal

private theorem bubble_charge_loss_lower_bound
    {axis : Bool} {k m : ℤ}
    (hCharge : if axis then 0 ≤ k ∧ 0 ≤ k + m ∧ (k ≠ 0 ∨ m ≠ 0) else 1 ≤ k ∧ m = 0) :
    (if axis = true then (4 : ℤ) else 8) ≤ 8 * k + 4 * m := by
  cases axis
  · simp only [Bool.false_eq_true, ↓reduceIte] at hCharge ⊢
    omega
  · simp only [↓reduceIte] at hCharge ⊢
    omega

theorem the_same_original_relative_cuts_have_their_actual_charge_and_index_budget.{u, v} :
∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι],
    ∀ (μ : ℕ → Measure Ω) (ν ell : ℕ) (E : ℝ), 0 < ν → 0 ≤ E →
    (∀ j, μ j Set.univ ≤ ENNReal.ofReal E) →
    ∀ (e : ι → ℝ) (axis : ι → Bool) (k m : ι → ℤ),
      (∀ i, (if axis i then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ e i) →
      (∀ cuts : Finset ι, ∃ (j : ℕ) (K : ι → Set Ω),
        (∀ i ∈ cuts, MeasurableSet (K i) ∧ ENNReal.ofReal (e i / 2) ≤ μ j (K i)) ∧
        (∀ i ∈ cuts, ∀ i' ∈ cuts, i ≠ i' → Disjoint (K i) (K i'))) →
      (∀ i, if axis i then 0 ≤ k i ∧ 0 ≤ k i + m i ∧ (k i ≠ 0 ∨ m i ≠ 0)
        else 1 ≤ k i ∧ m i = 0) →
      let ω : ℝ := (ell : ℝ) / (ν : ℝ)
      (∀ i, e i = 4 * Real.pi ^ 2 * ((k i : ℝ) + 2 * ω * (m i : ℝ))) →
      ∀ (nParts nFaces : ℕ)
        (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
        (T₃ T₁ : Fin nFaces → ℝ)
        (kb kr mb mr : Fin nParts → ℤ),
        (∀ f, left f ≠ right f) →
        (∀ p : Fin nParts,
          (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) →
        (∀ p : Fin nParts,
          (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f)) →
        let Δk : ℤ := (∑ p : Fin nParts, kb p) - (∑ p : Fin nParts, kr p)
        let Δm : ℤ := (∑ p : Fin nParts, mb p) - (∑ p : Fin nParts, mr p)
        let Δκ := (Δk : ℝ) + 2 * ω * (Δm : ℝ)
        let Δμ : ℤ := 2 * Δm
        let loss := 8 * Δκ + 2 * (1 - 4 * ω) * (Δμ : ℝ)
        let aCount := (Finset.univ.filter (fun i : ι => axis i = true)).card
        let oCount := (Finset.univ.filter (fun i : ι => axis i = false)).card
        Δk = (∑ i : ι, k i) ∧
        Δm = (∑ i ∈ Finset.univ.filter (fun i : ι => axis i = true), m i) ∧
        (∑ i : ι, e i) = 4 * Real.pi ^ 2 * Δκ ∧
        loss = (8 * Δk + 4 * Δm : ℤ) ∧
        aCount + oCount = Fintype.card ι ∧
        4 * (aCount : ℝ) + 8 * (oCount : ℝ) ≤ loss ∧
        4 * (Fintype.card ι : ℝ) ≤ loss ∧
        ((Fintype.card ι : ℝ) ≤ 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ))) ∧
        (loss < 4 → IsEmpty ι) ∧
        (∃ (j : ℕ) (K : ι → Set Ω),
          (∀ i : ι, MeasurableSet (K i) ∧ ENNReal.ofReal (e i / 2) ≤ μ j (K i)) ∧
          (∀ i i' : ι, i ≠ i' → Disjoint (K i) (K i')) ∧
          (∑ i : ι, e i / 2) ≤ E) ∧
        ∀ (iBefore iResidual : ℤ), ((iBefore - iResidual : ℤ) : ℝ) = loss →
          (4 * (aCount : ℤ) + 8 * (oCount : ℤ) ≤ iBefore - iResidual) ∧
          (iBefore - iResidual < 4 → IsEmpty ι) := by
  intro Ω ι _ _ _ μ ν ell E hν hE hMass e axis k m hFloor hProt hCharge ω hEnergyEq
    nParts nFaces left right part T₃ T₁ kb kr mb mr _hLeftNeRight hStokesK hStokesM
    Δk Δm Δκ Δμ loss aCount oCount
  have hΔk : Δk = ∑ i : ι, k i :=
    relative_cut_int_sum_cancel left right part T₃ k kb kr hStokesK
  have hΔm_all : Δm = ∑ i : ι, m i :=
    relative_cut_int_sum_cancel left right part T₁ m mb mr hStokesM
  have hFilterFalse :
      Finset.univ.filter (fun i : ι => axis i = false) =
        Finset.univ.filter (fun i : ι => ¬(axis i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.eq_false_iff]
  have hΔm_axis : Δm = ∑ i ∈ Finset.univ.filter (fun i : ι => axis i = true), m i := by
    rw [hΔm_all]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
      (fun i : ι => axis i = true) m
    have hOffZero : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬(axis i = true)), m i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hax : axis i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
      have hci := hCharge i
      simp only [hax, Bool.false_eq_true, ↓reduceIte] at hci
      exact hci.2
    linarith
  have hEnergySum : (∑ i : ι, e i) = 4 * Real.pi ^ 2 * Δκ := by
    calc
      (∑ i : ι, e i)
          = ∑ i : ι, 4 * Real.pi ^ 2 * ((k i : ℝ) + 2 * ω * (m i : ℝ)) :=
            Finset.sum_congr rfl fun i _ => hEnergyEq i
      _ = 4 * Real.pi ^ 2 * ∑ i : ι, ((k i : ℝ) + 2 * ω * (m i : ℝ)) := by
            rw [← Finset.mul_sum]
      _ = 4 * Real.pi ^ 2 * ((∑ i : ι, (k i : ℝ)) + 2 * ω * (∑ i : ι, (m i : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * Real.pi ^ 2 * Δκ := by
            dsimp only [Δκ]
            rw [hΔk, hΔm_all]
            push_cast
            rfl
  have hLossEq : loss = ((8 * Δk + 4 * Δm : ℤ) : ℝ) := by
    dsimp only [loss, Δκ, Δμ]
    push_cast
    ring
  have hCountSum : aCount + oCount = Fintype.card ι := by
    dsimp only [aCount, oCount]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
      (fun i : ι => axis i = true) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsplit
    rw [hFilterFalse]
    exact hsplit
  have hLossInt : 4 * (aCount : ℤ) + 8 * (oCount : ℤ) ≤ 8 * Δk + 4 * Δm := by
    have hPoint (i : ι) : (if axis i = true then (4 : ℤ) else 8) ≤ 8 * k i + 4 * m i :=
      bubble_charge_loss_lower_bound (hCharge i)
    have hSumLe :
        (∑ i : ι, if axis i = true then (4 : ℤ) else 8) ≤ ∑ i : ι, (8 * k i + 4 * m i) :=
      Finset.sum_le_sum fun i _ => hPoint i
    have hLhs : (∑ i : ι, if axis i = true then (4 : ℤ) else 8) =
        4 * (aCount : ℤ) + 8 * (oCount : ℤ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
        (fun i : ι => axis i = true) (fun i => if axis i = true then (4 : ℤ) else 8)
      rw [← hsplit]
      have hA :
          (∑ i ∈ Finset.univ.filter (fun i : ι => axis i = true),
            if axis i = true then (4 : ℤ) else 8) = 4 * (aCount : ℤ) := by
        calc
          (∑ i ∈ Finset.univ.filter (fun i : ι => axis i = true),
              if axis i = true then (4 : ℤ) else 8)
              = ∑ _i ∈ Finset.univ.filter (fun i : ι => axis i = true), (4 : ℤ) :=
                Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
          _ = (aCount : ℤ) * 4 := by
                dsimp only [aCount]
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = 4 * (aCount : ℤ) := mul_comm _ _
      have hO :
          (∑ i ∈ Finset.univ.filter (fun i : ι => ¬(axis i = true)),
            if axis i = true then (4 : ℤ) else 8) = 8 * (oCount : ℤ) := by
        calc
          (∑ i ∈ Finset.univ.filter (fun i : ι => ¬(axis i = true)),
              if axis i = true then (4 : ℤ) else 8)
              = ∑ _i ∈ Finset.univ.filter (fun i : ι => ¬(axis i = true)), (8 : ℤ) :=
                Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
          _ = (oCount : ℤ) * 8 := by
                dsimp only [oCount]
                rw [hFilterFalse, Finset.sum_const, nsmul_eq_mul]
          _ = 8 * (oCount : ℤ) := mul_comm _ _
      rw [hA, hO]
    have hRhs : (∑ i : ι, (8 * k i + 4 * m i)) = 8 * Δk + 4 * Δm := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hΔk, hΔm_all]
    linarith
  have hLossLower : 4 * (aCount : ℝ) + 8 * (oCount : ℝ) ≤ loss := by
    rw [hLossEq]
    exact_mod_cast hLossInt
  have hCardLower : 4 * (Fintype.card ι : ℝ) ≤ loss := by
    have hCountReal : (aCount : ℝ) + (oCount : ℝ) = (Fintype.card ι : ℝ) := by
      exact_mod_cast hCountSum
    have hONonneg : (0 : ℝ) ≤ (oCount : ℝ) := Nat.cast_nonneg oCount
    linarith
  have hAGY125 :=
    OriginalASDRoundBubblesBoundTheirActualProtectedExtraction.the_same_protected_bubble_regions_bound_actual_extraction
      ι Ω μ ν E hν hE hMass e axis hFloor hProt
  have hCardUpper : (Fintype.card ι : ℝ) ≤ 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ)) := by
    simpa only [Nat.card_eq_fintype_card] using hAGY125.2.1
  have hEmptyOfLt4 : loss < 4 → IsEmpty ι := by
    intro hLt
    have hCardLt1 : (Fintype.card ι : ℝ) < 1 := by linarith
    have hCardZero : Fintype.card ι = 0 := by
      have hNatLt1 : Fintype.card ι < 1 := by exact_mod_cast hCardLt1
      omega
    exact Fintype.card_eq_zero_iff.mp hCardZero
  have hGlobalRegions :
      ∃ (j : ℕ) (K : ι → Set Ω),
        (∀ i : ι, MeasurableSet (K i) ∧ ENNReal.ofReal (e i / 2) ≤ μ j (K i)) ∧
        (∀ i i' : ι, i ≠ i' → Disjoint (K i) (K i')) ∧
        (∑ i : ι, e i / 2) ≤ E := by
    obtain ⟨j, K, hMK, hDisj, hSum⟩ := hAGY125.2.2 Finset.univ
    refine ⟨j, K, fun i => hMK i (Finset.mem_univ i),
      fun i i' hne => hDisj i (Finset.mem_univ i) i' (Finset.mem_univ i') hne, hSum⟩
  have hIndexBudget :
      ∀ (iBefore iResidual : ℤ), ((iBefore - iResidual : ℤ) : ℝ) = loss →
        (4 * (aCount : ℤ) + 8 * (oCount : ℤ) ≤ iBefore - iResidual) ∧
        (iBefore - iResidual < 4 → IsEmpty ι) := by
    intro iBefore iResidual hIdx
    have hIdxEq : iBefore - iResidual = 8 * Δk + 4 * Δm :=
      Int.cast_injective (hIdx.trans hLossEq)
    refine ⟨by omega, fun hLt => ?_⟩
    apply hEmptyOfLt4
    rw [← hIdx]
    exact_mod_cast hLt
  exact ⟨hΔk, hΔm_axis, hEnergySum, hLossEq, hCountSum, hLossLower, hCardLower,
    hCardUpper, hEmptyOfLt4, hGlobalRegions, hIndexBudget⟩

theorem the_same_original_paired_cut_frames_preserve_both_charge_reads :
let E4 := EuclideanSpace ℝ (Fin 4)
  let G := Matrix.specialUnitaryGroup (Fin 2) ℂ
  let S := ↥(Metric.sphere (0 : E4) 1)
  let Ball := ↥(Metric.closedBall (0 : E4) 1)
  let Disk := ↥(Metric.closedBall (0 : ℂ) 1)
  let readQ := fun g : G => (!₂[
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re,
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im,
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re,
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im] : E4)
  let R := S4StereographicMetric.reflection
  let jLine := fun x : Circle => (⟨(x : ℂ), by simp [Metric.mem_closedBall, dist_zero_right]⟩ : Disk)
  let b : Circle := -1
  let reflect := fun x : Circle => -x⁻¹
  let trace := fun (f : Circle → Circle) (t : unitInterval) =>
    f (b * Circle.exp ((2 * Real.pi) * (t : ℝ))) * (f b)⁻¹
  ∀ (nFaces : ℕ) (j₄ r₄ : ContinuousMap S Ball),
    (∀ x : S, (j₄ x : E4) = (x : E4)) →
    (∀ x : S, (r₄ x : E4) = R (x : E4)) →
    ∀ (c cNew : Fin nFaces → ContinuousMap S G)
      (inChange outChange : Fin nFaces → ContinuousMap Ball G)
      (z zNew : Fin nFaces → ContinuousMap Circle Circle)
      (inLine outLine : Fin nFaces → ContinuousMap Disk Circle),
      (∀ i x, cNew i x = (outChange i (r₄ x))⁻¹ * c i x * inChange i (j₄ x)) →
      (∀ i x, zNew i x = (outLine i (jLine (reflect x)))⁻¹ * z i x * inLine i (jLine x)) →
      ∃ (f fNew : Fin nFaces → ContinuousMap S S)
        (l lNew lRev : Fin nFaces → Path (1 : Circle) 1),
        (∀ i x, (f i x : E4) = readQ (c i x) ∧ (fNew i x : E4) = readQ (cNew i x)) ∧
        (∀ i, (f i).Homotopic (fNew i) ∧
          integralSingularHomologyMap 3 (f i) = integralSingularHomologyMap 3 (fNew i)) ∧
        (∀ i t, l i t = trace (z i) t ∧ lNew i t = trace (zNew i) t ∧
          lRev i t = trace (fun x : Circle => (z i (reflect x))⁻¹) t) ∧
        (∀ i, FundamentalGroup.fromPath ⟦l i⟧ = FundamentalGroup.fromPath ⟦lNew i⟧ ∧
          FundamentalGroup.fromPath ⟦l i⟧ = FundamentalGroup.fromPath ⟦lRev i⟧) ∧
        ∀ winding : FundamentalGroup Circle (1 : Circle) → ℤ, ∀ i,
          winding (FundamentalGroup.fromPath ⟦l i⟧) = winding (FundamentalGroup.fromPath ⟦lNew i⟧) ∧
          winding (FundamentalGroup.fromPath ⟦l i⟧) = winding (FundamentalGroup.fromPath ⟦lRev i⟧) := by
  intro E4 G S Ball Disk readQ R jLine b reflect trace
    nFaces j₄ r₄ hj₄ hr₄ c cNew inChange outChange z zNew inLine outLine hc hz
  have hBall :
      ∀ i : Fin nFaces, ∃ f fNew : ContinuousMap S S,
        (∀ x : S, (f x : E4) = readQ (c i x)) ∧
        (∀ x : S, (fNew x : E4) = readQ (cNew i x)) ∧
        f.Homotopic fNew ∧
        integralSingularHomologyMap 3 f = integralSingularHomologyMap 3 fNew := fun i =>
    OriginalClutchFrameChangesPreserveItsIntegralDegreeAndWinding.the_original_clutch_degree_is_invariant_under_its_two_four_ball_frame_changes
      j₄ r₄ hj₄ hr₄ (c i) (cNew i) (inChange i) (outChange i) (hc i)
  have hDisk :
      ∀ i : Fin nFaces, ∃ l lNew lRev : Path (1 : Circle) 1,
        (∀ t : unitInterval, l t = trace (z i) t ∧ lNew t = trace (zNew i) t ∧
          lRev t = trace (fun x : Circle => (z i (reflect x))⁻¹) t) ∧
        FundamentalGroup.fromPath ⟦l⟧ = FundamentalGroup.fromPath ⟦lNew⟧ ∧
        FundamentalGroup.fromPath ⟦l⟧ = FundamentalGroup.fromPath ⟦lRev⟧ := fun i =>
    OriginalClutchFrameChangesPreserveItsIntegralDegreeAndWinding.the_original_axis_clutch_winding_is_invariant_under_its_two_disk_frame_changes
      (z i) (zNew i) (inLine i) (outLine i) (hz i)
  choose f fNew hfRead hfNewRead hfHom hfDeg using hBall
  choose l lNew lRev hlTrace hlEqNew hlEqRev using hDisk
  refine ⟨f, fNew, l, lNew, lRev,
    fun i x => ⟨hfRead i x, hfNewRead i x⟩,
    fun i => ⟨hfHom i, hfDeg i⟩,
    fun i t => hlTrace i t,
    fun i => ⟨hlEqNew i, hlEqRev i⟩,
    fun winding i => ⟨congrArg winding (hlEqNew i), congrArg winding (hlEqRev i)⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeCutsPreserveTheirActualChargeBudget
