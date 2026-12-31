import KnotHolonomy.ProofExecution20261113.OriginalCriticalUnitBallJetsHaveTheirActualWeakLimits
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakJetsKeepTheirActualLinearReads
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalDifferentPhysicalJetRowsShareTheirActualWeakLimit

universe u v w

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ L3 Jet weak weakJet)
open OriginalCriticalUnitBallJetsHaveTheirActualWeakLimits (L2)
open OriginalUnitBallWeakJetsKeepTheirActualLinearReads (mapL3)

abbrev HilbertCoordinates (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ U))

def ExpectedActualReadOfFiniteDimensionalPhysicalRows : Prop :=
  ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U],
    ∃ e : U ≃L[ℝ] HilbertCoordinates U,
      (∀ f : L3 U, (fun x : E4 => mapL3 (e : U →L[ℝ] HilbertCoordinates U) f x) =ᵐ[μ] fun x => e (f x)) ∧
      (∀ f : L3 (HilbertCoordinates U),
        mapL3 (e : U →L[ℝ] HilbertCoordinates U)
          (mapL3 (e.symm : HilbertCoordinates U →L[ℝ] U) f) = f) ∧
      ∀ f : L3 U, mapL3 (e.symm : HilbertCoordinates U →L[ℝ] U)
        (mapL3 (e : U →L[ℝ] HilbertCoordinates U) f) = f

def ExpectedActualDifferentPhysicalCoordinatesHaveOneWeakFilter : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    ∃ (e : U ≃L[ℝ] HilbertCoordinates U) (f : V ≃L[ℝ] HilbertCoordinates V)
      (J : L3 (HilbertCoordinates U) →L[ℝ] L2 (HilbertCoordinates U))
      (K : L3 (HilbertCoordinates V) →L[ℝ] L2 (HilbertCoordinates V)) (C : ℝ),
      0 < C ∧
      (∀ z : L3 (HilbertCoordinates U), (fun x : E4 => J z x) =ᵐ[μ] fun x => z x) ∧
      (∀ z : L3 (HilbertCoordinates V), (fun x : E4 => K z x) =ᵐ[μ] fun x => z x) ∧
      ∀ (ι κ : Type w) [Fintype ι] [Fintype κ]
        (a : ℕ → ι → L3 U) (b : ℕ → κ → L3 V) (M : ℝ),
        0 ≤ M → (∀ n i, ‖a n i‖ ≤ M) → (∀ n i, ‖b n i‖ ≤ M) →
        ∃ (l : Filter ℕ) (a₀ : ι → L3 U) (b₀ : κ → L3 V),
          l.NeBot ∧ l ≤ atTop ∧
          (∀ i, ‖a₀ i‖ ≤ C * M) ∧ (∀ i, ‖b₀ i‖ ≤ C * M) ∧
          (∀ i (ψ : L2 (HilbertCoordinates U)),
            Tendsto (fun n => inner ℝ ψ (J (mapL3 (e : U →L[ℝ] HilbertCoordinates U) (a n i)))) l
              (𝓝 (inner ℝ ψ (J (mapL3 (e : U →L[ℝ] HilbertCoordinates U) (a₀ i)))))) ∧
          ∀ i (ψ : L2 (HilbertCoordinates V)),
            Tendsto (fun n => inner ℝ ψ (K (mapL3 (f : V →L[ℝ] HilbertCoordinates V) (b n i)))) l
              (𝓝 (inner ℝ ψ (K (mapL3 (f : V →L[ℝ] HilbertCoordinates V) (b₀ i)))))

def ExpectedActualPhysicalFirstAndSecondGraphsKeepOneWeakLimit : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    ∃ (e : U ≃L[ℝ] HilbertCoordinates U) (f : V ≃L[ℝ] HilbertCoordinates V)
      (J : L3 (HilbertCoordinates U) →L[ℝ] L2 (HilbertCoordinates U))
      (K : L3 (HilbertCoordinates V) →L[ℝ] L2 (HilbertCoordinates V)) (C : ℝ),
      0 < C ∧
      (∀ z : L3 (HilbertCoordinates U), (fun x : E4 => J z x) =ᵐ[μ] fun x => z x) ∧
      (∀ z : L3 (HilbertCoordinates V), (fun x : E4 => K z x) =ᵐ[μ] fun x => z x) ∧
      ∀ (a : ℕ → Fin 4 → L3 U) (A : Fin 4 → L3 U)
        (j : ℕ → Fin 4 → Fin 4 → L3 U) (G : ℕ → Jet V)
        (F : L3 V) (P : Fin 4 → L3 V) (M : ℝ),
        (∀ n i k, weak (a n i) (j n i k) k) → (∀ n, weakJet (G n)) →
        (∀ i, Tendsto (fun n => a n i) atTop (𝓝 (A i))) →
        Tendsto (fun n => (G n).1) atTop (𝓝 F) →
        (∀ i, Tendsto (fun n => (G n).2.1 i) atTop (𝓝 (P i))) →
        0 ≤ M → (∀ n i k, ‖j n i k‖ ≤ M) → (∀ n i k, ‖(G n).2.2 i k‖ ≤ M) →
        ∃ (l : Filter ℕ) (B : Fin 4 → Fin 4 → L3 U) (Q : Fin 4 → Fin 4 → L3 V),
          l.NeBot ∧ l ≤ atTop ∧ (∀ i k, weak (A i) (B i k) k) ∧ weakJet (F, P, Q) ∧
          (∀ i k, ‖B i k‖ ≤ C * M) ∧ (∀ i k, ‖Q i k‖ ≤ C * M) ∧
          (∀ i k (ψ : L2 (HilbertCoordinates U)),
            Tendsto (fun n => inner ℝ ψ (J (mapL3 (e : U →L[ℝ] HilbertCoordinates U) (j n i k)))) l
              (𝓝 (inner ℝ ψ (J (mapL3 (e : U →L[ℝ] HilbertCoordinates U) (B i k)))))) ∧
          ∀ i k (ψ : L2 (HilbertCoordinates V)),
            Tendsto (fun n => inner ℝ ψ (K (mapL3 (f : V →L[ℝ] HilbertCoordinates V) ((G n).2.2 i k)))) l
              (𝓝 (inner ℝ ψ (K (mapL3 (f : V →L[ℝ] HilbertCoordinates V) (Q i k)))))


open OriginalCriticalUnitBallJetsHaveTheirActualWeakLimits
  (the_same_critical_carrier_has_its_actual_l2_read
    the_same_actual_critical_coordinates_have_one_common_weak_limit
    the_same_actual_strong_values_keep_their_common_weak_derivative)
open OriginalUnitBallWeakJetsKeepTheirActualLinearReads
  (the_same_actual_linear_read_preserves_the_weak_rows)
open private mapL3_read from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakJetsKeepTheirActualLinearReads

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private def coordinates (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] : U ≃L[ℝ] HilbertCoordinates U :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

private theorem mapL3_cancel {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X →L[ℝ] Y) (p : Y →L[ℝ] X) (h : ∀ x, p (e x) = x) (z : L3 X) :
    mapL3 p (mapL3 e z) = z := by
  apply Lp.ext
  filter_upwards [mapL3_read p (mapL3 e z), mapL3_read e z] with x hx hy
  exact (hx.trans (congrArg p hy)).trans (h (z x))

theorem the_same_actual_finite_dimensional_physical_rows_have_their_coordinate_reads :
    ExpectedActualReadOfFiniteDimensionalPhysicalRows.{u} := by
  intro U _ _ _
  let e : U ≃L[ℝ] HilbertCoordinates U := coordinates U
  let forward : U →L[ℝ] HilbertCoordinates U := e.toContinuousLinearMap
  let backward : HilbertCoordinates U →L[ℝ] U := e.symm.toContinuousLinearMap
  refine ⟨e, ?_, ?_, ?_⟩
  · intro z
    exact mapL3_read forward z
  · intro z
    exact mapL3_cancel backward forward (fun y => e.apply_symm_apply y) z
  · intro z
    exact mapL3_cancel forward backward (fun y => e.symm_apply_apply y) z

private def leftInclusion (H : Type u) (I : Type v)
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup I] [NormedSpace ℝ I] :
    H →L[ℝ] WithLp 2 (H × I) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H I).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ H I)

private def rightInclusion (H : Type u) (I : Type v)
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup I] [NormedSpace ℝ I] :
    I →L[ℝ] WithLp 2 (H × I) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H I).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ H I)

private theorem pairing_of_projected_read
    {H : Type u} {W : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : H →L[ℝ] W) (p : W →L[ℝ] H)
    (hPair : ∀ (y : H) (z : W), inner ℝ (e y) z = inner ℝ y (p z))
    (Jw : L3 W →L[ℝ] L2 W) (Jh : L3 H →L[ℝ] L2 H)
    (hw : ∀ f : L3 W, (fun x : E4 => Jw f x) =ᵐ[μ] fun x => f x)
    (hh : ∀ f : L3 H, (fun x : E4 => Jh f x) =ᵐ[μ] fun x => f x)
    (ψ : L2 H) (z : L3 W) :
    inner ℝ (e.compLpL 2 μ ψ) (Jw z) = inner ℝ ψ (Jh (mapL3 p z)) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e.coeFn_compLpL ψ, hw z, hh (mapL3 p z), mapL3_read p z] with x he hz hj hp
  change inner ℝ (e.compLpL 2 μ ψ x) (Jw z x) = inner ℝ (ψ x) (Jh (mapL3 p z) x)
  rw [he, hz, hj, hp]
  exact hPair (ψ x) (z x)

private theorem weak_read_projects
    {H : Type u} {W : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : H →L[ℝ] W) (p : W →L[ℝ] H)
    (hPair : ∀ (y : H) (z : W), inner ℝ (e y) z = inner ℝ y (p z))
    (Jw : L3 W →L[ℝ] L2 W) (Jh : L3 H →L[ℝ] L2 H)
    (hw : ∀ f : L3 W, (fun x : E4 => Jw f x) =ᵐ[μ] fun x => f x)
    (hh : ∀ f : L3 H, (fun x : E4 => Jh f x) =ᵐ[μ] fun x => f x)
    (l : Filter ℕ) (z : ℕ → L3 W) (z₀ : L3 W)
    (hWeak : ∀ ψ : L2 W, Tendsto (fun n => inner ℝ ψ (Jw (z n))) l (𝓝 (inner ℝ ψ (Jw z₀))))
    (ψ : L2 H) :
    Tendsto (fun n => inner ℝ ψ (Jh (mapL3 p (z n)))) l (𝓝 (inner ℝ ψ (Jh (mapL3 p z₀)))) := by
  simpa only [pairing_of_projected_read e p hPair Jw Jh hw hh ψ] using hWeak (e.compLpL 2 μ ψ)

theorem the_same_actual_different_physical_coordinates_have_one_weak_filter :
    ExpectedActualDifferentPhysicalCoordinatesHaveOneWeakFilter.{u,v,w} := by
  intro U _ _ _ V _ _ _
  let e := coordinates U
  let f := coordinates V
  let H := HilbertCoordinates U
  let I := HilbertCoordinates V
  let W := WithLp 2 (H × I)
  let inH : H →L[ℝ] W := leftInclusion H I
  let inI : I →L[ℝ] W := rightInclusion H I
  let outH : W →L[ℝ] H := WithLp.fstL 2 ℝ H I
  let outI : W →L[ℝ] I := WithLp.sndL 2 ℝ H I
  obtain ⟨J, _, _, _, hJ⟩ := the_same_critical_carrier_has_its_actual_l2_read H
  obtain ⟨K, _, _, _, hK⟩ := the_same_critical_carrier_has_its_actual_l2_read I
  let putU : L3 U →L[ℝ] L3 W := (mapL3 inH).comp (mapL3 e.toContinuousLinearMap)
  let putV : L3 V →L[ℝ] L3 W := (mapL3 inI).comp (mapL3 f.toContinuousLinearMap)
  let takeU : L3 W →L[ℝ] L3 U := (mapL3 e.symm.toContinuousLinearMap).comp (mapL3 outH)
  let takeV : L3 W →L[ℝ] L3 V := (mapL3 f.symm.toContinuousLinearMap).comp (mapL3 outI)
  let S := max ‖putU‖ ‖putV‖
  let R := max ‖takeU‖ ‖takeV‖
  let C := R * S + 1
  have hS : 0 ≤ S := (norm_nonneg putU).trans (le_max_left _ _)
  have hR : 0 ≤ R := (norm_nonneg takeU).trans (le_max_left _ _)
  have hC : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg hR hS) zero_lt_one
  refine ⟨e, f, J, K, C, hC, hJ, hK, ?_⟩
  intro ι κ _ _ a b M hM ha hb
  let samples (n : ℕ) : ι ⊕ κ → L3 W :=
    Sum.elim (fun i => putU (a n i)) (fun i => putV (b n i))
  have hSamples : ∀ n i, ‖samples n i‖ ≤ S * M := by
    intro n i
    cases i with
    | inl i =>
      exact (putU.le_of_opNorm_le (le_max_left _ _) _).trans (mul_le_mul_of_nonneg_left (ha n i) hS)
    | inr i =>
      exact (putV.le_of_opNorm_le (le_max_right _ _) _).trans (mul_le_mul_of_nonneg_left (hb n i) hS)
  obtain ⟨l, Jw, z, hl, hTop, hJw, hZ, hWeak⟩ :=
    the_same_actual_critical_coordinates_have_one_common_weak_limit W (ι ⊕ κ) samples
      (S * M) (mul_nonneg hS hM) hSamples
  let a₀ : ι → L3 U := fun i => takeU (z (Sum.inl i))
  let b₀ : κ → L3 V := fun i => takeV (z (Sum.inr i))
  have hBudget : R * (S * M) ≤ C * M := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM
  have hLeft : ∀ (ψ : H) (v : W), inner ℝ (inH ψ) v = inner ℝ ψ (outH v) := by
    intro ψ v
    rw [WithLp.prod_inner_apply]
    change inner ℝ ψ (outH v) + inner ℝ (0 : I) (outI v) = _
    simp only [inner_zero_left, add_zero]
  have hRight : ∀ (ψ : I) (v : W), inner ℝ (inI ψ) v = inner ℝ ψ (outI v) := by
    intro ψ v
    rw [WithLp.prod_inner_apply]
    change inner ℝ (0 : H) (outH v) + inner ℝ ψ (outI v) = _
    simp only [inner_zero_left, zero_add]
  refine ⟨l, a₀, b₀, hl, hTop, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ((takeU.le_of_opNorm_le (le_max_left _ _) _).trans
      (mul_le_mul_of_nonneg_left (hZ (Sum.inl i)) hR)).trans hBudget
  · intro i
    exact ((takeV.le_of_opNorm_le (le_max_right _ _) _).trans
      (mul_le_mul_of_nonneg_left (hZ (Sum.inr i)) hR)).trans hBudget
  · intro i ψ
    have hConv := weak_read_projects inH outH hLeft Jw J hJw hJ l
      (fun n => samples n (Sum.inl i)) (z (Sum.inl i)) (hWeak (Sum.inl i)) ψ
    have hIn (n : ℕ) : mapL3 outH (samples n (Sum.inl i)) = mapL3 e.toContinuousLinearMap (a n i) :=
      mapL3_cancel inH outH (fun _ => rfl) _
    have hOut : mapL3 e.toContinuousLinearMap (a₀ i) = mapL3 outH (z (Sum.inl i)) :=
      mapL3_cancel e.symm.toContinuousLinearMap e.toContinuousLinearMap e.apply_symm_apply _
    simpa only [hIn, ← hOut] using hConv
  · intro i ψ
    have hConv := weak_read_projects inI outI hRight Jw K hJw hK l
      (fun n => samples n (Sum.inr i)) (z (Sum.inr i)) (hWeak (Sum.inr i)) ψ
    have hIn (n : ℕ) : mapL3 outI (samples n (Sum.inr i)) = mapL3 f.toContinuousLinearMap (b n i) :=
      mapL3_cancel inI outI (fun _ => rfl) _
    have hOut : mapL3 f.toContinuousLinearMap (b₀ i) = mapL3 outI (z (Sum.inr i)) :=
      mapL3_cancel f.symm.toContinuousLinearMap f.toContinuousLinearMap f.apply_symm_apply _
    simpa only [hIn, ← hOut] using hConv

private theorem original_weak_row_from_coordinate_limit
    {U : Type u} {H : Type v}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : U ≃L[ℝ] H) (J : L3 H →L[ℝ] L2 H)
    (hRead : ∀ z : L3 H, (fun x : E4 => J z x) =ᵐ[μ] fun x => z x)
    (l : Filter ℕ) (hl : l.NeBot) (u d : ℕ → L3 U) (a b : L3 U) (i : Fin 4)
    (hRows : ∀ n, weak (u n) (d n) i) (hStrong : Tendsto u l (𝓝 a))
    (hWeak : ∀ ψ : L2 H,
      Tendsto (fun n => inner ℝ ψ (J (mapL3 (e : U →L[ℝ] H) (d n)))) l
        (𝓝 (inner ℝ ψ (J (mapL3 (e : U →L[ℝ] H) b))))) : weak a b i := by
  have hForward := (the_same_actual_linear_read_preserves_the_weak_rows U H e.toContinuousLinearMap).2.1
  have hBackward := (the_same_actual_linear_read_preserves_the_weak_rows H U e.symm.toContinuousLinearMap).2.1
  have hCoord := the_same_actual_strong_values_keep_their_common_weak_derivative H l J
    (fun n => mapL3 e.toContinuousLinearMap (u n)) (fun n => mapL3 e.toContinuousLinearMap (d n)) (mapL3 e.toContinuousLinearMap a) (mapL3 e.toContinuousLinearMap b) i
    hl hRead (fun n => hForward _ _ i (hRows n))
    (((mapL3 (e : U →L[ℝ] H)).continuous.tendsto a).comp hStrong) hWeak
  have hBack := hBackward _ _ i hCoord
  rw [mapL3_cancel e.toContinuousLinearMap e.symm.toContinuousLinearMap e.symm_apply_apply a, mapL3_cancel e.toContinuousLinearMap e.symm.toContinuousLinearMap e.symm_apply_apply b] at hBack
  exact hBack

theorem the_same_actual_physical_first_and_second_graphs_keep_one_weak_limit :
    ExpectedActualPhysicalFirstAndSecondGraphsKeepOneWeakLimit.{u,v} := by
  intro U _ _ _ V _ _ _
  let _ : CompleteSpace U := FiniteDimensional.complete ℝ U
  let _ : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨e, f, J, K, C, hC, hJ, hK, hExtract⟩ :=
    the_same_actual_different_physical_coordinates_have_one_weak_filter.{u,v,0} U V
  refine ⟨e, f, J, K, C, hC, hJ, hK, ?_⟩
  intro a A j G F P M hRows hGraph hA hF hP hM hNormJ hNormG
  obtain ⟨l, b, q, hl, hTop, hBnorm, hQnorm, hBweak, hQweak⟩ :=
    hExtract (Fin 4 × Fin 4) (Fin 4 × Fin 4)
      (fun n ij => j n ij.1 ij.2) (fun n ij => (G n).2.2 ij.1 ij.2) M hM
      (fun n ij => hNormJ n ij.1 ij.2) (fun n ij => hNormG n ij.1 ij.2)
  let B (i k : Fin 4) : L3 U := b (i, k)
  let Q (i k : Fin 4) : L3 V := q (i, k)
  have hB (i k : Fin 4) : weak (A i) (B i k) k :=
    original_weak_row_from_coordinate_limit e J hJ l hl _ _ _ _ k
      (fun n => hRows n i k) ((hA i).mono_left hTop) (hBweak (i,k))
  have hStrongP (i : Fin 4) (ψ : L2 (HilbertCoordinates V)) :
      Tendsto (fun n => inner ℝ ψ (K (mapL3 (f : V →L[ℝ] HilbertCoordinates V) ((G n).2.1 i)))) l
        (𝓝 (inner ℝ ψ (K (mapL3 (f : V →L[ℝ] HilbertCoordinates V) (P i))))) :=
    ((innerSL ℝ ψ).continuous.tendsto _).comp
      ((K.continuous.tendsto _).comp
        (((mapL3 (f : V →L[ℝ] HilbertCoordinates V)).continuous.tendsto (P i)).comp
          ((hP i).mono_left hTop)))
  have hQ : weakJet (F, P, Q) := by
    refine ⟨?_, ?_⟩
    · intro i
      exact original_weak_row_from_coordinate_limit f K hK l hl _ _ _ _ i
        (fun n => (hGraph n).1 i) (hF.mono_left hTop) (hStrongP i)
    · intro i k
      exact original_weak_row_from_coordinate_limit f K hK l hl _ _ _ _ k
        (fun n => (hGraph n).2 i k) ((hP i).mono_left hTop) (hQweak (i,k))
  exact ⟨l, B, Q, hl, hTop, hB, hQ, fun i k => hBnorm (i,k), fun i k => hQnorm (i,k),
    fun i k => hBweak (i,k), fun i k => hQweak (i,k)⟩

#print axioms the_same_actual_finite_dimensional_physical_rows_have_their_coordinate_reads
#print axioms the_same_actual_different_physical_coordinates_have_one_weak_filter
#print axioms the_same_actual_physical_first_and_second_graphs_keep_one_weak_limit

end KnotHolonomy.ProofExecution20261113.OriginalDifferentPhysicalJetRowsShareTheirActualWeakLimit
