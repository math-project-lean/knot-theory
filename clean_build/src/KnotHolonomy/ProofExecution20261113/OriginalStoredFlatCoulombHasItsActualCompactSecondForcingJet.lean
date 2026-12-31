import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore

import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph

import KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactWeakEquation
import KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombForcingHasItsActualSecondWeakJet

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactSecondForcingJet

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (Gram flatPrincipal quadraticRead nativePairRead sameSDRead)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue nativeLimitOrderedJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (C4 firstWeakJet weakFirstOrder)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)


def ExpectedActualStoredFlatCoulombHasItsSameCompactSecondForcingJet : Prop :=
  ∀ {K U P O Kc W : Set E4} {m : ℕ} (basis : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (stage : ℕ → NativeCoulombStage X)
    (L : NativeCoulombLimit K m) (H : Fin 4 → Fin 4 → Fin 4 → E4 → V)
    (χ : E4 → ℝ) (c : Fin m)
    (coord : (Fin 2 × Fin 2) ≃ Fin 4) (M : Fin 4 → C4 →L[ℂ] C4),
    let A := nativeLimitValue basis L
    let J := nativeLimitOrderedJet basis L
    let Q := fun (r : Fin 4) x => -quadraticRead (1 : Gram) (fun i => A i x) r
    let DQ := fun (r k : Fin 4) x =>
      -Fin.cases 0 (sameSDRead (1 : Gram) (nativePairRead (fun i j =>
        bracket (J k i x) (A j x) + bracket (A i x) (J k j x)))) r
    let D₂Q := fun (r j k : Fin 4) x =>
      -Fin.cases 0 (sameSDRead (1 : Gram) (nativePairRead (fun i l =>
        bracket (H j k i x) (A l x) + bracket (J j i x) (J k l x) +
        bracket (J k i x) (J j l x) + bracket (A i x) (H j k l x)))) r
    let row := fun (a : Fin 4 → E4 → V) x =>
      (WithLp.toLp 2 (fun s : Fin 2 × Fin 2 => (colorRead basis c (a (coord s) x) : ℂ)) : C4)
    let a := row A
    let ja := fun j => row (J j)
    let ha := fun j k => row (H j k)
    let q := row Q
    let jq := fun j => row (fun r => DQ r j)
    let hq := fun j k => row (fun r => D₂Q r j k)
    let dχ : Fin 4 → E4 → ℝ := fun j => D χ j
    let ddχ : Fin 4 → Fin 4 → E4 → ℝ := fun i j => D (dχ i) j
    let dddχ : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ := fun i j k => D (ddχ i j) k
    let g₁ := fun j x =>
      (Complex.ofReal (dχ j x)) • q x + (χ x : ℂ) • jq j x +
        ∑ i : Fin 4, M i ((Complex.ofReal (ddχ i j x)) • a x + (Complex.ofReal (dχ i x)) • ja j x)
    let g₂ := fun j k x =>
      (Complex.ofReal (ddχ j k x)) • q x + (Complex.ofReal (dχ j x)) • jq k x +
        (Complex.ofReal (dχ k x)) • jq j x + (χ x : ℂ) • hq j k x +
        ∑ i : Fin 4, M i ((Complex.ofReal (dddχ i j k x)) • a x +
          (Complex.ofReal (ddχ i j x)) • ja k x + (Complex.ofReal (ddχ i k x)) • ja j x +
          (Complex.ofReal (dχ i x)) • ha j k x)
    IsCompact K → IsOpen U → U ⊆ K → U ⊆ Ball →
    IsOpen O → O ⊆ U → IsCompact Kc → Kc ⊆ O → IsOpen W → W ⊆ Kc →
    NativeCoulombLimitOf U P basis stage L →
    OriginalNativeAffineWeakRows O O A J →
    (∀ j, OriginalNativeAffineWeakRows O O (J j) (H j)) →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ W →
    ∀ j k, Function.support (g₂ j k) ⊆ tsupport χ ∧
      MemLp (g₂ j k) 2 volume ∧ firstWeakJet (g₁ j) (g₂ j k) k

set_option maxHeartbeats 12000000

open private ScalarRow pack smooth_D compact_D support_D cutoff_packed
  add_first_weak sum_first_weak const_op_first_weak from
  KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactWeakEquation
open private restrict_supported_native_test from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
open OriginalStoredFlatCoulombForcingHasItsActualSecondWeakJet
  (the_actual_stored_flat_coulomb_forcing_has_its_same_ordered_second_weak_jet)

private theorem restrict_native_rows {O W : Set E4} {A : Fin 4 → E4 → V}
    {J : Fin 4 → Fin 4 → E4 → V} (hO : MeasurableSet O) (hWO : W ⊆ O)
    (h : OriginalNativeAffineWeakRows O O A J) : OriginalNativeAffineWeakRows W W A J := by
  have hμ : (volume : Measure E4).restrict W ≤ volume.restrict O :=
    Measure.restrict_mono hWO le_rfl
  refine ⟨fun i => (h.1 i).mono_measure hμ, fun k i => (h.2.1 k i).mono_measure hμ, ?_⟩
  intro ψ hψ hψc hψW k i
  have hDψW : tsupport (D ψ k) ⊆ W := (support_D k).trans hψW
  change (∫ x in W, ψ x • J k i x) = -(∫ x in W, D ψ k x • A i x)
  rw [← restrict_supported_native_test hO hWO hψW (J k i),
    ← restrict_supported_native_test hO hWO hDψW (A i)]
  exact h.2.2 ψ hψ hψc (hψW.trans hWO) k i

private theorem color_native_row {W : Set E4} {A : Fin 4 → E4 → V}
    {J : Fin 4 → Fin 4 → E4 → V} (h : OriginalNativeAffineWeakRows W W A J)
    (T : V →L[ℝ] ℝ) (k i : Fin 4) :
    ScalarRow W (fun x => T (A i x)) (fun x => T (J k i x)) k := by
  intro ψ hψ hψc hψW
  let μ : Measure E4 := volume.restrict W
  let _ : ENNReal.HolderTriple 2 2 1 := ⟨by
    change (((2 : NNReal) : ℝ≥0∞)⁻¹ + ((2 : NNReal) : ℝ≥0∞)⁻¹) = ((1 : NNReal) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (2 : NNReal) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (1 : NNReal) ≠ 0)]
    norm_cast
    norm_num⟩
  have hTest : MemLp ψ 2 μ :=
    (hψ.continuous.memLp_of_hasCompactSupport hψc (μ := volume)).mono_measure
      Measure.restrict_le_self
  have hDTest : MemLp (D ψ k) 2 μ :=
    ((smooth_D hψ k).continuous.memLp_of_hasCompactSupport (compact_D hψc k)
      (μ := volume)).mono_measure Measure.restrict_le_self
  have hLeft : Integrable (fun x => ψ x • J k i x) μ :=
    memLp_one_iff_integrable.mp (hTest.smul (h.2.1 k i))
  have hRight : Integrable (fun x => D ψ k x • A i x) μ :=
    memLp_one_iff_integrable.mp (hDTest.smul (h.1 i))
  calc
    _ = T (∫ x in W, ψ x • J k i x) := by
      simpa only [Function.comp_apply, map_smul, smul_eq_mul] using T.integral_comp_comm hLeft
    _ = -T (∫ x in W, D ψ k x • A i x) := by
      rw [← map_neg]
      exact congrArg T (h.2.2 ψ hψ hψc hψW k i)
    _ = _ := by
      congr 1
      simpa only [Function.comp_apply, map_smul, smul_eq_mul] using
        (T.integral_comp_comm hRight).symm

private theorem cutoff_native_colors {W : Set E4}
    {A : Fin 4 → E4 → V} {J : Fin 4 → Fin 4 → E4 → V} {α : E4 → ℝ}
    (T : V →L[ℝ] ℝ) (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (hW : MeasurableSet W) (h : OriginalNativeAffineWeakRows W W A J)
    (hα : ContDiff ℝ ∞ α) (hαc : HasCompactSupport α) (hαW : tsupport α ⊆ W) :
    let color := fun (a : Fin 4 → E4 → V) => pack (fun s x => T (a (coord s) x))
    let v := fun x => (α x : ℂ) • color A x
    let F := fun k x => Complex.ofReal (D α k x) • color A x + (α x : ℂ) • color (J k) x
    MemLp v 2 volume ∧ ∀ k, MemLp (F k) 2 volume ∧ firstWeakJet v (F k) k :=
  cutoff_packed hW hα hαc hαW
    (fun s => T.comp_memLp' (h.1 (coord s)))
    (fun k s => T.comp_memLp' (h.2.1 k (coord s)))
    (fun k s => color_native_row h T k (coord s))

private def L2WeakRow (f F : E4 → C4) (k : Fin 4) : Prop :=
  MemLp f 2 volume ∧ MemLp F 2 volume ∧ firstWeakJet f F k

private theorem L2WeakRow.add {f F g G : E4 → C4} {k : Fin 4}
    (hf : L2WeakRow f F k) (hg : L2WeakRow g G k) :
    L2WeakRow (fun x => f x + g x) (fun x => F x + G x) k :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
    add_first_weak hf.1 hg.1 hf.2.1 hg.2.1 hf.2.2 hg.2.2⟩

private theorem L2WeakRow.const_op (M : C4 →L[ℂ] C4) {f F : E4 → C4} {k : Fin 4}
    (h : L2WeakRow f F k) : L2WeakRow (fun x => M (f x)) (fun x => M (F x)) k :=
  ⟨M.comp_memLp' h.1, M.comp_memLp' h.2.1, const_op_first_weak M h.2.2⟩

private theorem L2WeakRow.sum {f F : Fin 4 → E4 → C4} {k : Fin 4}
    (h : ∀ i, L2WeakRow (f i) (F i) k) :
    L2WeakRow (fun x => ∑ i : Fin 4, f i x) (fun x => ∑ i : Fin 4, F i x) k :=
  ⟨memLp_finsetSum' Finset.univ fun i _ => (h i).1,
    memLp_finsetSum' Finset.univ fun i _ => (h i).2.1,
    sum_first_weak (fun i _ => (h i).1) (fun i _ => (h i).2.1) (fun i _ => (h i).2.2)⟩

theorem the_actual_stored_flat_coulomb_has_its_same_compact_second_forcing_jet :
    ExpectedActualStoredFlatCoulombHasItsSameCompactSecondForcingJet := by
  intro K U P O Kc W m basis X stage L H χ c coord M
    A J Q DQ D₂Q row a ja ha q jq hq dχ ddχ dddχ g₁ g₂
    hK hU hUK hUB hO hOU hKc hKcO hW hWKc hL hAJ hJH hχ hχc hχW j k
  have hWO : W ⊆ O := hWKc.trans hKcO
  have hA : OriginalNativeAffineWeakRows W W A J :=
    restrict_native_rows hO.measurableSet hWO hAJ
  have hJ (i : Fin 4) : OriginalNativeAffineWeakRows W W (J i) (H i) :=
    restrict_native_rows hO.measurableSet hWO (hJH i)
  obtain ⟨hQ, hDQ⟩ :=
    @the_actual_stored_flat_coulomb_forcing_has_its_same_ordered_second_weak_jet
      K U P O Kc W m basis X stage L H hK hU hUK hUB hO hOU hKc hKcO hW hWKc hL hJH
  let T := colorRead basis c
  let Kχ := tsupport χ
  have hDχ (i : Fin 4) : tsupport (dχ i) ⊆ Kχ := support_D i
  have hDDχ (i l : Fin 4) : tsupport (ddχ i l) ⊆ Kχ := (support_D l).trans (hDχ i)
  have hDDDχ (i l p : Fin 4) : tsupport (dddχ i l p) ⊆ Kχ :=
    (support_D p).trans (hDDχ i l)
  let qL := fun x => (dχ j x : ℂ) • q x
  let qR := fun x => (χ x : ℂ) • jq j x
  let dqL := fun x => (ddχ j k x : ℂ) • q x + (dχ j x : ℂ) • jq k x
  let dqR := fun x => (dχ k x : ℂ) • jq j x + (χ x : ℂ) • hq j k x
  have hQL : L2WeakRow qL dqL k := by
    have h := cutoff_native_colors T coord hW.measurableSet hQ (smooth_D hχ j) (compact_D hχc j)
      ((hDχ j).trans hχW)
    exact ⟨h.1, (h.2 k).1, (h.2 k).2⟩
  have hQR : L2WeakRow qR dqR k := by
    have h := cutoff_native_colors T coord hW.measurableSet (hDQ j) hχ hχc hχW
    exact ⟨h.1, (h.2 k).1, (h.2 k).2⟩
  let bL := fun i x => (ddχ i j x : ℂ) • a x
  let bR := fun i x => (dχ i x : ℂ) • ja j x
  let dbL := fun i x => (dddχ i j k x : ℂ) • a x + (ddχ i j x : ℂ) • ja k x
  let dbR := fun i x => (ddχ i k x : ℂ) • ja j x + (dχ i x : ℂ) • ha j k x
  have hbL (i : Fin 4) : L2WeakRow (bL i) (dbL i) k := by
    have h := cutoff_native_colors T coord hW.measurableSet hA
      (smooth_D (smooth_D hχ i) j) (compact_D (compact_D hχc i) j) ((hDDχ i j).trans hχW)
    exact ⟨h.1, (h.2 k).1, (h.2 k).2⟩
  have hbR (i : Fin 4) : L2WeakRow (bR i) (dbR i) k := by
    have h := cutoff_native_colors T coord hW.measurableSet (hJ j)
      (smooth_D hχ i) (compact_D hχc i) ((hDχ i).trans hχW)
    exact ⟨h.1, (h.2 k).1, (h.2 k).2⟩
  have hResult := (hQL.add hQR).add (L2WeakRow.sum fun i => ((hbL i).add (hbR i)).const_op (M i))
  have hEq : (fun x => dqL x + dqR x + ∑ i : Fin 4, M i (dbL i x + dbR i x)) = g₂ j k := by
    funext x
    simp only [dqL, dqR, dbL, dbR, g₂, add_assoc]
  change L2WeakRow (g₁ j)
    (fun x => dqL x + dqR x + ∑ i : Fin 4, M i (dbL i x + dbR i x)) k at hResult
  rw [hEq] at hResult
  have hOutside (x : E4) (hx : x ∉ Kχ) : g₂ j k x = 0 := by
    have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hdz (i : Fin 4) : dχ i x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (hDχ i h)
    have hddz (i l : Fin 4) : ddχ i l x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (hDDχ i l h)
    have hdddz (i l p : Fin 4) : dddχ i l p x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (hDDDχ i l p h)
    simp only [g₂, hz, hdz, hddz, hdddz, Complex.ofReal_zero, zero_smul, add_zero,
      map_zero, Finset.sum_const_zero]
  exact ⟨fun x hx => by_contra fun h => hx (hOutside x h), hResult.2.1, hResult.2.2⟩


end KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactSecondForcingJet
