import KnotHolonomy.ProofExecution20261113.OriginalCoarseLogHasItsActualAxisPreservingSmoothing

noncomputable section

open Set Filter
open KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoarseAtlasHasItsActualMarkedSmoothedLog

def ExpectedWholeB2687 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let A := ASDAdjoint.AdjointModel
  ∀ (I : Type) [Fintype I]
    (K U Z F : I → Set E) (retract : I → E → E) (log : I → E → A)
    (cartan : I → A →L[ℝ] A) (χ η : I → E → ℝ)
    (overlap : I → I → Set E) (rechart : I → I → E → E)
    (changeFrame : I → I → E → A →L[ℝ] A) (weight : I → I → E → ℝ)
    (radius ε : ℝ),
    (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ K i ⊆ U i ∧ Z i ⊆ K i ∧ F i ⊆ K i) →
    (∀ i, ContinuousOn (log i) (U i) ∧ ContDiff ℝ ∞ (retract i) ∧
      ContDiff ℝ ∞ (χ i) ∧ ContDiff ℝ ∞ (η i)) →
    (∀ i z, z ∈ Z i → retract i z = z ∧ χ i z = 1) →
    (∀ i x, x ∈ K i → χ i x ≠ 0 → retract i x ∈ Z i) →
    (∀ i x, x ∈ K i → 0 ≤ χ i x ∧ χ i x ≤ 1 ∧ 0 ≤ η i x ∧ η i x ≤ 1) →
    (∀ i x, x ∈ F i → η i x = 0) →
    (∀ i x, x ∈ K i → η i x • log i x = log i x) →
    (∀ i a, cartan i (cartan i a) = cartan i a) →
    (∀ i z, z ∈ Z i → cartan i (log i z) = log i z) →
    (∀ i j, IsOpen (overlap i j) ∧ ContDiffOn ℝ ∞ (rechart i j) (overlap i j) ∧
      ContDiffOn ℝ ∞ (changeFrame i j) (overlap i j) ∧
      ContDiffOn ℝ ∞ (weight i j) (U i) ∧ tsupport (weight i j) ∩ U i ⊆ overlap i j) →
    (∀ i x, x ∈ K i → (∀ j, 0 ≤ weight i j x) ∧ (∑ j : I, weight i j x) = 1) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      rechart i j x ∈ K j ∧
      changeFrame i j x (log j (rechart i j x)) = log i x ∧
      ∀ a : A, ‖changeFrame i j x a‖ = ‖a‖) →
    (∀ i j k x, x ∈ K i → x ∈ overlap i j →
      weight i k x = weight j k (rechart i j x)) →
    (∀ i j k x, x ∈ K i → x ∈ overlap i j → weight i k x ≠ 0 →
      rechart j k (rechart i j x) = rechart i k x ∧
      (changeFrame i j x).comp (changeFrame j k (rechart i j x)) = changeFrame i k x) →
    (∀ i j z, z ∈ Z i → weight i j z ≠ 0 → rechart i j z ∈ Z j ∧
      ∀ a : A, cartan i (changeFrame i j z a) = changeFrame i j z (cartan j a)) →
    (∀ i j x, x ∈ F i → weight i j x ≠ 0 → rechart i j x ∈ F j) →
    0 < ε → ε ≤ radius / 2 → (∀ i x, x ∈ K i → ‖log i x‖ ≤ radius / 2) →
    ∃ (localSmooth smooth : I → E → A),
      (∀ i, ContDiff ℝ ∞ (localSmooth i)) ∧
      (∀ i x, smooth i x =
        ∑ j : I, weight i j x • changeFrame i j x (localSmooth j (rechart i j x))) ∧
      (∀ i, ContDiffOn ℝ ∞ (smooth i) (U i)) ∧
      (∀ i x, x ∈ K i → ‖smooth i x - log i x‖ < ε) ∧
      (∀ i j x, x ∈ K i → x ∈ overlap i j →
        changeFrame i j x (smooth j (rechart i j x)) = smooth i x) ∧
      (∀ i z, z ∈ Z i → cartan i (smooth i z) = smooth i z) ∧
      (∀ i x, x ∈ F i → smooth i x = 0) ∧
      let path := fun i (p : ℝ × E) => (1 - p.1) • log i p.2 + p.1 • smooth i p.2
      (∀ i, ContinuousOn (path i) (Icc (0 : ℝ) 1 ×ˢ K i)) ∧
      (∀ i x, path i (0, x) = log i x ∧ path i (1, x) = smooth i x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ K i → ‖path i (t, x)‖ < radius) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j x, x ∈ K i → x ∈ overlap i j →
        changeFrame i j x (path j (t, rechart i j x)) = path i (t, x)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i z, z ∈ Z i → cartan i (path i (t, z)) = path i (t, z)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ F i → path i (t, x) = 0

private abbrev ChartSpace := EuclideanSpace ℝ (Fin 4)
private abbrev AdjointModel := ASDAdjoint.AdjointModel

private theorem supported_transformed_log_smooth
    {U O : Set ChartSpace} {w : ChartSpace → ℝ} {φ : ChartSpace → ChartSpace}
    {τ : ChartSpace → AdjointModel →L[ℝ] AdjointModel} {S : ChartSpace → AdjointModel}
    (hU : IsOpen U) (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O)
    (hτ : ContDiffOn ℝ ∞ τ O) (hw : ContDiffOn ℝ ∞ w U)
    (hSupport : tsupport w ∩ U ⊆ O) (hS : ContDiff ℝ ∞ S) :
    ContDiffOn ℝ ∞ (fun x => w x • τ x (S (φ x))) U := by
  intro x hx
  by_cases hs : x ∈ tsupport w
  · have hOpen := hO.mem_nhds (hSupport ⟨hs, hx⟩)
    have hComposed := (hS.contDiffAt (x := φ x)).comp x (hφ.contDiffAt hOpen)
    exact ((hw.contDiffAt (hU.mem_nhds hx)).smul
      ((hτ.contDiffAt hOpen).clm_apply hComposed)).contDiffWithinAt
  · have hZero : (fun _ : ChartSpace => (0 : AdjointModel)) =ᶠ[𝓝 x]
        (fun y => w y • τ y (S (φ y))) := by
      filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hs] with y hy
      have hwy : w y = 0 := by
        by_contra hne
        exact hy (subset_tsupport w hne)
      simp only [hwy, zero_smul]
    exact (contDiffAt_const.congr_of_eventuallyEq hZero.symm).contDiffWithinAt

private theorem convex_sum_distance_le
    {I : Type} [Fintype I] (w : I → ℝ) (values : I → AdjointModel) (a : AdjointModel) (d : ℝ)
    (hNonneg : ∀ j, 0 ≤ w j) (hOne : (∑ j : I, w j) = 1)
    (hBound : ∀ j, w j ≠ 0 → ‖values j - a‖ ≤ d) :
    ‖(∑ j : I, w j • values j) - a‖ ≤ d := by
  have hDiff : (∑ j : I, w j • values j) - a = ∑ j : I, w j • (values j - a) := by
    rw [Finset.sum_congr rfl (fun j _ => smul_sub (w j) (values j) a),
      Finset.sum_sub_distrib, ← Finset.sum_smul, hOne, one_smul]
  rw [hDiff]
  calc
    _ ≤ ∑ j : I, ‖w j • (values j - a)‖ := norm_sum_le Finset.univ _
    _ ≤ ∑ j : I, w j * d := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hZero : w j = 0
      · simp [hZero]
      · rw [norm_smul, Real.norm_of_nonneg (hNonneg j)]
        exact mul_le_mul_of_nonneg_left (hBound j hZero) (hNonneg j)
    _ = d := by rw [← Finset.sum_mul, hOne, one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem the_same_coarse_atlas_has_its_actual_marked_smoothed_log : ExpectedWholeB2687 := by
  classical
  intro I _ K U Z F retract log cartan χ η overlap rechart changeFrame weight radius ε
    hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
    hOverlap hWeight hRead hSameWeight hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
  have hLocalExists (i : I) := by
    obtain ⟨hK, hU, hKU, hZK, hFK⟩ := hSets i
    obtain ⟨hLog, hRetract, hχ, hη⟩ := hInputs i
    exact
      OriginalCoarseLogHasItsActualAxisPreservingSmoothing.the_same_coarse_log_has_its_actual_axis_preserving_smoothing
        (K i) (U i) (Z i) (F i) (retract i) (log i) (cartan i) (χ i) (η i)
        radius (ε / 2) hK hU hKU hZK hFK hLog hRetract hχ hη
        (hRetAxis i) (hRetInto i) (hRange i) (hEtaZero i) (hEtaLog i)
        (hIdem i) (hAxisLog i) (half_pos hε) ((half_lt_self hε).le.trans hεRadius) (hRadius i)
  let localSmooth (i : I) := Classical.choose (hLocalExists i)
  have hLocal (i : I) := Classical.choose_spec (hLocalExists i)
  let smooth (i : I) (x : ChartSpace) : AdjointModel :=
    ∑ j : I, weight i j x • changeFrame i j x (localSmooth j (rechart i j x))
  have hSmooth (i : I) : ContDiffOn ℝ ∞ (smooth i) (U i) := by
    apply ContDiffOn.sum
    intro j _
    obtain ⟨hO, hφ, hτ, hw, hSupport⟩ := hOverlap i j
    exact supported_transformed_log_smooth (hSets i).2.1 hO hφ hτ hw hSupport (hLocal j).1
  have hActive (i j : I) (x : ChartSpace) (hx : x ∈ K i) (hw : weight i j x ≠ 0) :
      x ∈ overlap i j :=
    (hOverlap i j).2.2.2.2 ⟨subset_tsupport _ hw, (hSets i).2.2.1 hx⟩
  have hNear (i : I) (x : ChartSpace) (hx : x ∈ K i) : ‖smooth i x - log i x‖ < ε := by
    refine (convex_sum_distance_le (fun j => weight i j x)
      (fun j => changeFrame i j x (localSmooth j (rechart i j x))) (log i x) (ε / 2)
      (hWeight i x hx).1 (hWeight i x hx).2 ?_).trans_lt (half_lt_self hε)
    intro j hw
    obtain ⟨hy, hVal, hIso⟩ := hRead i j x hx (hActive i j x hx hw)
    rw [← hVal, ← map_sub, hIso]
    exact ((hLocal j).2.1 _ hy).le
  have hGlued (i j : I) (x : ChartSpace) (hx : x ∈ K i) (ho : x ∈ overlap i j) :
      changeFrame i j x (smooth j (rechart i j x)) = smooth i x := by
    dsimp only [smooth]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, ← hSameWeight i j k x hx ho]
    by_cases hZero : weight i k x = 0
    · simp only [hZero, zero_smul]
    · obtain ⟨hPoint, hFrame⟩ := hCocycle i j k x hx ho hZero
      rw [hPoint]
      change weight i k x •
        ((changeFrame i j x).comp (changeFrame j k (rechart i j x)))
          (localSmooth k (rechart i k x)) = _
      rw [hFrame]
  have hAxis (i : I) (z : ChartSpace) (hz : z ∈ Z i) : cartan i (smooth i z) = smooth i z := by
    dsimp only [smooth]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    by_cases hZero : weight i j z = 0
    · simp only [hZero, zero_smul]
    · obtain ⟨hy, hComm⟩ := hAxisTransport i j z hz hZero
      rw [hComm, (hLocal j).2.2.1 _ hy]
  have hOuter (i : I) (x : ChartSpace) (hx : x ∈ F i) : smooth i x = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hZero : weight i j x = 0
    · simp only [hZero, zero_smul]
    · have hLocalZero : localSmooth j (rechart i j x) = 0 :=
        (hLocal j).2.2.2.1 _ (hOuterTransport i j x hx hZero)
      rw [hLocalZero, map_zero, smul_zero]
  let path (i : I) (p : ℝ × ChartSpace) : AdjointModel :=
    (1 - p.1) • log i p.2 + p.1 • smooth i p.2
  refine ⟨localSmooth, smooth, (fun i => (hLocal i).1), (fun _ _ => rfl), hSmooth,
    hNear, hGlued, hAxis, hOuter, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hMaps : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ K i) (U i) :=
      fun _ hp => (hSets i).2.2.1 hp.2
    have hL := (hInputs i).1.comp continuous_snd.continuousOn hMaps
    have hS := (hSmooth i).continuousOn.comp continuous_snd.continuousOn hMaps
    have hCoeff : Continuous (fun p : ℝ × ChartSpace => 1 - p.1) :=
      continuous_const.sub continuous_fst
    exact (hCoeff.continuousOn.smul hL).add (continuous_fst.continuousOn.smul hS)
  · intro i x
    constructor <;> simp
  · intro t ht i x hx
    have hDiff : path i (t, x) - log i x = t • (smooth i x - log i x) := by
      change (1 - t) • log i x + t • smooth i x - log i x = _
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hDist : ‖path i (t, x) - log i x‖ < ε := by
      rw [hDiff, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (hNear i x hx)
    have hNorm := norm_add_le (path i (t, x) - log i x) (log i x)
    rw [sub_add_cancel] at hNorm
    linarith [hRadius i x hx]
  · intro t _ i j x hx ho
    change changeFrame i j x
      ((1 - t) • log j (rechart i j x) + t • smooth j (rechart i j x)) = _
    rw [map_add, map_smul, map_smul, (hRead i j x hx ho).2.1, hGlued i j x hx ho]
  · intro t _ i z hz
    change cartan i ((1 - t) • log i z + t • smooth i z) = _
    rw [map_add, map_smul, map_smul, hAxisLog i z hz, hAxis i z hz]
  · intro t _ i x hx
    have hLogZero : log i x = 0 := by
      simpa only [hEtaZero i x hx, zero_smul] using (hEtaLog i x ((hSets i).2.2.2.2 hx)).symm
    simp only [hLogZero, hOuter i x hx, smul_zero, add_zero]

end KnotHolonomy.ProofExecution20261113.OriginalCoarseAtlasHasItsActualMarkedSmoothedLog
