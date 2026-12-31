import KnotHolonomy.ProofExecution20261113.OriginalSeparatorAtomsAndResidualHaveTheirActualPhysicalBallCover
import KnotHolonomy.ProofExecution20261113.OriginalGoodCoverHasItsCommonPhysicalChartTail

noncomputable section
open Set Filter MeasureTheory Finset KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSeparatorResidualHasItsBufferedPhysicalGoodCharts

universe u

abbrev Ambient193 := EuclideanSpace ℝ (Fin 4)

def BufferedOriginalResidualCover
    (residual Kwin : Set Ambient193) (old : Finset Ambient193) (oldRadius : Ambient193 → ℝ)
    (limitMeasure : Measure Ambient193) (stageMeasure : ℕ → Measure Ambient193)
    (physicalMeasure : ℕ → Measure Ambient193) (Y : ℕ → Ambient193) (s : ℕ → ℝ)
    (δ ε : ℝ) : Prop :=
  ∃ (centers : Finset Ambient193) (radius : Ambient193 → ℝ)
    (parent : Ambient193 → Ambient193) (N : ℕ),
    let tail := fun n : ℕ => n + N
    let base := fun n (x : Ambient193) => Y n + s n • x
    let unitMap := fun c (x : Ambient193) => c + radius c • x
    let scale := fun n c => s n * radius c
    let ψ := fun n c (x : Ambient193) => base n c + scale n c • x
    StrictMono tail ∧ residual ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
    (∀ c ∈ centers, c ∈ residual ∧ parent c ∈ old ∧ 0 < radius c ∧
      radius c < ε ∧ radius c ≤ 1 / 8 ∧
      Metric.closedBall c (radius c) ⊆ Metric.ball (parent c) (oldRadius (parent c)) ∧
      Metric.closedBall c (radius c) ⊆ interior Kwin ∧
      limitMeasure (Metric.closedBall c (radius c)) < ENNReal.ofReal δ) ∧
    (∀ n, stageMeasure (tail n) residual ≤ (centers.card : ℝ≥0∞) * ENNReal.ofReal δ) ∧
    (∀ n c, c ∈ centers → let n' := tail n
      0 < scale n' c ∧
      (∀ x, ψ n' c x = base n' (unitMap c x)) ∧
      (∀ t : ℝ, unitMap c '' Metric.closedBall 0 t = Metric.closedBall c (radius c * t) ∧
        ψ n' c '' Metric.closedBall 0 t = Metric.closedBall (base n' c) (scale n' c * t)) ∧
      (∀ B : Set Ambient193, MeasurableSet B → B ⊆ Metric.closedBall 0 1 →
        stageMeasure n' (unitMap c '' B) = physicalMeasure n' (ψ n' c '' B)) ∧
      physicalMeasure n' (Metric.closedBall (base n' c) (scale n' c)) < ENNReal.ofReal δ) ∧
    ∀ e : ℕ → Ambient193 → ℝ,
      (∀ n, Integrable (e n) (volume : Measure Ambient193)) →
      (∀ n x, 0 ≤ e n x) →
      (∀ n, physicalMeasure n = (volume : Measure Ambient193).withDensity
        (fun x => ENNReal.ofReal (e n x))) →
      ∀ n c, c ∈ centers → let n' := tail n
        let eChart := fun x => (scale n' c)^4 * e n' (ψ n' c x)
        Integrable eChart (volume : Measure Ambient193) ∧
        (∀ B : Set Ambient193, MeasurableSet B →
          (∫ x in B, eChart x) = (∫ x in ψ n' c '' B, e n' x)) ∧
        (∫ x in Metric.closedBall (0 : Ambient193) 1, eChart x) < δ ∧
        (∫ x in Metric.ball (0 : Ambient193) 1, eChart x) < δ


private theorem d193_centered_buffered_cover
    (residual Kwin : Set Ambient193) (old : Finset Ambient193) (oldRadius : Ambient193 → ℝ)
    (limitMeasure : Measure Ambient193) (δ ε : ℝ)
    (hResidual : IsCompact residual) (hε : 0 < ε)
    (hOld : ∀ c ∈ old, Metric.closedBall c (oldRadius c) ⊆ interior Kwin ∧
      limitMeasure (Metric.closedBall c (oldRadius c)) < ENNReal.ofReal δ)
    (hOldCover : residual ⊆ ⋃ c ∈ old, Metric.ball c (oldRadius c)) :
    ∃ (centers : Finset Ambient193) (radius : Ambient193 → ℝ)
      (parent : Ambient193 → Ambient193),
      residual ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
      ∀ c ∈ centers, c ∈ residual ∧ parent c ∈ old ∧ 0 < radius c ∧
        radius c < ε ∧ radius c ≤ 1 / 8 ∧
        Metric.closedBall c (radius c) ⊆ Metric.ball (parent c) (oldRadius (parent c)) ∧
        Metric.closedBall c (radius c) ⊆ interior Kwin ∧
        limitMeasure (Metric.closedBall c (radius c)) < ENNReal.ofReal δ := by
  classical
  have chooseLocal (x : residual) : ∃ q : Ambient193, q ∈ old ∧ ∃ a : ℝ,
      0 < a ∧ a < ε ∧ a ≤ 1 / 8 ∧
      Metric.closedBall (x : Ambient193) a ⊆ Metric.ball q (oldRadius q) := by
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hOldCover x.property)
    obtain ⟨hqOld, hxq⟩ := Set.mem_iUnion.mp hq
    have hDist : dist (x : Ambient193) q < oldRadius q := Metric.mem_ball.mp hxq
    let b := oldRadius q - dist (x : Ambient193) q
    have hB : 0 < b := sub_pos.mpr hDist
    let a := min (1 / 8 : ℝ) (min (ε / 2) (b / 2))
    have ha : 0 < a := lt_min (by norm_num) (lt_min (half_pos hε) (half_pos hB))
    have ha₁ : a ≤ 1 / 8 := min_le_left _ _
    have ha₂ : a ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have ha₃ : a ≤ b / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨q, hqOld, a, ha, ha₂.trans_lt (half_lt_self hε), ha₁, ?_⟩
    apply Metric.closedBall_subset_ball'
    change a + dist (x : Ambient193) q < oldRadius q
    dsimp [b] at hB ha₃
    linarith
  have chooseLocal' (x : residual) : ∃ (q : Ambient193) (a : ℝ),
      q ∈ old ∧ 0 < a ∧ a < ε ∧ a ≤ 1 / 8 ∧
      Metric.closedBall (x : Ambient193) a ⊆ Metric.ball q (oldRadius q) := by
    obtain ⟨q, hq, a, ha⟩ := chooseLocal x
    exact ⟨q, a, hq, ha⟩
  choose par₀ r₀ hPar using chooseLocal'
  let parent : Ambient193 → Ambient193 := fun x =>
    if h : x ∈ residual then par₀ ⟨x, h⟩ else x
  let radius : Ambient193 → ℝ := fun x =>
    if h : x ∈ residual then r₀ ⟨x, h⟩ else 1
  have hData (x : Ambient193) (hx : x ∈ residual) :
      parent x ∈ old ∧ 0 < radius x ∧ radius x < ε ∧ radius x ≤ 1 / 8 ∧
      Metric.closedBall x (radius x) ⊆ Metric.ball (parent x) (oldRadius (parent x)) := by
    simpa only [parent, radius, dif_pos hx] using hPar ⟨x, hx⟩
  let U : residual → Set Ambient193 := fun x => Metric.ball (x : Ambient193) (radius x / 8)
  have hCover : residual ⊆ ⋃ x : residual, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self
      (div_pos (hData x hx).2.1 (by norm_num))⟩
  obtain ⟨F, hF⟩ := hResidual.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hCover
  let centers := F.map (Function.Embedding.subtype (· ∈ residual))
  refine ⟨centers, radius, parent, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hF hz)
    obtain ⟨hxF, hzU⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨(x : Ambient193), Set.mem_iUnion.mpr
      ⟨Finset.mem_map.mpr ⟨x, hxF, rfl⟩, hzU⟩⟩
  · intro x hx
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hx
    have hzx : (z : Ambient193) = x := hz
    have hxR : x ∈ residual := hzx ▸ z.property
    obtain ⟨hOldPar, hPos, hRlt, hRle, hSub⟩ := hData x hxR
    have hClosed : Metric.closedBall x (radius x) ⊆
        Metric.closedBall (parent x) (oldRadius (parent x)) :=
      hSub.trans Metric.ball_subset_closedBall
    exact ⟨hxR, hOldPar, hPos, hRlt, hRle, hSub,
      hClosed.trans (hOld _ hOldPar).1,
      (measure_mono hClosed).trans_lt (hOld _ hOldPar).2⟩

private theorem d193_one_common_tail_and_compact_mass
    (residual : Set Ambient193) (old centers : Finset Ambient193)
    (oldRadius radius : Ambient193 → ℝ) (parent : Ambient193 → Ambient193)
    (stageMeasure : ℕ → Measure Ambient193) (δ : ℝ)
    (hCover : residual ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8))
    (hCenters : ∀ c ∈ centers, parent c ∈ old ∧ 0 < radius c ∧
      Metric.closedBall c (radius c) ⊆ Metric.ball (parent c) (oldRadius (parent c)))
    (hEventually : ∀ᶠ n in atTop, ∀ c ∈ old,
      stageMeasure n (Metric.closedBall c (oldRadius c)) < ENNReal.ofReal δ) :
    ∃ N : ℕ, StrictMono (fun n : ℕ => n + N) ∧
      (∀ n, stageMeasure (n + N) residual ≤ (centers.card : ℝ≥0∞) * ENNReal.ofReal δ) ∧
      ∀ n c, c ∈ centers →
        stageMeasure (n + N) (Metric.closedBall c (radius c)) < ENNReal.ofReal δ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEventually
  have hBall (n : ℕ) (c : Ambient193) (hc : c ∈ centers) :
      stageMeasure (n + N) (Metric.closedBall c (radius c)) < ENNReal.ofReal δ := by
    have hSub := (hCenters c hc).2.2.trans Metric.ball_subset_closedBall
    exact (measure_mono hSub).trans_lt (hN (n + N) (by omega) (parent c) (hCenters c hc).1)
  have hClosedCover : residual ⊆ ⋃ c ∈ centers, Metric.closedBall c (radius c) := by
    intro x hx
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hCover hx)
    obtain ⟨hcMem, hInside⟩ := Set.mem_iUnion.mp hc
    have hSub : Metric.ball c (radius c / 8) ⊆ Metric.closedBall c (radius c) := by
      have hp := (hCenters c hcMem).2.1
      exact (Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall
    exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hcMem, hSub hInside⟩⟩
  refine ⟨N, ?_, ?_, hBall⟩
  · intro i j hij
    exact Nat.add_lt_add_right hij N
  · intro n
    calc
      stageMeasure (n + N) residual ≤
          stageMeasure (n + N) (⋃ c ∈ centers, Metric.closedBall c (radius c)) :=
        measure_mono hClosedCover
      _ ≤ ∑ c ∈ centers, stageMeasure (n + N) (Metric.closedBall c (radius c)) :=
        measure_biUnion_finset_le (μ := stageMeasure (n + N)) centers
          (fun c => Metric.closedBall c (radius c))
      _ ≤ ∑ _c ∈ centers, ENNReal.ofReal δ := Finset.sum_le_sum fun c hc => (hBall n c hc).le
      _ = (centers.card : ℝ≥0∞) * ENNReal.ofReal δ := by simp [nsmul_eq_mul]
private theorem d193_affine_closed_image (c : Ambient193) (a : ℝ) (ha : 0 < a) (t : ℝ) :
    (fun x : Ambient193 => c + a • x) '' Metric.closedBall (0 : Ambient193) t =
      Metric.closedBall c (a * t) := by
  have hdist (x : Ambient193) : dist (c + a • x) c = a * dist x 0 := by
    rw [dist_eq_norm, dist_eq_norm, sub_zero, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change dist x 0 ≤ t at hx
    change dist (c+a • x) c ≤ a*t
    rw [hdist]
    exact mul_le_mul_of_nonneg_left hx ha.le
  · intro hz
    let x : Ambient193 := a⁻¹ • (z-c)
    have hx : c + a • x = z := by
      dsimp [x]
      rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      abel
    refine ⟨x, ?_, hx⟩
    change dist x 0 ≤ t
    change dist z c ≤ a*t at hz
    rw [← hx, hdist] at hz
    exact (mul_le_mul_iff_right₀ ha).mp hz

private theorem d193_chart_measure
    (stage physical : Measure Ambient193) (Kwin : Set Ambient193) (Y c : Ambient193)
    (s a : ℝ) (hs : 0 < s) (ha : 0 < a) (hIn : Metric.closedBall c a ⊆ Kwin)
    (hRead : stage = (Measure.map (fun z : Ambient193 => s⁻¹ • (z-Y)) physical).restrict Kwin)
    (B : Set Ambient193) (hB : MeasurableSet B) (hBu : B ⊆ Metric.closedBall (0 : Ambient193) 1) :
    stage ((fun x : Ambient193 => c + a • x) '' B) =
      physical ((fun x : Ambient193 => (Y + s • c) + (s*a) • x) '' B) := by
  let U := fun x : Ambient193 => c + a • x
  let V := fun z : Ambient193 => a⁻¹ • (z-c)
  let F := fun z : Ambient193 => Y + s • z
  let N := fun z : Ambient193 => s⁻¹ • (z-Y)
  have hUV (x : Ambient193) : U (V x) = x := by
    dsimp [U,V]
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    abel
  have hVU (x : Ambient193) : V (U x) = x := by
    dsimp [U,V]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have hFN (x : Ambient193) : F (N x) = x := by
    dsimp [F,N]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel
  have hNF (x : Ambient193) : N (F x) = x := by
    dsimp [F,N]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hcomp (x : Ambient193) : F (U x) = (Y + s • c) + (s*a) • x := by
    simp only [F,U,smul_add,smul_smul,add_assoc]
  have hMeas : MeasurableSet (U '' B) := by
    have hEq : U '' B = V ⁻¹' B := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        simpa only [Set.mem_preimage,hVU] using hx
      · intro hz
        exact ⟨V z,hz,hUV z⟩
    rw [hEq]
    exact hB.preimage ((show Continuous V from by dsimp [V]; fun_prop).measurable)
  have hSub : U '' B ⊆ Kwin := by
    refine Set.Subset.trans (Set.image_mono hBu) ?_
    change ((fun x : Ambient193 => c + a • x) '' Metric.closedBall 0 1) ⊆ Kwin
    rw [d193_affine_closed_image c a ha, mul_one]
    exact hIn
  have hPre : N ⁻¹' (U '' B) =
      (fun x : Ambient193 => (Y+s • c)+(s*a) • x) '' B := by
    ext z
    constructor
    · intro hz
      change N z ∈ U '' B at hz
      obtain ⟨x,hx,he⟩ := hz
      refine ⟨x,hx,?_⟩
      change (Y+s • c)+(s*a) • x = z
      rw [← hcomp, he, hFN]
    · rintro ⟨x,hx,rfl⟩
      change N ((Y+s • c)+(s*a) • x) ∈ U '' B
      rw [← hcomp,hNF]
      exact ⟨x,hx,rfl⟩
  change stage (U '' B) = _
  rw [hRead,Measure.restrict_apply hMeas,Set.inter_eq_left.mpr hSub]
  change (Measure.map N physical) (U '' B) = _
  rw [Measure.map_apply (show Measurable N from (show Continuous N from by dsimp [N]; fun_prop).measurable) hMeas,hPre]

private theorem d193_exact_same_physical_chart
    (stage physical : Measure Ambient193) (Kwin : Set Ambient193) (Y c : Ambient193)
    (s a δ : ℝ) (hs : 0 < s) (ha : 0 < a) (_hδ : 0 < δ)
    (hIn : Metric.closedBall c a ⊆ Kwin)
    (hRead : stage = (Measure.map (fun z : Ambient193 => s⁻¹ • (z-Y)) physical).restrict Kwin)
    (hSmall : stage (Metric.closedBall c a) < ENNReal.ofReal δ) :
    let base := fun x : Ambient193 => Y+s • x
    let unitMap := fun x : Ambient193 => c+a • x
    let scale := s*a
    let ψ := fun x : Ambient193 => base c + scale • x
    (0 < scale ∧ (∀ x, ψ x = base (unitMap x)) ∧
      (∀ t : ℝ, unitMap '' Metric.closedBall 0 t = Metric.closedBall c (a*t) ∧
        ψ '' Metric.closedBall 0 t = Metric.closedBall (base c) (scale*t)) ∧
      (∀ B : Set Ambient193, MeasurableSet B → B ⊆ Metric.closedBall 0 1 →
        stage (unitMap '' B) = physical (ψ '' B)) ∧
      physical (Metric.closedBall (base c) scale) < ENNReal.ofReal δ) ∧
    ∀ e : Ambient193 → ℝ, Integrable e (volume : Measure Ambient193) →
      (∀ x, 0 ≤ e x) →
      physical = (volume : Measure Ambient193).withDensity (fun x => ENNReal.ofReal (e x)) →
      let eChart := fun x => scale^4 * e (ψ x)
      Integrable eChart (volume : Measure Ambient193) ∧
      (∀ B : Set Ambient193, MeasurableSet B →
        (∫ x in B, eChart x) = (∫ x in ψ '' B, e x)) ∧
      (∫ x in Metric.closedBall (0 : Ambient193) 1, eChart x) < δ ∧
      (∫ x in Metric.ball (0 : Ambient193) 1, eChart x) < δ := by
  intro base unitMap scale ψ
  have hscale : 0 < scale := mul_pos hs ha
  have hComp (x : Ambient193) : ψ x = base (unitMap x) := by
    change (Y+s • c)+(s*a) • x = Y+s • (c+a • x)
    rw [smul_add,smul_smul,add_assoc]
  have hImage (t : ℝ) : unitMap '' Metric.closedBall 0 t = Metric.closedBall c (a*t) ∧
        ψ '' Metric.closedBall 0 t = Metric.closedBall (base c) (scale*t) :=
    ⟨d193_affine_closed_image c a ha t, d193_affine_closed_image (base c) scale hscale t⟩
  have hMass (B : Set Ambient193) (hB : MeasurableSet B) (hBu : B ⊆ Metric.closedBall 0 1) :
      stage (unitMap '' B) = physical (ψ '' B) :=
    d193_chart_measure stage physical Kwin Y c s a hs ha hIn hRead B hB hBu
  have hPhys : physical (Metric.closedBall (base c) scale) < ENNReal.ofReal δ := by
    have h := hMass (Metric.closedBall (0 : Ambient193) 1) measurableSet_closedBall (fun _ hx => hx)
    rw [(hImage 1).1, (hImage 1).2, mul_one, mul_one] at h
    exact h.symm ▸ hSmall
  refine ⟨⟨hscale,hComp,hImage,hMass,hPhys⟩, ?_⟩
  intro e he hNonneg hDensity eChart
  obtain ⟨_, hIntegrable, _, hIntegral⟩ :=
    OriginalGoodCoverHasItsCommonPhysicalChartTail.the_actual_nested_affine_chart_keeps_its_own_energy
      Y c s a e hs ha he
  have hIntegral' (B : Set Ambient193) (hB : MeasurableSet B) :
      (∫ x in B, eChart x) = (∫ x in ψ '' B, e x) := (hIntegral B hB).2
  have hClosed : (∫ x in Metric.closedBall (0 : Ambient193) 1, eChart x) < δ := by
    rw [hIntegral' _ measurableSet_closedBall, (hImage 1).2, mul_one]
    rw [hDensity,withDensity_apply _ measurableSet_closedBall,
      ← ofReal_integral_eq_lintegral_ofReal he.integrableOn (Eventually.of_forall hNonneg)] at hPhys
    by_contra! hn
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hn)) hPhys
  have hChartNonneg (x : Ambient193) : 0 ≤ eChart x :=
    mul_nonneg (pow_nonneg hscale.le 4) (hNonneg (ψ x))
  have hOpen : (∫ x in Metric.ball (0 : Ambient193) 1, eChart x) < δ :=
    (setIntegral_mono_set hIntegrable.integrableOn (Eventually.of_forall hChartNonneg)
      (Eventually.of_forall Metric.ball_subset_closedBall)).trans_lt hClosed
  exact ⟨hIntegrable, hIntegral', hClosed, hOpen⟩
private theorem d193_buffered_from_actual_old_cover
    (residual Kwin : Set Ambient193) (old : Finset Ambient193) (oldRadius : Ambient193 → ℝ)
    (limitMeasure : Measure Ambient193) (stageMeasure physicalMeasure : ℕ → Measure Ambient193)
    (Y : ℕ → Ambient193) (s : ℕ → ℝ) (δ ε : ℝ)
    (hResidual : IsCompact residual) (hδ : 0 < δ) (hε : 0 < ε)
    (hOld : ∀ c ∈ old, Metric.closedBall c (oldRadius c) ⊆ interior Kwin ∧
      limitMeasure (Metric.closedBall c (oldRadius c)) < ENNReal.ofReal δ)
    (hOldCover : residual ⊆ ⋃ c ∈ old, Metric.ball c (oldRadius c))
    (hEventually : ∀ᶠ n in atTop, ∀ c ∈ old,
      stageMeasure n (Metric.closedBall c (oldRadius c)) < ENNReal.ofReal δ)
    (hScale : ∀ n, 0 < s n)
    (hRead : ∀ n, stageMeasure n =
      (Measure.map (fun z : Ambient193 => (s n)⁻¹ • (z - Y n)) (physicalMeasure n)).restrict Kwin) :
    BufferedOriginalResidualCover residual Kwin old oldRadius limitMeasure
      stageMeasure physicalMeasure Y s δ ε := by
  obtain ⟨centers, radius, parent, hCover, hCenters⟩ :=
    d193_centered_buffered_cover residual Kwin old oldRadius limitMeasure δ ε
      hResidual hε hOld hOldCover
  obtain ⟨N, hTailStrict, hMass, hSmall⟩ :=
    d193_one_common_tail_and_compact_mass residual old centers oldRadius radius parent stageMeasure
      δ hCover (fun c hc => by
        obtain ⟨_, hPar, hPos, _, _, hIn, _, _⟩ := hCenters c hc
        exact ⟨hPar, hPos, hIn⟩) hEventually
  have hAt (n : ℕ) (c : Ambient193) (hc : c ∈ centers) :=
    d193_exact_same_physical_chart (stageMeasure (n + N)) (physicalMeasure (n + N))
      Kwin (Y (n + N)) c (s (n + N)) (radius c) δ (hScale (n + N))
      (hCenters c hc).2.2.1 hδ ((hCenters c hc).2.2.2.2.2.2.1.trans interior_subset)
      (hRead (n + N)) (hSmall n c hc)
  refine ⟨centers, radius, parent, N, hTailStrict, hCover, hCenters, hMass, ?_, ?_⟩
  · intro n c hc
    exact (hAt n c hc).1
  · intro e he hNonneg hDensity n c hc
    exact (hAt n c hc).2 (e (n + N)) (he (n + N)) (hNonneg (n + N)) (hDensity (n + N))
theorem the_same_separator_residual_has_its_buffered_physical_good_charts :
(
  ∀ (I J : Type u) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (ν ell : ℕ) [NeZero ν] (E : ℝ)
      (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 4))) (e : J → ℝ) (axis : J → Bool)
      (physical : I → J) (center : I → ℕ → EuclideanSpace ℝ (Fin 4)) (radius : I → ℕ → ℝ)
      (basePoint : EuclideanSpace ℝ (Fin 4))
      (deckIndex : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν → I ≃ I),
    0 < ν → 0 ≤ E →
    (∀ n, μ n Set.univ ≤ ENNReal.ofReal E) →
    (∀ i, (if axis i then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ e i) →
    (∀ C : Finset J, ∃ (n : ℕ) (K : J → Set (EuclideanSpace ℝ (Fin 4))),
      (∀ i ∈ C, MeasurableSet (K i) ∧ ENNReal.ofReal (e i / 2) ≤ μ n (K i)) ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (K i) (K j))) →
    (∀ i : J, ((Finset.univ : Finset I).filter fun j => physical j = i).card =
      (if axis i then 1 else ν)) →
    (∀ i n, 0 < radius i n) →
    (∀ i, Tendsto (center i) atTop (𝓝 basePoint) ∧ Tendsto (radius i) atTop (𝓝 0)) →
    (∀ i j : I, i ≠ j → Tendsto (fun n =>
      radius i n / radius j n + radius j n / radius i n +
        dist (center i n) (center j n) / radius i n) atTop atTop) →
    (∀ i, deckIndex 1 i = i) →
    (∀ γ δ i, deckIndex (γ * δ) i = deckIndex γ (deckIndex δ i)) →
    (∀ γ i n, physical (deckIndex γ i) = physical i ∧ radius (deckIndex γ i) n = radius i n ∧
      center (deckIndex γ i) n =
        ASDAdjoint.deckCoordinates ν (Int.ofNat (Multiplicative.toAdd γ).val) (center i n)) →
    (Nat.card J : ℝ) ≤ 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ)) ∧
    Nat.card I ≤ ν * Nat.card J ∧
    (∀ C : Finset J, ∃ (n : ℕ) (K : J → Set (EuclideanSpace ℝ (Fin 4))),
      (∀ i ∈ C, MeasurableSet (K i) ∧ ENNReal.ofReal (e i / 2) ≤ μ n (K i)) ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (K i) (K j)) ∧ (∑ i ∈ C, e i / 2) ≤ E) ∧
    ∃ (O : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν →
          EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (subseq : ℕ → ℕ) (r : Finset I → ℕ → ℝ)
      (b : Finset I → ℕ → EuclideanSpace ℝ (Fin 4))
      (limRadius : Finset I → I → ℝ) (y : Finset I → I → EuclideanSpace ℝ (Fin 4))
      (children : Finset I → Finset (Finset I)),
      let normalizedRadius := fun Q i n => radius i (subseq n) / r Q (subseq n)
      let normalizedCenter := fun Q i n => (r Q (subseq n))⁻¹ • (center i (subseq n) - b Q (subseq n))
      let deckQ := fun γ (Q : Finset I) => Q.map (deckIndex γ).toEmbedding
      StrictMono subseq ∧
      (∀ (z : ℤ) x, O (Multiplicative.ofAdd (z : ZMod ν)) x = ASDAdjoint.deckCoordinates ν z x) ∧
      (∀ x, O 1 x = x) ∧ (∀ γ δ x, O (γ * δ) x = O γ (O δ x)) ∧
      KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell 1 = 1 ∧
      (∀ γ δ, KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell (γ * δ) =
        KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell γ * KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell δ) ∧
      (∀ (Q : Finset I), Q.Nonempty →
        (∀ n, 0 < r Q n ∧
          (∀ i ∈ Q, radius i n ≤ r Q n) ∧
          (∀ i ∈ Q, ∀ j ∈ Q, dist (center i n) (center j n) ≤ r Q n) ∧
          ((∃ i ∈ Q, r Q n = radius i n) ∨
            ∃ i ∈ Q, ∃ j ∈ Q, r Q n = dist (center i n) (center j n)) ∧
          b Q n = (Q.card : ℝ)⁻¹ • ∑ i ∈ Q, center i n) ∧
        Tendsto (r Q) atTop (𝓝 0) ∧ Tendsto (b Q) atTop (𝓝 basePoint) ∧
        (∀ i ∈ Q, (∀ n, normalizedRadius Q i n ∈ Set.Icc 0 1 ∧ ‖normalizedCenter Q i n‖ ≤ 1) ∧
          Tendsto (normalizedRadius Q i) atTop (𝓝 (limRadius Q i)) ∧
          Tendsto (normalizedCenter Q i) atTop (𝓝 (y Q i)) ∧
          limRadius Q i ∈ Set.Icc 0 1 ∧ ‖y Q i‖ ≤ 1) ∧
        (∀ i ∈ Q, ∀ j ∈ Q, 0 < limRadius Q i → 0 < limRadius Q j → i = j) ∧
        (∀ C, C ∈ children Q ↔
          ∃ i ∈ Q, limRadius Q i = 0 ∧ ∀ j, j ∈ C ↔ j ∈ Q ∧ limRadius Q j = 0 ∧ y Q j = y Q i) ∧
        (∀ C ∈ children Q, C.Nonempty ∧ C ⊆ Q ∧ C.card < Q.card ∧
          Tendsto (fun n => r C (subseq n) / r Q (subseq n)) atTop (𝓝 0) ∧
          ∀ i ∈ C, Tendsto (fun n => (r Q (subseq n))⁻¹ • (b C (subseq n) - b Q (subseq n)))
            atTop (𝓝 (y Q i))) ∧
        (∀ C ∈ children Q, ∀ D ∈ children Q, C ≠ D → Disjoint C D) ∧
        (∀ i ∈ Q, limRadius Q i = 0 ↔ ∃ C ∈ children Q, i ∈ C) ∧
        ((∀ i ∈ Q, limRadius Q i = 0) → 2 ≤ (children Q).card) ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ᶠ n in atTop, ∀ C ∈ children Q, ∀ D ∈ children Q, C ≠ D →
            Disjoint (Metric.ball (b C (subseq n)) (ε * r Q (subseq n)))
              (Metric.ball (b D (subseq n)) (ε * r Q (subseq n)))) ∧
      (∀ γ (Q : Finset I), Q.Nonempty →
        (∀ n, r (deckQ γ Q) n = r Q n ∧ b (deckQ γ Q) n = O γ (b Q n)) ∧
        (∀ i ∈ Q, limRadius (deckQ γ Q) (deckIndex γ i) = limRadius Q i ∧
          y (deckQ γ Q) (deckIndex γ i) = O γ (y Q i)) ∧
        (∀ C, C ∈ children Q → deckQ γ C ∈ children (deckQ γ Q))) ∧
      ∃ (ε R : ℕ → ℝ),
        let edge := fun (P : Option (Finset I)) (C : Finset I) =>
          match P with
          | none => C = Finset.univ ∧ C.Nonempty
          | some Q => Q.Nonempty ∧ C ∈ children Q
        let parentScale := fun (P : Option (Finset I)) (n : ℕ) =>
          match P with
          | none => (1 : ℝ)
          | some Q => r Q (subseq n)
        let parentCenter := fun (P : Option (Finset I)) (n : ℕ) =>
          match P with
          | none => basePoint
          | some Q => b Q (subseq n)
        let parentLimit := fun (P : Option (Finset I)) (i : I) =>
          match P with
          | none => (0 : EuclideanSpace ℝ (Fin 4))
          | some Q => y Q i
        let movingCenter := fun (C : Finset I) (n : ℕ) => b C (subseq n)
        let inner := fun (C : Finset I) (n : ℕ) => R n * r C (subseq n)
        let outer := fun (P : Option (Finset I)) (n : ℕ) => ε n * parentScale P n
        let c := Real.exp 1
        let valid := fun (P : Option (Finset I)) (C : Finset I) (n : ℕ) (s : ℝ) =>
          0 < s ∧ inner C n ≤ s / c ∧ s * c ≤ outer P n
        let band := fun (C : Finset I) (n : ℕ) (s : ℝ) =>
          Metric.ball (movingCenter C n) (s * c) \ Metric.ball (movingCenter C n) (s / c)
        let normalizeAt := fun (C : Finset I) (n : ℕ) (s : ℝ)
            (z : EuclideanSpace ℝ (Fin 4)) => s⁻¹ • (z - movingCenter C n)
        let standardBand : Set (EuclideanSpace ℝ (Fin 4)) :=
          Metric.ball 0 c \ Metric.ball 0 c⁻¹
        let energy := fun (C : Finset I) (n : ℕ) (s : ℝ) => ((μ (subseq n)) (band C n s)).toReal
        let windowSup := fun (P : Option (Finset I)) (C : Finset I) (n : ℕ) =>
          sSup ({0} ∪ (energy C n) '' {s | valid P C n s})
        (∀ n, 0 < ε n ∧ 0 < R n) ∧
        Tendsto ε atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
        (∀ P C, edge P C →
          (∀ i ∈ C, Tendsto (fun n =>
            dist ((parentScale P n)⁻¹ • (movingCenter C n - parentCenter P n))
              (parentLimit P i) / ε n) atTop (𝓝 0)) ∧
          Tendsto (fun n => inner C n / outer P n) atTop (𝓝 0) ∧
          (∀ᶠ n in atTop, ∃ s, valid P C n s) ∧
          (∀ i ∈ C, ∀ᶠ n in atTop,
            parentCenter P n + parentScale P n • parentLimit P i ∈
              Metric.ball (movingCenter C n) (outer P n)) ∧
          (∀ n s, valid P C n s →
            MeasurableSet (band C n s) ∧
            band C n s ⊆ Metric.ball (movingCenter C n) (outer P n) \
              Metric.ball (movingCenter C n) (inner C n) ∧
            normalizeAt C n s ⁻¹' standardBand = band C n s ∧
            (Measure.map (normalizeAt C n s) (μ (subseq n))) standardBand =
              (μ (subseq n)) (band C n s)) ∧
          (∀ n, 0 ≤ windowSup P C n ∧ windowSup P C n ≤ E) ∧
          (¬ Tendsto (windowSup P C) atTop (𝓝 0) →
            ∃ (η : ℝ) (κ : ℕ → ℕ) (s : ℕ → ℝ), 0 < η ∧ StrictMono κ ∧
              StrictMono (subseq ∘ κ) ∧
              (∀ n, valid P C (κ n) (s n) ∧
                ENNReal.ofReal η ≤
                  (Measure.map (normalizeAt C (κ n) (s n)) (μ (subseq (κ n)))) standardBand) ∧
              Tendsto (fun n => s n / r C (subseq (κ n))) atTop atTop ∧
              Tendsto (fun n => s n / parentScale P (κ n)) atTop (𝓝 0) ∧
              let V := EuclideanSpace ℝ (Fin 4)
              let H : Set V := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
              let Kwin : Set V := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
              let raw := fun n => Measure.map (normalizeAt C (κ n) (s n)) (μ (subseq (κ n)))
              ∃ (m : ℕ → FiniteMeasure V) (κ₂ : ℕ → ℕ) (limitMeasure : FiniteMeasure V),
                StrictMono κ₂ ∧ StrictMono (subseq ∘ κ ∘ κ₂) ∧
                (∀ n, (m n : Measure V) = (raw n).restrict Kwin) ∧
                Tendsto (m ∘ κ₂) atTop (𝓝 limitMeasure) ∧
                (limitMeasure : Measure V) Kwinᶜ = 0 ∧
                (limitMeasure : Measure V) Set.univ ≤ ENNReal.ofReal E ∧
                ENNReal.ofReal η ≤ (limitMeasure : Measure V) H ∧
                ∀ δ : ℝ, 0 < δ →
                  ∃ atoms : Finset V,
                    (∀ x, x ∈ atoms ↔ x ∈ H ∧ ENNReal.ofReal δ ≤ (limitMeasure : Measure V) {x}) ∧
                    (∀ x ∈ H, x ∉ atoms → ∃ r > 0,
                      Metric.closedBall x r ⊆ interior Kwin ∧
                      (limitMeasure : Measure V) (Metric.closedBall x r) < ENNReal.ofReal δ ∧
                      ∀ᶠ n in atTop, (m (κ₂ n) : Measure V) (Metric.closedBall x r) < ENNReal.ofReal δ) ∧
                    (∀ ε : ℝ, 0 < ε →
                      ∃ (r ρ : V → ℝ) (good : Finset V),
                        let removed := ⋃ x ∈ atoms, Metric.ball x (r x)
                        let residual := H \ removed
                        (∀ x ∈ atoms, 0 < r x ∧ r x < ε ∧
                          Metric.closedBall x (r x) ⊆ interior Kwin ∧
                          (limitMeasure : Measure V) {x} ≤
                            (limitMeasure : Measure V) (H ∩ Metric.ball x (r x)) ∧
                          (limitMeasure : Measure V) (H ∩ Metric.ball x (r x)) ≤
                            (limitMeasure : Measure V) {x} + ENNReal.ofReal ε) ∧
                        (∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y →
                          Disjoint (Metric.closedBall x (r x)) (Metric.closedBall y (r y))) ∧
                        IsCompact residual ∧
                        (∀ y ∈ good, y ∈ residual ∧ 0 < ρ y ∧ ρ y < ε ∧
                          Metric.closedBall y (ρ y) ⊆ interior Kwin ∧
                          Disjoint (Metric.closedBall y (ρ y)) (↑atoms : Set V) ∧
                          (limitMeasure : Measure V) (Metric.closedBall y (ρ y)) < ENNReal.ofReal δ) ∧
                        residual ⊆ ⋃ y ∈ good, Metric.ball y (ρ y) ∧
                        (∀ᶠ n in atTop, ∀ y ∈ good,
                          (m (κ₂ n) : Measure V) (Metric.closedBall y (ρ y)) < ENNReal.ofReal δ) ∧
                        (∀ n y, y ∈ good →
                          let k := κ₂ n
                          let p := movingCenter C (κ k) + s k • y
                          let t := s k * ρ y
                          0 < t ∧ t / s k < ε ∧
                          normalizeAt C (κ k) (s k) ⁻¹' Metric.closedBall y (ρ y) =
                            Metric.closedBall p t ∧
                          (m k : Measure V) (Metric.closedBall y (ρ y)) =
                            μ (subseq (κ k)) (Metric.closedBall p t)) ∧
                        (limitMeasure : Measure V) H =
                          (limitMeasure : Measure V) residual +
                            ∑ x ∈ atoms, (limitMeasure : Measure V) (H ∩ Metric.ball x (r x)) ∧
                        BufferedOriginalResidualCover residual Kwin good ρ
                          (limitMeasure : Measure V) (fun n => (m (κ₂ n) : Measure V))
                          (fun n => μ (subseq (κ (κ₂ n))))
                          (fun n => movingCenter C (κ (κ₂ n))) (fun n => s (κ₂ n)) δ ε) ∧
                    ((atoms.Nonempty ∧
                      ∃ (κ₃ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono κ₃ ∧
                        StrictMono (subseq ∘ κ ∘ κ₂ ∘ κ₃) ∧ Tendsto τ atTop (𝓝 0) ∧
                        (∀ n, 0 < τ n) ∧
                        (∀ n x, x ∈ atoms →
                          let k := κ₂ (κ₃ n)
                          let q := movingCenter C (κ k) + s k • x
                          let ρ := s k * τ n
                          Metric.ball x (τ n) ⊆ Kwin ∧ 0 < ρ ∧
                          dist q (movingCenter C (κ k)) = s k * ‖x‖ ∧
                          normalizeAt C (κ k) (s k) ⁻¹' Metric.ball x (τ n) = Metric.ball q ρ ∧
                          (m k : Measure V) (Metric.ball x (τ n)) = μ (subseq (κ k)) (Metric.ball q ρ) ∧
                          ENNReal.ofReal (δ / 2) ≤ μ (subseq (κ k)) (Metric.ball q ρ)) ∧
                        (∀ᶠ n in atTop, ∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y →
                          let k := κ₂ (κ₃ n)
                          Disjoint (Metric.ball (movingCenter C (κ k) + s k • x) (s k * τ n))
                            (Metric.ball (movingCenter C (κ k) + s k • y) (s k * τ n))) ∧
                        Tendsto (fun n => (s (κ₂ (κ₃ n)) * τ n) / s (κ₂ (κ₃ n))) atTop (𝓝 0))
                    ∨ (atoms = ∅ ∧ ∃ x ∈ H, ∃ r > 0,
                        Metric.closedBall x r ⊆ interior Kwin ∧
                        0 < (limitMeasure : Measure V) (Metric.ball x r) ∧
                        (limitMeasure : Measure V) (Metric.closedBall x r) < ENNReal.ofReal δ ∧
                        (∀ᶠ n in atTop, 0 < (m (κ₂ n) : Measure V) (Metric.ball x r) ∧
                          (m (κ₂ n) : Measure V) (Metric.closedBall x r) < ENNReal.ofReal δ))))) ∧
        (∀ Q, Q.Nonempty → ∀ᶠ n in atTop, ∀ C ∈ children Q, ∀ D ∈ children Q, C ≠ D →
          Disjoint (Metric.ball (movingCenter C n) (outer (some Q) n))
            (Metric.ball (movingCenter D n) (outer (some Q) n))) ∧
        (∀ γ P C, edge P C → ∀ n s, valid P C n s →
          edge (P.map (deckQ γ)) (deckQ γ C) ∧
          valid (P.map (deckQ γ)) (deckQ γ C) n s ∧
          (O γ) '' band C n s = band (deckQ γ C) n s ∧
          ∀ z, normalizeAt (deckQ γ C) n s (O γ z) = O γ (normalizeAt C n s z))
) := by
  intro I J _ _ _ _ ν ell _ E μ e axis physical center radius basePoint deckIndex
    hν hE hMass hFloor hProtected hFibers hRadius hBase hSeparated hDeckOne hDeckMul hDeck
  classical
  obtain ⟨hJ, hI, hProtectedSum, O, subseq, r, b, limRadius, y, children,
      hSubseq, hOriginal, hOne, hMul, hLiftOne, hLiftMul, hParents, hDeckParents,
      ε, R, hCutPos, hε, hR, hEach, hSiblings, hDeckCover⟩ :=
    OriginalSeparatorAtomsAndResidualHaveTheirActualPhysicalBallCover.the_same_separator_atom_excisions_have_their_actual_good_physical_ball_cover
      I J ν ell E μ e axis physical center radius basePoint deckIndex
      hν hE hMass hFloor hProtected hFibers hRadius hBase hSeparated hDeckOne hDeckMul hDeck
  refine ⟨hJ, hI, hProtectedSum, O, subseq, r, b, limRadius, y, children,
    hSubseq, hOriginal, hOne, hMul, hLiftOne, hLiftMul, hParents, hDeckParents,
    ε, R, hCutPos, hε, hR, ?_, hSiblings, hDeckCover⟩
  intro P C hEdge
  obtain ⟨hError, hRatio, hValidEventually, hExcision, hBand, hSup, hExist⟩ := hEach P C hEdge
  refine ⟨hError, hRatio, hValidEventually, hExcision, hBand, hSup, ?_⟩
  intro hFail
  obtain ⟨η, κ, s, hη, hκ, hSubκ, hs, hChild, hPar, m, κ₂, L, hκ₂, hSubκ₂,
      hM, hL, hSupp, hBound, hPositive, hThreshold⟩ := hExist hFail
  refine ⟨η, κ, s, hη, hκ, hSubκ, hs, hChild, hPar, m, κ₂, L, hκ₂, hSubκ₂,
    hM, hL, hSupp, hBound, hPositive, ?_⟩
  intro δ hδ
  obtain ⟨atoms, hAtoms, hNonatom, hOldExcision, hBranches⟩ := hThreshold δ hδ
  refine ⟨atoms, hAtoms, hNonatom, ?_, hBranches⟩
  intro ε' hε'
  obtain ⟨rA, ρ, good, hrA, hDis, hW, hGood, hCover, hEventually, hPhys, hSplit⟩ :=
    hOldExcision ε' hε'
  refine ⟨rA, ρ, good, hrA, hDis, hW, hGood, hCover, hEventually, hPhys, hSplit, ?_⟩
  let c := Real.exp 1
  let H : Set Ambient193 := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
  let Kwin : Set Ambient193 := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
  let residual := H \ ⋃ x ∈ atoms, Metric.ball x (rA x)
  refine d193_buffered_from_actual_old_cover residual Kwin good ρ (L : Measure Ambient193)
    (fun n => (m (κ₂ n) : Measure Ambient193)) (fun n => μ (subseq (κ (κ₂ n))))
    (fun n => b C (subseq (κ (κ₂ n)))) (fun n => s (κ₂ n)) δ ε'
    hW hδ hε' ?_ hCover hEventually (fun n => (hs (κ₂ n)).1.1) (fun n => hM (κ₂ n))
  intro x hx
  obtain ⟨_, _, _, hIn, _, hSmall⟩ := hGood x hx
  exact ⟨hIn, hSmall⟩

end KnotHolonomy.ProofExecution20261113.OriginalSeparatorResidualHasItsBufferedPhysicalGoodCharts
