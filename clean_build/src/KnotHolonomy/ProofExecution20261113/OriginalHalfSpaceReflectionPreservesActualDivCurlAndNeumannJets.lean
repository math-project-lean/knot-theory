import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets


#eval IO.eprintln "B953:START:NOT_PASS"

private abbrev X := S4StereographicMetric.E4
private abbrev coords := Fin 4 → ℝ
private abbrev vol : Measure X := volume
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev height (x : X) : ℝ := x n
private abbrev P : Set X := {x | 0 ≤ height x}
private abbrev Ppos : Set X := {x | 0 < height x}
private abbrev sign (i : Fin 4) : ℝ := if i = n then -1 else 1

private abbrev coord : X ≃L[ℝ] coords :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

private abbrev heightL : X →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 4 => ℝ) n

private theorem height_inner (x : X) : inner ℝ x (b n) = height x := by
  simp only [S4StereographicMetric.basis, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, one_mul]

private theorem measurable_P : MeasurableSet P :=
  measurableSet_le measurable_const heightL.continuous.measurable

private theorem measurable_Ppos : MeasurableSet Ppos :=
  measurableSet_lt measurable_const heightL.continuous.measurable

private def reflectL : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - (2 : ℝ) • heightL.smulRight (b n)

private abbrev R (x : X) : X := reflectL x

private theorem reflect_value (x : X) : R x = x - (2 * height x) • b n := by
  change x - (2 : ℝ) • (height x • b n) = _
  rw [smul_smul]

private theorem reflect_coord (x : X) (i : Fin 4) : R x i = sign i * x i := by
  rw [reflect_value]
  change x i - (2 * height x) * b n i = _
  by_cases hi : i = n
  · subst i
    simp [sign, S4StereographicMetric.basis, EuclideanSpace.single, height]
    ring
  · simp [sign, hi, S4StereographicMetric.basis, EuclideanSpace.single]

private theorem reflect_height (x : X) : height (R x) = -height x := by
  simpa [height, sign] using reflect_coord x n

private theorem sign_sq (i : Fin 4) : sign i * sign i = 1 := by
  by_cases h : i = n <;> simp [sign, h]

private theorem reflect_invol (x : X) : R (R x) = x := by
  ext i
  rw [reflect_coord, reflect_coord, ← mul_assoc, sign_sq, one_mul]

private theorem reflect_basis (i : Fin 4) : R (b i) = sign i • b i := by
  ext k
  rw [reflect_coord]
  change sign k * (b i k) = sign i * (b i k)
  by_cases hk : i = k
  · subst k
    rfl
  · simp [S4StereographicMetric.basis, EuclideanSpace.single, Ne.symm hk]

private def reflectIso : X ≃ₗᵢ[ℝ] X where
  toFun := R
  invFun := R
  left_inv := reflect_invol
  right_inv := reflect_invol
  map_add' := reflectL.map_add
  map_smul' := reflectL.map_smul
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change (R x i) ^ 2 = (x i) ^ 2
    rw [reflect_coord, mul_pow, pow_two (sign i), sign_sq, one_mul]

private theorem reflect_preserves : MeasurePreserving R vol vol :=
  reflectIso.measurePreserving

private theorem plane_null : vol {x | height x = 0} = 0 := by
  have hPres : MeasurePreserving coord vol (volume : Measure coords) :=
    PiLp.volume_preserving_ofLp (Fin 4)
  have hm : MeasurableSet {z : coords | z n = 0} :=
    measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  have hPlane : (volume : Measure coords) {z : coords | z n = 0} = 0 :=
    MeasureTheory.Measure.pi_hyperplane (fun _ : Fin 4 => (volume : Measure ℝ)) n 0
  exact (hPres.measure_preimage hm.nullMeasurableSet).trans hPlane

private theorem reflect_half : MeasurePreserving R (vol.restrict Pᶜ) (vol.restrict P) := by
  have hPre : R ⁻¹' Ppos = Pᶜ := by
    ext x
    change (0 < height (R x)) ↔ ¬0 ≤ height x
    rw [reflect_height, neg_pos, not_le]
  have hSame : Ppos =ᵐ[vol] P := by
    have hNot : ∀ᵐ x ∂vol, height x ≠ 0 := ae_iff.mpr (by simpa only [not_ne_iff] using plane_null)
    filter_upwards [hNot] with x hx
    apply propext
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hx)⟩
  rw [← Measure.restrict_congr_set hSame, ← hPre]
  exact reflect_preserves.restrict_preimage measurable_Ppos

private def extend (η : ℝ) (f : X → ℝ) (x : X) : ℝ := by
  classical
  exact if x ∈ P then f x else η * f (R x)

private theorem extend_pos (η : ℝ) (f : X → ℝ) {x : X} (hx : x ∈ P) :
    extend η f x = f x := by simp [extend, hx]

private theorem extend_neg (η : ℝ) (f : X → ℝ) {x : X} (hx : x ∉ P) :
    extend η f x = η * f (R x) := by simp [extend, hx]

private theorem norm_reflection (η : ℝ) (hη : η = 1 ∨ η = -1) (g : X → ℝ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (hpTop : p ≠ ⊤) (hgM : AEStronglyMeasurable g vol)
    (hg : MemLp g p (vol.restrict P)) :
    MemLp (extend η g) p vol ∧
      eLpNorm (extend η g) p vol = (2 : ℝ≥0∞) ^ (p.toReal)⁻¹ * eLpNorm g p (vol.restrict P) := by
  classical
  have hNeg : AEStronglyMeasurable (fun x => η * g (R x)) (vol.restrict Pᶜ) :=
    (hgM.comp_measurePreserving reflect_preserves).const_mul η |>.restrict
  have hMeas : AEStronglyMeasurable (extend η g) vol :=
    hgM.restrict.piecewise measurable_P hNeg
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  let I : ℝ≥0∞ := ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂(vol.restrict P)
  have hPieces : (∫⁻ x, ‖extend η g x‖ₑ ^ p.toReal ∂vol) = 2 * I := by
    calc
      _ = (∫⁻ x, ‖extend η g x‖ₑ ^ p.toReal ∂(vol.restrict P)) +
          (∫⁻ x, ‖extend η g x‖ₑ ^ p.toReal ∂(vol.restrict Pᶜ)) := by
        rw [← lintegral_add_measure, Measure.restrict_add_restrict_compl measurable_P]
      _ = I + I := by
        congr 1
        · exact lintegral_congr_ae ((ae_restrict_mem measurable_P).mono fun x hx =>
            congrArg (fun q : ℝ => ‖q‖ₑ ^ p.toReal) (extend_pos η g hx))
        · calc
            _ = ∫⁻ x, ‖g (R x)‖ₑ ^ p.toReal ∂(vol.restrict Pᶜ) := by
              apply lintegral_congr_ae
              filter_upwards [ae_restrict_mem measurable_P.compl] with x hx
              rw [extend_neg η g hx]
              rcases hη with rfl | rfl <;> simp
            _ = I := reflect_half.lintegral_comp_emb reflectIso.toHomeomorph.measurableEmbedding
              (fun x => ‖g x‖ₑ ^ p.toReal)
      _ = _ := (two_mul I).symm
  have hI : I < ⊤ :=
    lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpTop hg.eLpNorm_lt_top
  have hFinite : eLpNorm (extend η g) p vol < ⊤ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hpTop hMeas).2
    rw [hPieces]
    exact ENNReal.mul_lt_top (by norm_num) hI
  refine ⟨memLp_iff.mpr hFinite, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpTop hMeas,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpTop hg.aestronglyMeasurable, hPieces,
    one_div, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr ENNReal.toReal_nonneg)]

#eval IO.eprintln "B953:ACTUAL_REFLECTION_AND_LP:NOT_PASS"

private abbrev dir (f : X → ℝ) (i : Fin 4) (x : X) : ℝ := fderiv ℝ f x (b i)

private theorem dir_continuous {f : X → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 4) :
    Continuous (dir f i) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private abbrev Pcoord : Set coords := {z | 0 ≤ z n}

private theorem half_direction_zero (f : X → ℝ) (hf : ContDiff ℝ 1 f)
    (hfC : HasCompactSupport f) (i : Fin 4)
    (hBoundary : i = n → ∀ x : X, height x = 0 → f x = 0) :
    (∫ x in P, dir f i x ∂vol) = 0 := by
  let g : coords → ℝ := f ∘ coord.symm
  let e : coords := Pi.single i 1
  let gD := fun z : coords => fderiv ℝ g z e
  have hg : ContDiff ℝ 1 g := hf.comp coord.symm.contDiff
  have hgC : HasCompactSupport g := hfC.comp_homeomorph coord.symm.toHomeomorph
  have hPres : MeasurePreserving coord.symm (volume : Measure coords) vol :=
    PiLp.volume_preserving_toLp (Fin 4)
  have hRes : MeasurePreserving coord.symm ((volume : Measure coords).restrict Pcoord)
      (vol.restrict P) :=
    hPres.restrict_preimage measurable_P
  have hRead (z : coords) : dir f i (coord.symm z) = gD z := by
    have hd := ((hf.differentiable one_ne_zero _).hasFDerivAt.comp z
      coord.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    exact (congrArg (fun D : coords →L[ℝ] ℝ => D e) hd).symm
  have hTransfer : (∫ x in P, dir f i x ∂vol) =
      (∫ z in Pcoord, gD z) := by
    rw [← hRes.integral_comp coord.symm.toHomeomorph.measurableEmbedding (dir f i)]
    exact integral_congr_ae (Eventually.of_forall hRead)
  rw [hTransfer]
  obtain ⟨M, hM, hBound⟩ := hgC.isCompact.isBounded.subset_ball_lt 0 (0 : coords)
  let lo : coords := fun k => if k = n then 0 else -M
  let hi : coords := fun _ => M
  have hLoHi : lo ≤ hi := fun k => by
    by_cases hk : k = n <;> simp [lo, hi, hk, hM.le, neg_le_self hM.le]
  have hAbs (z : coords) (hz : z ∈ tsupport g) (k : Fin 4) : |z k| < M := by
    calc
      |z k| = dist (z k) ((0 : coords) k) := by simp
      _ ≤ dist z 0 := dist_le_pi_dist z 0 k
      _ < M := hBound hz
  have hBoxHalf : Icc lo hi ⊆ Pcoord := by
    intro z hz
    simpa [lo, Pcoord] using hz.1 n
  have hBoxSupp (z : coords) (hzP : z ∈ Pcoord) (hz : z ∈ tsupport g) : z ∈ Icc lo hi := by
    refine ⟨fun k => ?_, fun k => (abs_lt.mp (hAbs z hz k)).2.le⟩
    by_cases hk : k = n
    · subst k
      simpa [lo, Pcoord] using hzP
    · simpa [lo, hk] using (abs_lt.mp (hAbs z hz k)).1.le
  have hPC : MeasurableSet Pcoord := measurableSet_le measurable_const (measurable_pi_apply n)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hPC hBoxHalf
    (fun z hz => by
      have hn : z ∉ tsupport g := fun hgS => hz.2 (hBoxSupp z hz.1 hgS)
      simp only [gD, fderiv_of_notMem_tsupport ℝ hn, zero_apply])]
  let L : ℝ →L[ℝ] coords := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  let W : coords → coords := L ∘ g
  have hW : ContDiff ℝ 1 W := L.contDiff.comp hg
  have hEval (z : coords) (k : Fin 4) : W z k = if k = i then g z else 0 := by
    change g z * e k = _
    by_cases hk : k = i <;> simp [e, hk]
  have hDiv (z : coords) : (∑ k : Fin 4, fderiv ℝ W z (Pi.single k 1) k) = gD z := by
    have hd := (L.hasFDerivAt.comp z (hg.differentiable one_ne_zero z).hasFDerivAt).fderiv
    change (∑ k : Fin 4, fderiv ℝ (L ∘ g) z (Pi.single k 1) k) = _
    rw [hd]
    have hTerm (k : Fin 4) :
        ((L.comp (fderiv ℝ g z)) (Pi.single k 1)) k =
          if k = i then gD z else 0 := by
      change fderiv ℝ g z (Pi.single k 1) * e k = _
      by_cases hk : k = i
      · subst k
        simp [e, gD]
      · simp [e, hk]
    simp only [hTerm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hGD : Continuous gD := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hInt : IntegrableOn (fun z : coords => ∑ k : Fin 4,
      fderiv ℝ W z (Pi.single k 1) k) (Icc lo hi) := by
    simp only [hDiv]
    exact hGD.continuousOn.integrableOn_compact isCompact_Icc
  have hStokes := integral_divergence_of_hasFDerivAt_off_countable (n := 3) lo hi hLoHi W
    (fderiv ℝ W) ∅ Set.countable_empty hW.continuous.continuousOn
    (fun z _ => (hW.differentiable one_ne_zero z).hasFDerivAt) hInt
  have hFar (k : Fin 4) (a : ℝ) (z : Fin 3 → ℝ) (ha : |a| = M) :
      g (Fin.insertNth k a z) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hIn
    have hx := hAbs _ hIn k
    rw [Fin.insertNth_apply_same, ha] at hx
    exact (lt_irrefl _) hx
  have hTop (k : Fin 4) (z : Fin 3 → ℝ) : W (Fin.insertNth k (hi k) z) k = 0 := by
    rw [hEval]
    by_cases hk : k = i
    · simp [hk, hFar i M z (abs_of_pos hM), hi]
    · simp [hk]
  have hBottom (k : Fin 4) (z : Fin 3 → ℝ) : W (Fin.insertNth k (lo k) z) k = 0 := by
    rw [hEval]
    by_cases hk : k = i
    · subst k
      simp only [ite_true]
      by_cases hn : i = n
      · let z₀ : coords := Fin.insertNth i (lo i) z
        have hz₀ : height (coord.symm z₀) = 0 := by
          change z₀ n = 0
          subst i
          simp [z₀, lo]
        exact hBoundary hn (coord.symm z₀) hz₀
      · simpa [lo, hn] using hFar i (-M) z (by rw [abs_neg, abs_of_pos hM])
    · simp [hk]
  have hGoal : (∫ z in Icc lo hi, (∑ k : Fin 4, fderiv ℝ W z (Pi.single k 1) k)) = 0 := by
    rw [hStokes]
    simp only [hTop, hBottom, integral_zero, sub_self, Finset.sum_const_zero]
  simpa only [hDiv] using hGoal

#eval IO.eprintln "B953:HALF_BOX_BOUNDARY:NOT_PASS"

private theorem extend_support (η : ℝ) {f : X → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (extend η f) := by
  have hfR : HasCompactSupport (f ∘ R) := hf.comp_homeomorph reflectIso.toHomeomorph
  apply (hf.isCompact.union hfR.isCompact).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _ |>.union (isClosed_tsupport _))
  intro x hx
  by_contra hOutside
  have h₁ : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hOutside (Or.inl h))
  have h₂ : f (R x) = 0 := image_eq_zero_of_notMem_tsupport
    (f := f ∘ R) (fun h => hOutside (Or.inr h))
  by_cases hP : x ∈ P
  · exact hx ((extend_pos η f hP).trans h₁)
  · exact hx (by rw [extend_neg η f hP, h₂, mul_zero])

private theorem pairing_reflection (η : ℝ) {a ψ : X → ℝ} (ha : Continuous a)
    (hψ : Continuous ψ) (hψC : HasCompactSupport ψ) :
    Integrable (fun x => extend η a x * ψ x) vol ∧
      (∫ x, extend η a x * ψ x ∂vol) =
        ∫ x in P, a x * (ψ x + η * ψ (R x)) ∂vol := by
  classical
  let left : X → ℝ := fun x => a x * ψ x
  let right : X → ℝ := fun x => η * a (R x) * ψ x
  let transported : X → ℝ := fun x => a x * (η * ψ (R x))
  have hLeft : Integrable left vol := (ha.mul hψ).integrable_of_hasCompactSupport hψC.mul_left
  have hRight : Integrable right vol :=
    ((continuous_const.mul (ha.comp reflectL.continuous)).mul hψ).integrable_of_hasCompactSupport
      hψC.mul_left
  have hInt : Integrable (fun x => extend η a x * ψ x) vol := by
    apply (Integrable.piecewise measurable_P hLeft.restrict hRight.restrict).congr
    filter_upwards with x
    by_cases hx : x ∈ P
    · simp [hx, left, extend]
    · simp [hx, right, extend]
  have hTransport : Integrable transported (vol.restrict P) := by
    have hComp : Integrable (transported ∘ R) (vol.restrict Pᶜ) :=
      hRight.restrict.congr (Eventually.of_forall fun x => by
        change η * a (R x) * ψ x = a (R x) * (η * ψ (R (R x)))
        rw [reflect_invol]
        ring)
    exact (reflect_half.integrable_comp_emb reflectIso.toHomeomorph.measurableEmbedding).mp hComp
  refine ⟨hInt, ?_⟩
  calc
    _ = (∫ x in P, extend η a x * ψ x ∂vol) +
        (∫ x in Pᶜ, extend η a x * ψ x ∂vol) := by
      rw [← integral_add_measure hInt.restrict hInt.restrict,
        Measure.restrict_add_restrict_compl measurable_P]
    _ = (∫ x in P, left x ∂vol) + (∫ x in Pᶜ, right x ∂vol) := by
      congr 1
      · exact integral_congr_ae ((ae_restrict_mem measurable_P).mono fun x hx =>
          congrArg (· * ψ x) (extend_pos η a hx))
      · exact integral_congr_ae ((ae_restrict_mem measurable_P.compl).mono fun x hx =>
          congrArg (· * ψ x) (extend_neg η a hx))
    _ = (∫ x in P, left x ∂vol) + (∫ x in P, transported x ∂vol) := by
      congr 1
      calc
        _ = ∫ x in Pᶜ, transported (R x) ∂vol := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by
            change η * a (R x) * ψ x = a (R x) * (η * ψ (R (R x)))
            rw [reflect_invol]
            ring
        _ = _ := reflect_half.integral_comp reflectIso.toHomeomorph.measurableEmbedding transported
    _ = _ := by
      rw [← integral_add hLeft.restrict hTransport]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (mul_add (a x) (ψ x) (η * ψ (R x))).symm

private def Weak (f g : X → ℝ) (i : Fin 4) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x => g x * φ x) vol ∧ Integrable (fun x => f x * dir φ i x) vol ∧
    (∫ x, g x * φ x ∂vol) = -(∫ x, f x * dir φ i x ∂vol)

private theorem reflect_on_plane (x : X) (hx : height x = 0) : R x = x := by
  simp [reflect_value, hx]

private theorem derivative_fold {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ) (η : ℝ) (i : Fin 4) (x : X) :
    dir (fun y => φ y + (η * sign i) * φ (R y)) i x =
      dir φ i x + η * dir φ i (R x) := by
  have h₁ := (hφ.differentiable one_ne_zero x).hasFDerivAt
  have h₂ := ((hφ.differentiable one_ne_zero (R x)).hasFDerivAt.comp x reflectL.hasFDerivAt)
  have hD := (h₁.add (h₂.const_mul (η * sign i))).fderiv
  have hD' := congrArg (fun L : X →L[ℝ] ℝ => L (b i)) hD
  change dir (fun y => φ y + (η * sign i) * φ (R y)) i x =
    dir φ i x + (η * sign i) * fderiv ℝ φ (R x) (R (b i)) at hD'
  rw [hD', reflect_basis, map_smul, smul_eq_mul, mul_assoc, ← mul_assoc (sign i) (sign i),
    sign_sq, one_mul]

private theorem derivative_product {a b₀ : X → ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b₀) (i : Fin 4) (x : X) :
    dir (fun y => a y * b₀ y) i x = dir a i x * b₀ x + a x * dir b₀ i x := by
  have h := congrArg (fun L : X →L[ℝ] ℝ => L (b i))
    (((ha.differentiable one_ne_zero x).hasFDerivAt.mul (hb.differentiable one_ne_zero x).hasFDerivAt).fderiv)
  change dir (fun y => a y * b₀ y) i x = a x * dir b₀ i x + b₀ x * dir a i x at h
  rw [h]
  ring

private theorem weak_extension (η : ℝ) (f : X → ℝ)
    (hf : ContDiff ℝ 1 f) (hfC : HasCompactSupport f)
    (hBoundary : ∀ x : X, height x = 0 → η * f x = f x) (i : Fin 4) :
    Weak (extend η f) (extend (η * sign i) (dir f i)) i := by
  intro φ hφ hφC
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  obtain ⟨hL, hLVal⟩ := pairing_reflection (η * sign i) (dir_continuous hf i) hφ.continuous hφC
  obtain ⟨hR, hRVal⟩ := pairing_reflection η hf.continuous (dir_continuous hφ₁ i)
    (hφC.fderiv_apply ℝ (b i))
  let fold : X → ℝ := fun x => φ x + (η * sign i) * φ (R x)
  let source : X → ℝ := fun x => f x * fold x
  have hFold : ContDiff ℝ 1 fold :=
    hφ₁.add (contDiff_const.mul (hφ₁.comp reflectL.contDiff))
  have hSource : ContDiff ℝ 1 source := hf.mul hFold
  have hSourceC : HasCompactSupport source := hfC.mul_right
  have hZero (hi : i = n) (x : X) (hx : height x = 0) : source x = 0 := by
    change f x * (φ x + (η * sign i) * φ (R x)) = 0
    rw [reflect_on_plane x hx, hi]
    have hSign : sign n = -1 := by simp [sign]
    rw [hSign]
    calc
      _ = (f x - η * f x) * φ x := by ring
      _ = 0 := by rw [hBoundary x hx, sub_self, zero_mul]
  have hFlat := half_direction_zero source hSource hSourceC i hZero
  let l : X → ℝ := fun x => dir f i x * fold x
  let r : X → ℝ := fun x => f x * (dir φ i x + η * dir φ i (R x))
  have hl : Integrable l vol :=
    ((dir_continuous hf i).mul hFold.continuous).integrable_of_hasCompactSupport
      (hfC.fderiv_apply ℝ (b i)).mul_right
  have hr : Integrable r vol :=
    (hf.continuous.mul ((dir_continuous hφ₁ i).add
      (continuous_const.mul ((dir_continuous hφ₁ i).comp reflectL.continuous))))
      |>.integrable_of_hasCompactSupport hfC.mul_right
  have hSum : (∫ x in P, l x ∂vol) + (∫ x in P, r x ∂vol) = 0 := by
    rw [← integral_add hl.restrict hr.restrict]
    calc
      _ = ∫ x in P, dir source i x ∂vol := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change l x + r x = dir (fun y => f y * fold y) i x
          rw [derivative_product hf hFold, show dir fold i x = _ from derivative_fold hφ₁ η i x]
      _ = 0 := hFlat
  refine ⟨hL, hR, ?_⟩
  rw [hLVal, hRVal]
  change (∫ x in P, l x ∂vol) = -(∫ x in P, r x ∂vol)
  linarith only [hSum]

#eval IO.eprintln "B953:WEAK_REFLECTION:NOT_PASS"

private theorem sign_compatible {f : X → ℝ}
    (hNormal : ∀ x : X, height x = 0 → f x = 0) :
    ∀ x : X, height x = 0 → sign n * f x = f x := by
  intro x hx
  rw [hNormal x hx, mul_zero]

private theorem divergence_parity (J : Fin 4 → X → ℝ) (x : X) :
    (∑ i : Fin 4, extend (sign i * sign i) (J i) x) =
      extend 1 (fun y => ∑ i : Fin 4, J i y) x := by
  simp only [sign_sq]
  by_cases hx : x ∈ P <;> simp [extend, hx]

private theorem curl_parity (a b₀ : X → ℝ) (i j : Fin 4) (x : X) :
    extend (sign j * sign i) a x - extend (sign i * sign j) b₀ x =
      extend (sign i * sign j) (fun y => a y - b₀ y) x := by
  by_cases hx : x ∈ P
  · simp [extend, hx]
  · simp [extend, hx, mul_comm (sign j) (sign i), mul_sub]

private theorem d_c1 {u : X → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin 4) :
    ContDiff ℝ 1 (dir u i) :=
  (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp (hu.fderiv_right (by norm_num))

private theorem neumann_jets (u : X → ℝ) (hu : ContDiff ℝ 2 u) (huC : HasCompactSupport u)
    (hNormal : ∀ x : X, height x = 0 → dir u n x = 0) :
    (∀ i : Fin 4, Weak (extend 1 u) (extend (sign i) (dir u i)) i) ∧
    (∀ i j : Fin 4, Weak (extend (sign i) (dir u i))
      (extend (sign i * sign j) (dir (dir u i) j)) j) ∧
    ∀ x : X, (∑ i : Fin 4, extend (sign i * sign i) (dir (dir u i) i) x) =
      extend 1 (fun y => ∑ i : Fin 4, dir (dir u i) i y) x := by
  refine ⟨?_, ?_, divergence_parity (fun i => dir (dir u i) i)⟩
  · intro i
    simpa only [one_mul] using weak_extension 1 u (hu.of_le (by norm_num)) huC
      (fun _ _ => one_mul _) i
  · intro i j
    apply weak_extension (sign i) (dir u i) (d_c1 hu i) (huC.fderiv_apply ℝ (b i)) _ j
    by_cases hi : i = n
    · subst i
      exact sign_compatible hNormal
    · intro x _
      simp [sign, hi]

private theorem one_form_jets (v : Fin 4 → X → ℝ)
    (hv : ∀ i, ContDiff ℝ 1 (v i) ∧ HasCompactSupport (v i))
    (hNormal : ∀ x : X, height x = 0 → v n x = 0) :
    let J := fun (i j : Fin 4) => extend (sign i * sign j) (dir (v i) j)
    (∀ i j, Weak (extend (sign i) (v i)) (J i j) j) ∧
    (∀ x : X, (∑ i : Fin 4, J i i x) = extend 1 (fun y => ∑ i : Fin 4, dir (v i) i y) x) ∧
    ∀ (i j : Fin 4) (x : X), J j i x - J i j x =
      extend (sign i * sign j) (fun y => dir (v j) i y - dir (v i) j y) x := by
  intro J
  refine ⟨?_, divergence_parity (fun i => dir (v i) i), ?_⟩
  · intro i j
    apply weak_extension (sign i) (v i) (hv i).1 (hv i).2 _ j
    by_cases hi : i = n
    · subst i
      exact sign_compatible hNormal
    · intro x _
      simp [sign, hi]
  · intro i j x
    exact curl_parity (dir (v j) i) (dir (v i) j) i j x

theorem the_original_half_space_reflection_preserves_its_normal_zero_weak_jets :
let E4 := S4StereographicMetric.E4;
  let μ : Measure E4 := volume;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun x : E4 => inner ℝ x (b n);
  let P : Set E4 := {x | 0 ≤ t x};
  let R := fun x : E4 => x - (2 * t x) • b n;
  let s := fun i : Fin 4 => if i = n then (-1 : ℝ) else 1;
  let E := fun (η : ℝ) (f : E4 → ℝ) (x : E4) =>
    if x ∈ P then f x else η * f (R x);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let WD := fun (f g : E4 → ℝ) (i : Fin 4) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => g x * φ x) μ ∧
      Integrable (fun x : E4 => f x * d φ i x) μ ∧
      (∫ x : E4, g x * φ x ∂μ) = -(∫ x : E4, f x * d φ i x ∂μ);
  MeasurePreserving R μ μ ∧
  (∀ x : E4, R (R x) = x ∧ t (R x) = -t x) ∧ μ {x | t x = 0} = 0 ∧
  (∀ (η : ℝ), η = 1 ∨ η = -1 →
    ∀ (g : E4 → ℝ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      AEStronglyMeasurable g μ → MemLp g p (μ.restrict P) →
      MemLp (E η g) p μ ∧
      eLpNorm (E η g) p μ = (2 : ℝ≥0∞) ^ (p.toReal)⁻¹ * eLpNorm g p (μ.restrict P)) ∧
  (∀ (η : ℝ), η = 1 ∨ η = -1 →
    ∀ f : E4 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      (∀ x : E4, t x = 0 → η * f x = f x) →
      HasCompactSupport (E η f) ∧
      ∀ i : Fin 4, WD (E η f) (E (η * s i) (d f i)) i) ∧
  (∀ u : E4 → ℝ, ContDiff ℝ 2 u → HasCompactSupport u →
    (∀ x : E4, t x = 0 → d u n x = 0) →
    (∀ i : Fin 4, WD (E 1 u) (E (s i) (d u i)) i) ∧
    (∀ i j : Fin 4, WD (E (s i) (d u i)) (E (s i * s j) (d (d u i) j)) j) ∧
    (∀ x : E4, (∑ i : Fin 4, E (s i * s i) (d (d u i) i) x) =
      E 1 (fun y : E4 => ∑ i : Fin 4, d (d u i) i y) x)) ∧
  ∀ v : Fin 4 → E4 → ℝ, (∀ i, ContDiff ℝ 1 (v i) ∧ HasCompactSupport (v i)) →
    (∀ x : E4, t x = 0 → v n x = 0) →
    let J := fun (i j : Fin 4) => E (s i * s j) (d (v i) j);
    (∀ i j : Fin 4, WD (E (s i) (v i)) (J i j) j) ∧
    (∀ x : E4, (∑ i : Fin 4, J i i x) = E 1 (fun y => ∑ i : Fin 4, d (v i) i y) x) ∧
    (∀ (i j : Fin 4) (x : E4), J j i x - J i j x =
      E (s i * s j) (fun y => d (v j) i y - d (v i) j y) x)
:= by
  dsimp only
  simp only [height_inner, ← reflect_value]
  refine ⟨reflect_preserves, fun x => ⟨reflect_invol x, reflect_height x⟩, plane_null,
    norm_reflection, ?_, neumann_jets, one_form_jets⟩
  intro η _hη f hf hfC hB
  exact ⟨extend_support η hfC, weak_extension η f hf hfC hB⟩

#eval IO.eprintln "B953:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets

