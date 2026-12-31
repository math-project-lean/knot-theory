import KnotHolonomy.ProofExecution20261113.OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalCoulombForcingHasItsActualTwoWeakDerivatives

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Pointwise
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261113.OriginalHolonomyCoulombFieldsHaveTheirActualStrongThirdJets

open OriginalCoulombForcingHasItsActualTwoWeakDerivatives (E4 C4 Op firstWeakJet weakFirstOrder actualFirstOrder)
open OriginalCoulombForcingAtomsCarryTheirActualL2Jets (Generator Propagator basis)
open OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets (L D1 D2 compactCutRows sameCutApproximation sameAtomJets)
open OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits (Jet actualJetRows readsSmoothAtom uniformReadEnvelope series)

abbrev FirstJets := Fin 4 → L
abbrev SecondJets := Fin 4 → Fin 4 → L
abbrev ThirdJets := Fin 4 → Fin 4 → Fin 4 → L
abbrev FieldJet := L × (FirstJets × (SecondJets × ThirdJets))

def supported (K : Set E4) (v : L) : Prop :=
  ∀ᵐ x ∂(volume : Measure E4), x ∉ K → v x = 0

def supportedValue (K : Set E4) (v : L) : E4 → C4 :=
  K.indicator (v : E4 → C4)

def dx {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E4 → F) (i : Fin 4) (x : E4) : F :=
  fderiv ℝ f x (basis i)

structure FieldRows (K : Set E4) (u : FieldJet) : Prop where
  valueSupported : supported K u.1
  first : ∀ i, firstWeakJet u.1 (u.2.1 i) i ∧ supported K (u.2.1 i)
  second : ∀ i j, firstWeakJet (u.2.1 i) (u.2.2.1 i j) j ∧ supported K (u.2.2.1 i j)
  third : ∀ i j k, firstWeakJet (u.2.2.1 i j) (u.2.2.2 i j k) k ∧ supported K (u.2.2.2 i j k)

structure CompactOperator (K : Set E4) (P : Fin 4 → E4 → Op) (Q : E4 → Op)
    (C ε : ℝ) : Prop where
  compact : IsCompact K
  principal : ∀ i, ContDiff ℝ ∞ (P i) ∧ HasCompactSupport (P i)
  lowerSmooth : ContDiff ℝ ∞ Q
  lowerCompact : HasCompactSupport Q
  nonneg : 0 ≤ C
  radius : 0 < ε
  smoothEstimate : ∀ f : E4 → C4, ContDiff ℝ ∞ f →
    tsupport f ⊆ K + Metric.closedBall (0 : E4) ε →
    ∀ (i : Fin 4) (hD : MemLp (dx f i) 2 volume)
      (hG : MemLp (actualFirstOrder P Q f) 2 volume), ‖hD.toLp _‖ ≤ C * ‖hG.toLp _‖

def coefficientBounds (P : Fin 4 → E4 → Op) (Q : E4 → Op) (M : ℝ) : Prop :=
  0 ≤ M ∧ (∀ i x, ‖P i x‖ ≤ M) ∧ (∀ x, ‖Q x‖ ≤ M) ∧
  (∀ i j x, ‖dx (P i) j x‖ ≤ M) ∧ (∀ j x, ‖dx Q j x‖ ≤ M) ∧
  (∀ i j k x, ‖dx (dx (P i) j) k x‖ ≤ M) ∧ (∀ j k x, ‖dx (dx Q j) k x‖ ≤ M)

def firstCorrection (P : Fin 4 → E4 → Op) (Q : E4 → Op)
    (v : L) (J : FirstJets) (j : Fin 4) (x : E4) : C4 :=
  (∑ i, dx (P i) j x (J i x)) + dx Q j x (v x)

def firstForcing (P : Fin 4 → E4 → Op) (Q : E4 → Op)
    (f : Jet) (u : FieldJet) (j : Fin 4) (x : E4) : C4 :=
  f.2.1 j x - firstCorrection P Q u.1 u.2.1 j x

def derivativeOfFirstForcing (P : Fin 4 → E4 → Op) (Q : E4 → Op)
    (f : Jet) (u : FieldJet) (j k : Fin 4) (x : E4) : C4 :=
  f.2.2 j k x -
    (∑ i, (dx (dx (P i) j) k x (u.2.1 i x) + dx (P i) j x (u.2.2.1 i k x))) -
    dx (dx Q j) k x (u.1 x) - dx Q j x (u.2.1 k x)

def secondForcing (P : Fin 4 → E4 → Op) (Q : E4 → Op)
    (f : Jet) (u : FieldJet) (j k : Fin 4) (x : E4) : C4 :=
  derivativeOfFirstForcing P Q f u j k x -
    firstCorrection P Q (u.2.1 j) (u.2.2.1 j) k x

def fieldBound (C M : ℝ) : ℝ :=
  let C₂ := C * (1 + M * (4 * C + 1))
  let C₃ := C * (1 + M * (6 * C + 8 * C₂ + 1))
  1 + C + C₂ + C₃

set_option debug.skipKernelTC false

/-! Smooth derivative, L² pairing, support, and test-orthogonality infrastructure. -/

private theorem dx_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (dx f i) :=
  (ContinuousLinearMap.apply ℝ F (basis i)).contDiff.comp (hf.fderiv_right (by simp))

private theorem dx_compact {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hc : HasCompactSupport f) (i : Fin 4) : HasCompactSupport (dx f i) :=
  hc.fderiv_apply ℝ (basis i)

private theorem clm_dx {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    {f : E4 → E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) (x : E4) :
    dx (fun y => T (f y)) i x = T (dx f i x) := by
  change fderiv ℝ (T ∘ f) x (basis i) = _
  rw [(T.hasFDerivAt.comp x ((hf.differentiable (by simp)) x).hasFDerivAt).fderiv]
  rfl

private theorem smooth_compact_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E4, ‖f x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hfc.bddAbove_image hf.continuous.norm.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · simp only [image_eq_zero_of_notMem_tsupport hx, norm_zero, le_max_right]

private def pair (f g : E4 → C4) : ℂ := ∫ x : E4, inner ℂ (f x) (g x)

private theorem integrable_pair {f g : E4 → C4} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x : E4 => inner ℂ (f x) (g x)) volume := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem integral_pair_lp {f g : E4 → C4} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    pair f g = inner ℂ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem pair_add_left {u w v : E4 → C4} (hu : MemLp u 2 volume)
    (hw : MemLp w 2 volume) (hv : MemLp v 2 volume) :
    pair (u + w) v = pair u v + pair w v := by
  simp only [pair, Pi.add_apply, inner_add_left]
  exact integral_add (integrable_pair hu hv) (integrable_pair hw hv)

private theorem pair_add_right {u v w : E4 → C4} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    pair u (v + w) = pair u v + pair u w := by
  simp only [pair, Pi.add_apply, inner_add_right]
  exact integral_add (integrable_pair hu hv) (integrable_pair hu hw)

private theorem pair_sub_right {u v w : E4 → C4} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    pair u (v - w) = pair u v - pair u w := by
  simp only [pair, Pi.sub_apply, inner_sub_right]
  exact integral_sub (integrable_pair hu hv) (integrable_pair hu hw)

private theorem pair_neg_left (u v : E4 → C4) : pair (-u) v = -pair u v := by
  simp only [pair, Pi.neg_apply, inner_neg_left, integral_neg]

private theorem pair_sum_left {ι : Type} (s : Finset ι) {M : ι → E4 → C4} {v : E4 → C4}
    (hM : ∀ i ∈ s, MemLp (M i) 2 volume) (hv : MemLp v 2 volume) :
    pair (fun x => ∑ i ∈ s, M i x) v = ∑ i ∈ s, pair (M i) v := by
  simp only [pair, sum_inner]
  exact integral_finsetSum _ (fun i hi => integrable_pair (hM i hi) hv)

private theorem pair_sum_right {ι : Type} (s : Finset ι) {M : ι → E4 → C4} {v : E4 → C4}
    (hM : ∀ i ∈ s, MemLp (M i) 2 volume) (hv : MemLp v 2 volume) :
    pair v (fun x => ∑ i ∈ s, M i x) = ∑ i ∈ s, pair v (M i) := by
  simp only [pair, inner_sum]
  exact integral_finsetSum _ (fun i hi => integrable_pair hv (hM i hi))

private theorem pair_adjoint (M : E4 → Op) (φ u : E4 → C4) :
    pair (fun x => (M x).adjoint (φ x)) u = pair φ (fun x => M x (u x)) := by
  simp only [pair, ContinuousLinearMap.adjoint_inner_left]

private theorem smooth_lp {f : E4 → C4} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp f 2 volume :=
  h.continuous.memLp_of_hasCompactSupport hc

private theorem smooth_dx_lp {f : E4 → C4} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i : Fin 4) : MemLp (dx f i) 2 volume :=
  smooth_lp (dx_smooth h i) (dx_compact hc i)

private def adjointRealL : Op →L[ℝ] Op :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := by
        intro a T
        change ContinuousLinearMap.adjoint (a • T) = a • ContinuousLinearMap.adjoint T
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a T,
          RCLike.real_smul_eq_coe_smul (K := ℂ) a (ContinuousLinearMap.adjoint T)]
        exact (map_smulₛₗ ContinuousLinearMap.adjoint (a : ℂ) T).trans (by rw [Complex.conj_ofReal]; rfl) }
    1 (fun T => by simp)

private theorem adjoint_apply_smooth {A : E4 → Op} {φ : E4 → C4}
    (hA : ContDiff ℝ ∞ A) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x => (A x).adjoint (φ x)) := by
  let restr := ContinuousLinearMap.restrictScalarsL ℂ C4 C4 ℝ ℝ
  exact (restr.contDiff.comp (adjointRealL.contDiff.comp hA)).clm_apply hφ

private theorem adjoint_apply_compact (A : E4 → Op) {φ : E4 → C4} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x => (A x).adjoint (φ x)) :=
  hφ.mono (fun _ hx h0 => hx (by simp [h0]))

private theorem dx_adjoint_apply {M : E4 → Op} {φ : E4 → C4}
    (hM : ContDiff ℝ ∞ M) (hφ : ContDiff ℝ ∞ φ) (j : Fin 4) :
    dx (fun x => (M x).adjoint (φ x)) j =
      (fun x => (M x).adjoint (dx φ j x)) + (fun x => (dx M j x).adjoint (φ x)) := by
  let restr := ContinuousLinearMap.restrictScalarsL ℂ C4 C4 ℝ ℝ
  let coef := restr.comp adjointRealL
  have hs : ContDiff ℝ ∞ (fun x => coef (M x)) := coef.contDiff.comp hM
  funext x
  change dx (fun y => coef (M y) (φ y)) j x = _
  have hcomp := clm_dx coef hM j x
  unfold dx at *
  rw [fderiv_clm_apply (hs.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
  change (M x).adjoint (fderiv ℝ φ x (basis j)) +
    (fderiv ℝ (fun y => coef (M y)) x (basis j)) (φ x) = _
  rw [hcomp]
  rfl

private theorem lp_coeFn_sum {ι : Type} (s : Finset ι) (f : ι → L) :
    (fun x : E4 => (∑ i ∈ s, f i : L) x) =ᵐ[volume] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero C4 2 (volume : Measure E4)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx hsum
    rw [hx, Pi.add_apply, hsum, Finset.sum_insert ha]

private theorem firstWeakJet_congr {v v' j j' : E4 → C4} {i : Fin 4}
    (h : firstWeakJet v j i) (hv : v =ᵐ[volume] v') (hj : j =ᵐ[volume] j') :
    firstWeakJet v' j' i := by
  intro φ hφ hc
  change (∫ x : E4, inner ℂ (φ x) (j' x)) = -(∫ x : E4, inner ℂ (dx φ i x) (v' x))
  rw [← integral_congr_ae (hj.mono fun x hx => congrArg (inner ℂ (φ x)) hx),
    ← integral_congr_ae (hv.mono fun x hx => congrArg (inner ℂ (dx φ i x)) hx)]
  exact h φ hφ hc

private theorem weakFirstOrder_congr {P : Fin 4 → E4 → Op} {Q : E4 → Op}
    {v v' g g' : E4 → C4} (h : weakFirstOrder P Q v g)
    (hv : v =ᵐ[volume] v') (hg : g =ᵐ[volume] g') :
    weakFirstOrder P Q v' g' := by
  intro φ hφ hc
  obtain ⟨hgInt, hvInt, hEq⟩ := h φ hφ hc
  let a : E4 → C4 := fun x =>
    -(∑ i : Fin 4, fderiv ℝ (fun y => (P i y).adjoint (φ y)) x (basis i)) + (Q x).adjoint (φ x)
  have hgAe : (fun x => inner ℂ (φ x) (g x)) =ᵐ[volume] fun x => inner ℂ (φ x) (g' x) :=
    hg.mono fun x hx => congrArg (inner ℂ (φ x)) hx
  have hvAe : (fun x => inner ℂ (a x) (v x)) =ᵐ[volume] fun x => inner ℂ (a x) (v' x) :=
    hv.mono fun x hx => congrArg (inner ℂ (a x)) hx
  change Integrable (fun x => inner ℂ (φ x) (g' x)) volume ∧
    Integrable (fun x => inner ℂ (a x) (v' x)) volume ∧
    (∫ x : E4, inner ℂ (φ x) (g' x)) = ∫ x : E4, inner ℂ (a x) (v' x)
  refine ⟨hgInt.congr hgAe, hvInt.congr hvAe, ?_⟩
  rw [← integral_congr_ae hgAe, ← integral_congr_ae hvAe]
  exact hEq

private theorem supportedValue_spec {K : Set E4} (hK : IsCompact K) {v : L} (hv : supported K v) :
    MemLp (supportedValue K v) 2 volume ∧
    Function.support (supportedValue K v) ⊆ K ∧
    (fun x : E4 => v x) =ᵐ[volume] supportedValue K v := by
  classical
  refine ⟨(Lp.memLp v).indicator hK.measurableSet, ?_, ?_⟩
  · intro x hx
    by_contra hnot
    exact hx (indicator_of_notMem hnot _)
  · filter_upwards [hv] with x hx
    by_cases hk : x ∈ K
    · rw [supportedValue, indicator_of_mem hk]
    · rw [supportedValue, indicator_of_notMem hk, hx hk]

private theorem supportedValue_toLp {K : Set E4} (hK : IsCompact K) {v : L} (hv : supported K v)
    (hMem : MemLp (supportedValue K v) 2 volume) :
    hMem.toLp (supportedValue K v) = v :=
  Lp.ext (hMem.coeFn_toLp.trans (supportedValue_spec hK hv).2.2.symm)

private theorem lp_eq_zero_of_test_orthog {w : L}
    (hOrth : ∀ φ : E4 → C4, ContDiff ℝ ∞ φ → HasCompactSupport φ → pair φ w = 0) :
    w = 0 := by
  have hBallZero : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure E4),
      x ∈ Metric.closedBall (0 : E4) ((n : ℝ) + 1) → w x = 0 := by
    intro n
    let R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    let b : ContDiffBump (0 : E4) := ⟨R, R + 1, hR, by linarith⟩
    let v : E4 → C4 := fun x => b x • w x
    have hvMem : MemLp v 2 volume := by
      have hAesm : AEStronglyMeasurable v volume :=
        (b.contDiff (n := (⊤ : ℕ∞))).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable w)
      refine (Lp.memLp w).of_le_mul (c := 1) hAesm (Eventually.of_forall fun x => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg, one_mul]
      exact (mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)).trans (le_of_eq (one_mul _))
    have hvSupp : Function.support v ⊆ Metric.closedBall (0 : E4) (R + 1) := by
      intro x hx
      have hbNe : b x ≠ 0 := by
        intro hb0; exact hx (by simp [v, hb0])
      have hxBall : x ∈ Metric.ball (0 : E4) b.rOut := by
        rw [← b.support_eq]; exact hbNe
      exact Metric.ball_subset_closedBall hxBall
    have hWeak0 : weakFirstOrder (fun _ _ => (0 : Op)) (fun _ => (0 : Op)) v (fun _ => (0 : C4)) := by
      intro φ _ _
      have h0L : (fun x : E4 => inner ℂ (φ x) (0 : C4)) = 0 := by funext x; simp
      have h0R : (fun x : E4 =>
          inner ℂ (-(∑ i : Fin 4, fderiv ℝ (fun y => ((0 : Op)).adjoint (φ y)) x (basis i)) +
            ((0 : Op)).adjoint (φ x)) (v x)) = 0 := by
        funext x; simp
      refine ⟨by rw [h0L]; exact integrable_zero _ _ _,
        by change Integrable (fun x : E4 =>
          inner ℂ (-(∑ i : Fin 4, fderiv ℝ (fun y => ((0 : Op)).adjoint (φ y)) x (basis i)) +
            ((0 : Op)).adjoint (φ x)) (v x)) volume; rw [h0R]; exact integrable_zero _ _ _,
        by simp⟩
    obtain ⟨k, V, _, _, _, _, _, _, hApprox, hVLim, _⟩ :=
      FourCoordinateWeakDiracGraphApproximation.original_weak_dirac_compact_graph_approximation
        (fun _ _ => (0 : Op)) (fun _ => (0 : Op))
        (fun _ => ⟨contDiff_const, HasCompactSupport.zero⟩)
        contDiff_const HasCompactSupport.zero
        (Metric.closedBall (0 : E4) (R + 1)) v (fun _ => (0 : C4))
        (isCompact_closedBall _ _) hvSupp (fun x hx => by simp at hx)
        hvMem MemLp.zero hWeak0
    have hInnerZero : ∀ ε : ℝ, 0 < ε → inner ℂ (V ε) (hvMem.toLp v) = 0 := by
      intro ε hε
      let m : E4 → C4 := fun x => ∫ z : E4, k z • v (x - ε • z)
      have hmS : ContDiff ℝ ∞ m := (hApprox ε hε).1
      have hmC : HasCompactSupport m := (hApprox ε hε).2.1
      have hmAe : (fun x : E4 => V ε x) =ᵐ[volume] m := (hApprox ε hε).2.2.2.2.2.1
      have hbmS : ContDiff ℝ ∞ (fun x => b x • m x) := (b.contDiff (n := (⊤ : ℕ∞))).smul hmS
      have hbmC : HasCompactSupport (fun x => b x • m x) :=
        hmC.mono (fun x hx h0 => hx (by simp [h0]))
      rw [L2.inner_def]
      have hIntEq : (∫ x : E4, inner ℂ (V ε x) (hvMem.toLp v x)) =
          pair (fun x => b x • m x) w := by
        apply integral_congr_ae
        filter_upwards [hmAe, hvMem.coeFn_toLp] with x hmx hvx
        rw [hmx, hvx]
        exact (inner_smul_real_right (m x) (w x) (b x)).trans
          (inner_smul_real_left (m x) (w x) (b x)).symm
      rw [hIntEq]
      exact hOrth (fun x => b x • m x) hbmS hbmC
    have hLim0 : Tendsto (fun ε => inner ℂ (V ε) (hvMem.toLp v)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε hε => (hInnerZero ε hε).symm)
    have hLimSelf : Tendsto (fun ε => inner ℂ (V ε) (hvMem.toLp v)) (𝓝[>] 0)
        (𝓝 (inner ℂ (hvMem.toLp v) (hvMem.toLp v))) :=
      hVLim.inner (𝕜 := ℂ) tendsto_const_nhds
    have hSelfZero : inner ℂ (hvMem.toLp v) (hvMem.toLp v) = 0 :=
      tendsto_nhds_unique hLimSelf hLim0
    have hvLpZero : hvMem.toLp v = 0 := inner_self_eq_zero.mp hSelfZero
    have hvAeZero : v =ᵐ[volume] (0 : E4 → C4) := by
      filter_upwards [hvMem.coeFn_toLp, Lp.coeFn_zero C4 2 (volume : Measure E4)] with x h1 h2
      rw [← h1, hvLpZero, h2]
    filter_upwards [hvAeZero] with x hx hxBall
    have hb1 : b x = 1 := b.one_of_mem_closedBall hxBall
    have hvx : b x • w x = 0 := hx
    rwa [hb1, one_smul] at hvx
  refine Lp.ext ?_
  filter_upwards [ae_all_iff.2 hBallZero, Lp.coeFn_zero C4 2 (volume : Measure E4)] with x hx h0
  rw [h0]
  refine hx ⌊‖x‖⌋₊ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Nat.lt_floor_add_one ‖x‖).le

private theorem firstWeakJet_unique {w j₁ j₂ : L} {i : Fin 4}
    (h₁ : firstWeakJet w j₁ i) (h₂ : firstWeakJet w j₂ i) : j₁ = j₂ := by
  suffices h : j₁ - j₂ = 0 from sub_eq_zero.mp h
  refine lp_eq_zero_of_test_orthog fun φ hφ hc => ?_
  have hφL := smooth_lp hφ hc
  have hAe : (fun x : E4 => inner ℂ (φ x) ((j₁ - j₂ : L) x)) =ᵐ[volume]
      fun x => inner ℂ (φ x) (j₁ x) - inner ℂ (φ x) (j₂ x) := by
    filter_upwards [Lp.coeFn_sub j₁ j₂] with x hx
    rw [hx, Pi.sub_apply, inner_sub_right]
  change (∫ x : E4, inner ℂ (φ x) ((j₁ - j₂ : L) x)) = 0
  rw [integral_congr_ae hAe,
    integral_sub (integrable_pair hφL (Lp.memLp j₁)) (integrable_pair hφL (Lp.memLp j₂)),
    h₁ φ hφ hc, h₂ φ hφ hc, sub_self]

/-! Theorem 1: Common uniform bound on operator coefficients and two ordered derivatives. -/

theorem the_same_compact_operator_has_two_bounded_coefficient_derivatives :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (P : Fin 4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (Q : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (C ε : ℝ),
    CompactOperator K P Q C ε → ∃ M : ℝ, coefficientBounds P Q M := by
  intro K P Q C ε hOp
  have hP0 : ∀ i : Fin 4, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖P i x‖ ≤ M := fun i =>
    smooth_compact_bound (hOp.principal i).1 (hOp.principal i).2
  obtain ⟨MQ0, hMQ0_nonneg, hMQ0⟩ := smooth_compact_bound hOp.lowerSmooth hOp.lowerCompact
  have hP1 : ∀ i j : Fin 4, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖dx (P i) j x‖ ≤ M := fun i j =>
    smooth_compact_bound (dx_smooth (hOp.principal i).1 j) (dx_compact (hOp.principal i).2 j)
  have hQ1 : ∀ j : Fin 4, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖dx Q j x‖ ≤ M := fun j =>
    smooth_compact_bound (dx_smooth hOp.lowerSmooth j) (dx_compact hOp.lowerCompact j)
  have hP2 : ∀ i j k : Fin 4, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖dx (dx (P i) j) k x‖ ≤ M := fun i j k =>
    smooth_compact_bound (dx_smooth (dx_smooth (hOp.principal i).1 j) k)
      (dx_compact (dx_compact (hOp.principal i).2 j) k)
  have hQ2 : ∀ j k : Fin 4, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖dx (dx Q j) k x‖ ≤ M := fun j k =>
    smooth_compact_bound (dx_smooth (dx_smooth hOp.lowerSmooth j) k)
      (dx_compact (dx_compact hOp.lowerCompact j) k)
  choose MP0 hMP0 using hP0
  choose MP1 hMP1 using hP1
  choose MQ1 hMQ1 using hQ1
  choose MP2 hMP2 using hP2
  choose MQ2 hMQ2 using hQ2
  let S0 : ℝ := (∑ i : Fin 4, MP0 i) + MQ0
  let S1 : ℝ := (∑ i : Fin 4, ∑ j : Fin 4, MP1 i j) + ∑ j : Fin 4, MQ1 j
  let S2 : ℝ := (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, MP2 i j k) + ∑ j : Fin 4, ∑ k : Fin 4, MQ2 j k
  have hMP0s : 0 ≤ ∑ i : Fin 4, MP0 i := Finset.sum_nonneg fun i _ => (hMP0 i).1
  have hMP1s : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, MP1 i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hMP1 i j).1
  have hMQ1s : 0 ≤ ∑ j : Fin 4, MQ1 j := Finset.sum_nonneg fun j _ => (hMQ1 j).1
  have hMP2s : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, MP2 i j k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => (hMP2 i j k).1
  have hMQ2s : 0 ≤ ∑ j : Fin 4, ∑ k : Fin 4, MQ2 j k :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => (hMQ2 j k).1
  have hS0 : 0 ≤ S0 := add_nonneg hMP0s hMQ0_nonneg
  have hS1 : 0 ≤ S1 := add_nonneg hMP1s hMQ1s
  have hS2 : 0 ≤ S2 := add_nonneg hMP2s hMQ2s
  refine ⟨S0 + S1 + S2, add_nonneg (add_nonneg hS0 hS1) hS2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    have hle : MP0 i ≤ ∑ i' : Fin 4, MP0 i' :=
      Finset.single_le_sum (fun i' _ => (hMP0 i').1) (Finset.mem_univ i)
    linarith [(hMP0 i).2 x]
  · intro x
    linarith [hMQ0 x]
  · intro i j x
    have hle1 : MP1 i j ≤ ∑ j' : Fin 4, MP1 i j' :=
      Finset.single_le_sum (fun j' _ => (hMP1 i j').1) (Finset.mem_univ j)
    have hle2 : (∑ j' : Fin 4, MP1 i j') ≤ ∑ i' : Fin 4, ∑ j' : Fin 4, MP1 i' j' :=
      Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => (hMP1 i' j').1) (Finset.mem_univ i)
    linarith [(hMP1 i j).2 x]
  · intro j x
    have hle : MQ1 j ≤ ∑ j' : Fin 4, MQ1 j' :=
      Finset.single_le_sum (fun j' _ => (hMQ1 j').1) (Finset.mem_univ j)
    linarith [(hMQ1 j).2 x]
  · intro i j k x
    have hle1 : MP2 i j k ≤ ∑ k' : Fin 4, MP2 i j k' :=
      Finset.single_le_sum (fun k' _ => (hMP2 i j k').1) (Finset.mem_univ k)
    have hle2 : (∑ k' : Fin 4, MP2 i j k') ≤ ∑ j' : Fin 4, ∑ k' : Fin 4, MP2 i j' k' :=
      Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun k' _ => (hMP2 i j' k').1) (Finset.mem_univ j)
    have hle3 : (∑ j' : Fin 4, ∑ k' : Fin 4, MP2 i j' k') ≤
        ∑ i' : Fin 4, ∑ j' : Fin 4, ∑ k' : Fin 4, MP2 i' j' k' :=
      Finset.single_le_sum
        (fun i' _ => Finset.sum_nonneg fun j' _ => Finset.sum_nonneg fun k' _ => (hMP2 i' j' k').1)
        (Finset.mem_univ i)
    linarith [(hMP2 i j k).2 x]
  · intro j k x
    have hle1 : MQ2 j k ≤ ∑ k' : Fin 4, MQ2 j k' :=
      Finset.single_le_sum (fun k' _ => (hMQ2 j k').1) (Finset.mem_univ k)
    have hle2 : (∑ k' : Fin 4, MQ2 j k') ≤ ∑ j' : Fin 4, ∑ k' : Fin 4, MQ2 j' k' :=
      Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun k' _ => (hMQ2 j' k').1) (Finset.mem_univ j)
    linarith [(hMQ2 j k).2 x]

/-! Theorem 2: Bounded continuous operator coefficient acting on supported L² field. -/

theorem the_same_coefficient_product_has_its_actual_supported_l2_value :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (P : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (v : OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.L) (M : ℝ),
    Continuous P → 0 ≤ M → (∀ x, ‖P x‖ ≤ M) → supported K v →
    ∃ w : OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.L,
      (fun x : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => w x) =ᵐ[volume] (fun x => P x (v x)) ∧
      supported K w ∧ ‖w‖ ≤ M * ‖v‖ := by
  intro K P v M hP hM0 hM hv
  let f : E4 → C4 := fun x => P x (v x)
  have hAesm : AEStronglyMeasurable f volume :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hP.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable v))
  have hPt : ∀ x : E4, ‖f x‖ ≤ M * ‖v x‖ := fun x =>
    ((P x).le_opNorm (v x)).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  have hfMem : MemLp f 2 volume := (Lp.memLp v).of_le_mul hAesm (Eventually.of_forall hPt)
  let w : L := hfMem.toLp f
  have hELp : eLpNorm f 2 volume ≤ ENNReal.ofReal M * eLpNorm (v : E4 → C4) 2 volume := by
    calc
      eLpNorm f 2 volume ≤ eLpNorm (M • fun x : E4 => ‖v x‖) 2 volume :=
        eLpNorm_mono_real hAesm hPt
      _ = ENNReal.ofReal M * eLpNorm (v : E4 → C4) 2 volume := by
        rw [eLpNorm_const_smul, eLpNorm_norm _ (Lp.aestronglyMeasurable v),
          Real.enorm_eq_ofReal hM0]
  have hNorm : ‖w‖ ≤ M * ‖v‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hfMem.coeFn_toLp]
    have hFin : ENNReal.ofReal M * eLpNorm (v : E4 → C4) 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp v).eLpNorm_lt_top.ne
    calc
      (eLpNorm f 2 volume).toReal
          ≤ (ENNReal.ofReal M * eLpNorm (v : E4 → C4) 2 volume).toReal :=
            ENNReal.toReal_mono hFin hELp
      _ = M * (eLpNorm (v : E4 → C4) 2 volume).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0]
  have hSupp : supported K w := by
    filter_upwards [hfMem.coeFn_toLp, hv] with x hwx hvx hxK
    rw [hwx]
    change P x (v x) = 0
    rw [hvx hxK, map_zero]
  exact ⟨w, hfMem.coeFn_toLp, hSupp, hNorm⟩

/-! Theorem 3: Weak first-order equation equals the pointwise L² operator expression a.e. -/

private theorem apply_coeff_memLp {M : E4 → Op} {u : E4 → C4}
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) (hu : MemLp u 2 volume) :
    MemLp (fun x => M x (u x)) 2 volume := by
  obtain ⟨C, _, hC⟩ := smooth_compact_bound hM hMc
  have hAesm : AEStronglyMeasurable (fun x => M x (u x)) volume :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hM.continuous.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  exact hu.of_le_mul hAesm (Eventually.of_forall fun x =>
    ((M x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)))

theorem the_same_weak_equation_has_its_actual_l2_operator_value :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (P : Fin 4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (Q : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (C ε : ℝ)
    (f : OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.Jet) (u : FieldJet),
    CompactOperator K P Q C ε →
    OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.actualJetRows K f → FieldRows K u →
    OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q u.1 f.1 →
    (fun x : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => f.1 x) =ᵐ[volume]
      (fun x => (∑ i, P i x (u.2.1 i x)) + Q x (u.1 x)) := by
  intro K P Q C ε f u hOp _ hu hWeak
  let g : E4 → C4 := fun x => (∑ i : Fin 4, P i x (u.2.1 i x)) + Q x (u.1 x)
  have hPiMem (i : Fin 4) : MemLp (fun x => P i x (u.2.1 i x)) 2 volume :=
    apply_coeff_memLp (hOp.principal i).1 (hOp.principal i).2 (Lp.memLp (u.2.1 i))
  have hSumMem : MemLp (fun x => ∑ i : Fin 4, P i x (u.2.1 i x)) 2 volume :=
    memLp_finsetSum' Finset.univ (fun i _ => hPiMem i)
  have hQMem : MemLp (fun x => Q x (u.1 x)) 2 volume :=
    apply_coeff_memLp hOp.lowerSmooth hOp.lowerCompact (Lp.memLp u.1)
  have hgMem : MemLp g 2 volume := hSumMem.add hQMem
  let gL : L := hgMem.toLp g
  have hEqLp : f.1 = gL := by
    suffices h : f.1 - gL = 0 from sub_eq_zero.mp h
    refine lp_eq_zero_of_test_orthog fun φ hφ hc => ?_
    have hφL := smooth_lp hφ hc
    let T (i : Fin 4) (x : E4) : C4 := (P i x).adjoint (φ x)
    let T0 (x : E4) : C4 := (Q x).adjoint (φ x)
    have hTS (i : Fin 4) : ContDiff ℝ ∞ (T i) := adjoint_apply_smooth (hOp.principal i).1 hφ
    have hTC (i : Fin 4) : HasCompactSupport (T i) := adjoint_apply_compact (P i) hc
    have hTdL (i : Fin 4) : MemLp (dx (T i) i) 2 volume := smooth_dx_lp (hTS i) (hTC i) i
    have hT0L : MemLp T0 2 volume :=
      smooth_lp (adjoint_apply_smooth hOp.lowerSmooth hφ) (adjoint_apply_compact Q hc)
    have hTerm (i : Fin 4) : -pair (dx (T i) i) u.1 = pair φ (fun x => P i x (u.2.1 i x)) := by
      calc
        -pair (dx (T i) i) u.1 = pair (T i) (u.2.1 i) :=
          ((hu.first i).1 (T i) (hTS i) (hTC i)).symm
        _ = pair φ (fun x => P i x (u.2.1 i x)) := pair_adjoint (P i) φ (u.2.1 i)
    have hTerm0 : pair T0 u.1 = pair φ (fun x => Q x (u.1 x)) := pair_adjoint Q φ u.1
    have hAdjEq : pair (fun x => -(∑ i : Fin 4, dx (T i) i x) + T0 x) u.1 = pair φ g := by
      have hNegSum : MemLp (-(fun x => ∑ i : Fin 4, dx (T i) i x)) 2 volume :=
        (memLp_finsetSum' Finset.univ (fun i _ => hTdL i)).neg
      change pair (-(fun x => ∑ i : Fin 4, dx (T i) i x) + T0) u.1 =
        pair φ ((fun x => ∑ i : Fin 4, P i x (u.2.1 i x)) + fun x => Q x (u.1 x))
      rw [pair_add_left hNegSum hT0L (Lp.memLp u.1), pair_neg_left,
        pair_sum_left Finset.univ (fun i _ => hTdL i) (Lp.memLp u.1), hTerm0,
        pair_add_right hφL hSumMem hQMem,
        pair_sum_right Finset.univ (fun i _ => hPiMem i) hφL,
        ← Finset.sum_neg_distrib]
      simp only [hTerm]
    have hfEq : pair φ f.1 = pair φ g := (hWeak φ hφ hc).2.2.trans hAdjEq
    have hgEq : pair φ gL = pair φ g :=
      integral_congr_ae (hgMem.coeFn_toLp.mono fun x hx => congrArg (inner ℂ (φ x)) hx)
    have hDiffAe : (fun x : E4 => inner ℂ (φ x) ((f.1 - gL : L) x)) =ᵐ[volume]
        fun x => inner ℂ (φ x) (f.1 x) - inner ℂ (φ x) (gL x) := by
      filter_upwards [Lp.coeFn_sub f.1 gL] with x hx
      rw [hx, Pi.sub_apply, inner_sub_right]
    change (∫ x : E4, inner ℂ (φ x) ((f.1 - gL : L) x)) = 0
    rw [integral_congr_ae hDiffAe,
      integral_sub (integrable_pair hφL (Lp.memLp f.1)) (integrable_pair hφL (Lp.memLp gL))]
    change pair φ f.1 - pair φ gL = 0
    rw [hfEq, hgEq, sub_self]
  rw [hEqLp]
  exact hgMem.coeFn_toLp

/-! Theorem 4: First-jet existence and quantitative estimate on supported L² pairs via AGY132. -/

theorem the_same_compact_l2_pair_has_its_actual_estimated_first_jets :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (P : Fin 4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (Q : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (C ε : ℝ) (v f : OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.L),
    CompactOperator K P Q C ε → supported K v → supported K f →
    OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q v f →
    ∃ J : FirstJets,
      ∀ i, OriginalCoulombForcingHasItsActualTwoWeakDerivatives.firstWeakJet v (J i) i ∧
        supported K (J i) ∧ ‖J i‖ ≤ C * ‖f‖ := by
  intro K P Q C ε v f hOp hv hf hWeak
  obtain ⟨hvMem, hvSupp, hvAe⟩ := supportedValue_spec hOp.compact hv
  obtain ⟨hfMem, hfSupp, hfAe⟩ := supportedValue_spec hOp.compact hf
  have hWeak' : weakFirstOrder P Q (supportedValue K v) (supportedValue K f) :=
    weakFirstOrder_congr hWeak hvAe hfAe
  obtain ⟨J, hJet, hEst, hSupp⟩ :=
    OriginalCoulombSameFieldHasItsActualHigherWeakJets.the_same_compact_weak_field_has_its_actual_first_jet
      P Q K (supportedValue K v) (supportedValue K f) C ε
      hOp.principal hOp.lowerSmooth hOp.lowerCompact hOp.compact
      hvSupp hfSupp hvMem hfMem hWeak' hOp.nonneg hOp.radius hOp.smoothEstimate
  refine ⟨J, fun i => ⟨firstWeakJet_congr (hJet i) hvAe.symm EventuallyEq.rfl, hSupp i, ?_⟩⟩
  have hToLp : hfMem.toLp (supportedValue K f) = f := supportedValue_toLp hOp.compact hf hfMem
  simpa only [hToLp] using hEst i hfMem

/-! Theorem 5: First Coulomb derivative commutator forcing and L² norm estimate. -/

private theorem jet_fst_norm_le (f : Jet) : ‖f.1‖ ≤ ‖f‖ :=
  (norm_prod_le_iff.1 (le_rfl : ‖f‖ ≤ ‖f‖)).1

private theorem jet_first_norm_le (f : Jet) (j : Fin 4) : ‖f.2.1 j‖ ≤ ‖f‖ :=
  (norm_le_pi_norm f.2.1 j).trans
    (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_rfl : ‖f‖ ≤ ‖f‖)).2).1

private theorem jet_second_norm_le (f : Jet) (j k : Fin 4) : ‖f.2.2 j k‖ ≤ ‖f‖ :=
  (norm_le_pi_norm (f.2.2 j) k).trans
    ((norm_le_pi_norm f.2.2 j).trans
      (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_rfl : ‖f‖ ≤ ‖f‖)).2).2)

theorem the_same_first_coulomb_derivative_has_its_actual_forcing :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (P : Fin 4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (Q : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (C ε M : ℝ)
    (f : OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.Jet) (u : FieldJet) (j : Fin 4),
    CompactOperator K P Q C ε → coefficientBounds P Q M →
    OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.actualJetRows K f → FieldRows K u →
    OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q u.1 f.1 →
    ∃ r : OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.L,
      (fun x : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => r x) =ᵐ[volume] firstForcing P Q f u j ∧
      supported K r ∧ OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q (u.2.1 j) r ∧
      ‖r‖ ≤ ‖f‖ + M * (4 * ‖u.2.1‖ + ‖u.1‖) := by
  intro K P Q C ε M f u j hOp hM hf hu hWeak
  have hComm :=
    OriginalCoulombSameFieldHasItsActualHigherWeakJets.the_same_weak_row_has_its_actual_differentiated_commutator
      P Q u.1 f.1 (fun i => u.2.1 i) j (f.2.1 j)
      hOp.principal hOp.lowerSmooth hOp.lowerCompact
      (Lp.memLp u.1) (Lp.memLp f.1) (Lp.memLp (f.2.1 j))
      (fun i => ⟨Lp.memLp (u.2.1 i), (hu.first i).1⟩) (hf.2.1 j).1 hWeak
  have hEqRaw :
      (fun x : E4 => f.2.1 j x - (∑ i : Fin 4, dx (P i) j x (u.2.1 i x)) - dx Q j x (u.1 x)) =
      firstForcing P Q f u j := by
    funext x
    simp only [firstForcing, firstCorrection, sub_add_eq_sub_sub]
  have hrMem : MemLp (firstForcing P Q f u j) 2 volume := hEqRaw ▸ hComm.1
  have hrWeakRaw : weakFirstOrder P Q (u.2.1 j) (firstForcing P Q f u j) := hEqRaw ▸ hComm.2
  have hWi : ∀ i : Fin 4, ∃ w : L,
      (fun x : E4 => w x) =ᵐ[volume] (fun x => dx (P i) j x (u.2.1 i x)) ∧
      supported K w ∧ ‖w‖ ≤ M * ‖u.2.1 i‖ := fun i =>
    the_same_coefficient_product_has_its_actual_supported_l2_value K (dx (P i) j) (u.2.1 i) M
      (dx_smooth (hOp.principal i).1 j).continuous hM.1 (hM.2.2.2.1 i j) (hu.first i).2
  choose w hw using hWi
  obtain ⟨w0, hw0Ae, hw0Supp, hw0Norm⟩ :=
    the_same_coefficient_product_has_its_actual_supported_l2_value K (dx Q j) u.1 M
      (dx_smooth hOp.lowerSmooth j).continuous hM.1 (hM.2.2.2.2.1 j) hu.valueSupported
  let r : L := f.2.1 j - ((∑ i : Fin 4, w i) + w0)
  have hrAe : (fun x : E4 => r x) =ᵐ[volume] firstForcing P Q f u j := by
    have hAll : ∀ᵐ x ∂(volume : Measure E4), ∀ i : Fin 4, w i x = dx (P i) j x (u.2.1 i x) :=
      ae_all_iff.2 fun i => (hw i).1
    filter_upwards [Lp.coeFn_sub (f.2.1 j) ((∑ i : Fin 4, w i) + w0),
      Lp.coeFn_add (∑ i : Fin 4, w i) w0, lp_coeFn_sum Finset.univ w, hAll, hw0Ae]
      with x hsub hadd hsum hi h0
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hsum, h0]
    simp only [firstForcing, firstCorrection, hi]
  have hrSupp : supported K r := by
    have hAllS : ∀ᵐ x ∂(volume : Measure E4), ∀ i : Fin 4, x ∉ K → w i x = 0 :=
      ae_all_iff.2 fun i => (hw i).2.1
    filter_upwards [Lp.coeFn_sub (f.2.1 j) ((∑ i : Fin 4, w i) + w0),
      Lp.coeFn_add (∑ i : Fin 4, w i) w0, lp_coeFn_sum Finset.univ w,
      (hf.2.1 j).2, hAllS, hw0Supp] with x hsub hadd hsum hfj hi h0 hxK
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hsum, hfj hxK, h0 hxK]
    simp [hi _ hxK]
  have hrWeak : weakFirstOrder P Q (u.2.1 j) r :=
    weakFirstOrder_congr hrWeakRaw EventuallyEq.rfl hrAe.symm
  have hSumNorm : ‖∑ i : Fin 4, w i‖ ≤ 4 * (M * ‖u.2.1‖) := by
    calc
      ‖∑ i : Fin 4, w i‖ ≤ ∑ i : Fin 4, ‖w i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, M * ‖u.2.1‖ := Finset.sum_le_sum fun i _ =>
        (hw i).2.2.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u.2.1 i) hM.1)
      _ = 4 * (M * ‖u.2.1‖) := by simp
  have hrNorm : ‖r‖ ≤ ‖f‖ + M * (4 * ‖u.2.1‖ + ‖u.1‖) := by
    have h1 : ‖r‖ ≤ ‖f.2.1 j‖ + ‖(∑ i : Fin 4, w i) + w0‖ := norm_sub_le _ _
    have h2 : ‖(∑ i : Fin 4, w i) + w0‖ ≤ ‖∑ i : Fin 4, w i‖ + ‖w0‖ := norm_add_le _ _
    have hfB : ‖f.2.1 j‖ ≤ ‖f‖ := jet_first_norm_le f j
    linarith
  exact ⟨r, hrAe, hrSupp, hrWeak, hrNorm⟩

/-! Theorem 6: Ordered second Coulomb derivative commutator forcing and L² norm estimate. -/

private theorem firstWeakJet_coefficient {M : E4 → Op} {v V : E4 → C4} {k : Fin 4}
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M)
    (hv : MemLp v 2 volume) (hV : MemLp V 2 volume) (h : firstWeakJet v V k) :
    firstWeakJet (fun x => M x (v x)) (fun x => dx M k x (v x) + M x (V x)) k := by
  intro φ hφ hc
  let F (x : E4) := (M x).adjoint (φ x)
  let U (x : E4) := (M x).adjoint (dx φ k x)
  let W (x : E4) := (dx M k x).adjoint (φ x)
  let u (x : E4) := dx M k x (v x)
  let w (x : E4) := M x (V x)
  have hF := adjoint_apply_smooth hM hφ
  have hFc := adjoint_apply_compact M hc
  have hU := smooth_lp (adjoint_apply_smooth hM (dx_smooth hφ k))
    (adjoint_apply_compact M (dx_compact hc k))
  have hW := smooth_lp (adjoint_apply_smooth (dx_smooth hM k) hφ)
    (adjoint_apply_compact _ hc)
  have hu := apply_coeff_memLp (dx_smooth hM k) (dx_compact hMc k) hv
  have hw := apply_coeff_memLp hM hMc hV
  have hEq : pair F V = -pair (dx F k) v := h F hF hFc
  change pair φ (u + w) = -pair (dx φ k) (fun x => M x (v x))
  rw [pair_add_right (smooth_lp hφ hc) hu hw,
    ← pair_adjoint (dx M k) φ v, ← pair_adjoint M φ V, ← pair_adjoint M (dx φ k) v]
  change pair W v + pair F V = -pair U v
  rw [hEq, dx_adjoint_apply hM hφ k, pair_add_left hU hW hv]
  abel

private theorem firstWeakJet_sub_fn {f g F G : E4 → C4} {k : Fin 4}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (h₁ : firstWeakJet f F k) (h₂ : firstWeakJet g G k) :
    firstWeakJet (f - g) (F - G) k := by
  intro φ hφ hc
  change pair φ (F - G) = -pair (dx φ k) (f - g)
  rw [pair_sub_right (smooth_lp hφ hc) hF hG, pair_sub_right (smooth_dx_lp hφ hc k) hf hg,
    show pair φ F = -pair (dx φ k) f from h₁ φ hφ hc,
    show pair φ G = -pair (dx φ k) g from h₂ φ hφ hc]
  abel

private theorem firstWeakJet_sum_fn {ι : Type} {s : Finset ι} {f F : ι → E4 → C4} {k : Fin 4}
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) (hF : ∀ i ∈ s, MemLp (F i) 2 volume)
    (h : ∀ i ∈ s, firstWeakJet (f i) (F i) k) :
    firstWeakJet (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, F i x) k := by
  intro φ hφ hc
  change pair φ (fun x => ∑ i ∈ s, F i x) = -pair (dx φ k) (fun x => ∑ i ∈ s, f i x)
  rw [pair_sum_right s hF (smooth_lp hφ hc), pair_sum_right s hf (smooth_dx_lp hφ hc k),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i hi => h i hi φ hφ hc)

theorem the_same_ordered_second_coulomb_derivative_has_its_actual_forcing :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (P : Fin 4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (Q : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (C ε M : ℝ)
    (f : OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.Jet) (u : FieldJet) (j k : Fin 4),
    CompactOperator K P Q C ε → coefficientBounds P Q M →
    OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.actualJetRows K f → FieldRows K u →
    OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q u.1 f.1 →
    ∃ r s t : OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.L,
      (fun x : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => r x) =ᵐ[volume] firstForcing P Q f u j ∧
      (fun x : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => s x) =ᵐ[volume] derivativeOfFirstForcing P Q f u j k ∧
      (fun x : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => t x) =ᵐ[volume] secondForcing P Q f u j k ∧
      OriginalCoulombForcingHasItsActualTwoWeakDerivatives.firstWeakJet r s k ∧ supported K t ∧
      OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q (u.2.2.1 j k) t ∧
      ‖t‖ ≤ ‖f‖ + M * (6 * ‖u.2.1‖ + 8 * ‖u.2.2.1‖ + ‖u.1‖) := by
  intro K P Q C ε M f u j k hOp hM hf hu hWeak
  obtain ⟨r, hrAe, _, hrWeak, _⟩ :=
    the_same_first_coulomb_derivative_has_its_actual_forcing K P Q C ε M f u j hOp hM hf hu hWeak
  let applyM (A : E4 → Op) (v : E4 → C4) (x : E4) : C4 := A x (v x)
  let derivM (A : E4 → Op) (v w : E4 → C4) (x : E4) : C4 := dx A k x (v x) + A x (w x)
  have hDP (i : Fin 4) : ContDiff ℝ ∞ (dx (P i) j) ∧ HasCompactSupport (dx (P i) j) :=
    ⟨dx_smooth (hOp.principal i).1 j, dx_compact (hOp.principal i).2 j⟩
  have hDQ : ContDiff ℝ ∞ (dx Q j) := dx_smooth hOp.lowerSmooth j
  have hDQc : HasCompactSupport (dx Q j) := dx_compact hOp.lowerCompact j
  have hL (i : Fin 4) : MemLp (applyM (dx (P i) j) (u.2.1 i)) 2 volume :=
    apply_coeff_memLp (hDP i).1 (hDP i).2 (Lp.memLp (u.2.1 i))
  have hL' (i : Fin 4) : MemLp (derivM (dx (P i) j) (u.2.1 i) (u.2.2.1 i k)) 2 volume :=
    (apply_coeff_memLp (dx_smooth (hDP i).1 k) (dx_compact (hDP i).2 k) (Lp.memLp (u.2.1 i))).add
      (apply_coeff_memLp (hDP i).1 (hDP i).2 (Lp.memLp (u.2.2.1 i k)))
  have hN : MemLp (applyM (dx Q j) u.1) 2 volume := apply_coeff_memLp hDQ hDQc (Lp.memLp u.1)
  have hN' : MemLp (derivM (dx Q j) u.1 (u.2.1 k)) 2 volume :=
    (apply_coeff_memLp (dx_smooth hDQ k) (dx_compact hDQc k) (Lp.memLp u.1)).add
      (apply_coeff_memLp hDQ hDQc (Lp.memLp (u.2.1 k)))
  have hSum : MemLp (fun x => ∑ i : Fin 4, applyM (dx (P i) j) (u.2.1 i) x) 2 volume :=
    memLp_finsetSum' Finset.univ (fun i _ => hL i)
  have hSum' : MemLp (fun x => ∑ i : Fin 4, derivM (dx (P i) j) (u.2.1 i) (u.2.2.1 i k) x) 2 volume :=
    memLp_finsetSum' Finset.univ (fun i _ => hL' i)
  have hSumJet := firstWeakJet_sum_fn (s := Finset.univ) (fun i _ => hL i) (fun i _ => hL' i)
    (fun i _ => firstWeakJet_coefficient (hDP i).1 (hDP i).2
      (Lp.memLp (u.2.1 i)) (Lp.memLp (u.2.2.1 i k)) (hu.second i k).1)
  have hRawJet :
      firstWeakJet
        (((f.2.1 j : E4 → C4) - fun x => ∑ i : Fin 4, applyM (dx (P i) j) (u.2.1 i) x) -
          applyM (dx Q j) u.1)
        (((f.2.2 j k : E4 → C4) - fun x => ∑ i : Fin 4, derivM (dx (P i) j) (u.2.1 i) (u.2.2.1 i k) x) -
          derivM (dx Q j) u.1 (u.2.1 k)) k :=
    firstWeakJet_sub_fn ((Lp.memLp (f.2.1 j)).sub hSum) hN ((Lp.memLp (f.2.2 j k)).sub hSum') hN'
      (firstWeakJet_sub_fn (Lp.memLp (f.2.1 j)) hSum (Lp.memLp (f.2.2 j k)) hSum' (hf.2.2 j k).1 hSumJet)
      (firstWeakJet_coefficient hDQ hDQc (Lp.memLp u.1) (Lp.memLp (u.2.1 k)) (hu.first k).1)
  have hEqFirst :
      (((f.2.1 j : E4 → C4) - fun x => ∑ i : Fin 4, applyM (dx (P i) j) (u.2.1 i) x) -
        applyM (dx Q j) u.1) = firstForcing P Q f u j := by
    funext x
    simp only [firstForcing, firstCorrection, applyM, Pi.sub_apply, sub_add_eq_sub_sub]
  have hEqDeriv :
      (((f.2.2 j k : E4 → C4) - fun x => ∑ i : Fin 4, derivM (dx (P i) j) (u.2.1 i) (u.2.2.1 i k) x) -
        derivM (dx Q j) u.1 (u.2.1 k)) = derivativeOfFirstForcing P Q f u j k := by
    funext x
    simp only [derivativeOfFirstForcing, derivM, Pi.sub_apply, sub_add_eq_sub_sub]
  have hsMem : MemLp (derivativeOfFirstForcing P Q f u j k) 2 volume :=
    hEqDeriv ▸ ((Lp.memLp (f.2.2 j k)).sub hSum').sub hN'
  let s : L := hsMem.toLp (derivativeOfFirstForcing P Q f u j k)
  have hrsJet : firstWeakJet r s k :=
    firstWeakJet_congr (hEqFirst ▸ hEqDeriv ▸ hRawJet) hrAe.symm hsMem.coeFn_toLp.symm
  have hComm2 :=
    OriginalCoulombSameFieldHasItsActualHigherWeakJets.the_same_weak_row_has_its_actual_differentiated_commutator
      P Q (u.2.1 j) r (fun i => u.2.2.1 j i) k s
      hOp.principal hOp.lowerSmooth hOp.lowerCompact
      (Lp.memLp (u.2.1 j)) (Lp.memLp r) (Lp.memLp s)
      (fun i => ⟨Lp.memLp (u.2.2.1 j i), (hu.second j i).1⟩) hrsJet hrWeak
  have hA1 : ∀ i : Fin 4, ∃ w : L,
      (fun x : E4 => w x) =ᵐ[volume] (fun x => dx (dx (P i) j) k x (u.2.1 i x)) ∧
      supported K w ∧ ‖w‖ ≤ M * ‖u.2.1 i‖ := fun i =>
    the_same_coefficient_product_has_its_actual_supported_l2_value K (dx (dx (P i) j) k) (u.2.1 i) M
      (dx_smooth (hDP i).1 k).continuous hM.1 (hM.2.2.2.2.2.1 i j k) (hu.first i).2
  have hA2 : ∀ i : Fin 4, ∃ w : L,
      (fun x : E4 => w x) =ᵐ[volume] (fun x => dx (P i) j x (u.2.2.1 i k x)) ∧
      supported K w ∧ ‖w‖ ≤ M * ‖u.2.2.1 i k‖ := fun i =>
    the_same_coefficient_product_has_its_actual_supported_l2_value K (dx (P i) j) (u.2.2.1 i k) M
      (hDP i).1.continuous hM.1 (hM.2.2.2.1 i j) (hu.second i k).2
  have hA3 : ∀ i : Fin 4, ∃ w : L,
      (fun x : E4 => w x) =ᵐ[volume] (fun x => dx (P i) k x (u.2.2.1 j i x)) ∧
      supported K w ∧ ‖w‖ ≤ M * ‖u.2.2.1 j i‖ := fun i =>
    the_same_coefficient_product_has_its_actual_supported_l2_value K (dx (P i) k) (u.2.2.1 j i) M
      (dx_smooth (hOp.principal i).1 k).continuous hM.1 (hM.2.2.2.1 i k) (hu.second j i).2
  choose w1 hw1 using hA1
  choose w2 hw2 using hA2
  choose w3 hw3 using hA3
  obtain ⟨wq2, hwq2Ae, hwq2Supp, hwq2Norm⟩ :=
    the_same_coefficient_product_has_its_actual_supported_l2_value K (dx (dx Q j) k) u.1 M
      (dx_smooth hDQ k).continuous hM.1 (hM.2.2.2.2.2.2 j k) hu.valueSupported
  obtain ⟨wq1k, hwq1kAe, hwq1kSupp, hwq1kNorm⟩ :=
    the_same_coefficient_product_has_its_actual_supported_l2_value K (dx Q j) (u.2.1 k) M
      hDQ.continuous hM.1 (hM.2.2.2.2.1 j) (hu.first k).2
  obtain ⟨wq1j, hwq1jAe, hwq1jSupp, hwq1jNorm⟩ :=
    the_same_coefficient_product_has_its_actual_supported_l2_value K (dx Q k) (u.2.1 j) M
      (dx_smooth hOp.lowerSmooth k).continuous hM.1 (hM.2.2.2.2.1 k) (hu.first j).2
  let t : L :=
    f.2.2 j k - (∑ i : Fin 4, (w1 i + w2 i)) - wq2 - wq1k - ((∑ i : Fin 4, w3 i) + wq1j)
  have htAe : (fun x : E4 => t x) =ᵐ[volume] secondForcing P Q f u j k := by
    have hAll1 : ∀ᵐ x ∂(volume : Measure E4), ∀ i : Fin 4, w1 i x = dx (dx (P i) j) k x (u.2.1 i x) :=
      ae_all_iff.2 fun i => (hw1 i).1
    have hAll2 : ∀ᵐ x ∂(volume : Measure E4), ∀ i : Fin 4, w2 i x = dx (P i) j x (u.2.2.1 i k x) :=
      ae_all_iff.2 fun i => (hw2 i).1
    have hAll3 : ∀ᵐ x ∂(volume : Measure E4), ∀ i : Fin 4, w3 i x = dx (P i) k x (u.2.2.1 j i x) :=
      ae_all_iff.2 fun i => (hw3 i).1
    have hAll12 : ∀ᵐ x ∂(volume : Measure E4), ∀ i : Fin 4, (w1 i + w2 i : L) x = w1 i x + w2 i x :=
      ae_all_iff.2 fun i => Lp.coeFn_add (w1 i) (w2 i)
    filter_upwards
      [Lp.coeFn_sub (f.2.2 j k - (∑ i : Fin 4, (w1 i + w2 i)) - wq2 - wq1k) ((∑ i : Fin 4, w3 i) + wq1j),
       Lp.coeFn_sub (f.2.2 j k - (∑ i : Fin 4, (w1 i + w2 i)) - wq2) wq1k,
       Lp.coeFn_sub (f.2.2 j k - (∑ i : Fin 4, (w1 i + w2 i))) wq2,
       Lp.coeFn_sub (f.2.2 j k) (∑ i : Fin 4, (w1 i + w2 i)),
       Lp.coeFn_add (∑ i : Fin 4, w3 i) wq1j,
       lp_coeFn_sum Finset.univ (fun i => w1 i + w2 i),
       lp_coeFn_sum Finset.univ w3,
       hAll12, hAll1, hAll2, hAll3, hwq2Ae, hwq1kAe, hwq1jAe]
      with x hs1 hs2 hs3 hs4 ha3 hsum12 hsum3 h12 h1 h2 h3 hq2 hqk hqj
    rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hs3, Pi.sub_apply, hs4, Pi.sub_apply,
      ha3, Pi.add_apply, hsum12, hsum3, hq2, hqk, hqj]
    simp only [secondForcing, derivativeOfFirstForcing, firstCorrection, h12, h1, h2, h3]
  have htSupp : supported K t := by
    have hAll1 : ∀ᵐ x ∂(volume : Measure E4), ∀ i : Fin 4, x ∉ K → w1 i x = 0 :=
      ae_all_iff.2 fun i => (hw1 i).2.1
    have hAll2 : ∀ᵐ x ∂(volume : Measure E4), ∀ i : Fin 4, x ∉ K → w2 i x = 0 :=
      ae_all_iff.2 fun i => (hw2 i).2.1
    have hAll3 : ∀ᵐ x ∂(volume : Measure E4), ∀ i : Fin 4, x ∉ K → w3 i x = 0 :=
      ae_all_iff.2 fun i => (hw3 i).2.1
    have hAll12 : ∀ᵐ x ∂(volume : Measure E4), ∀ i : Fin 4, (w1 i + w2 i : L) x = w1 i x + w2 i x :=
      ae_all_iff.2 fun i => Lp.coeFn_add (w1 i) (w2 i)
    filter_upwards
      [Lp.coeFn_sub (f.2.2 j k - (∑ i : Fin 4, (w1 i + w2 i)) - wq2 - wq1k) ((∑ i : Fin 4, w3 i) + wq1j),
       Lp.coeFn_sub (f.2.2 j k - (∑ i : Fin 4, (w1 i + w2 i)) - wq2) wq1k,
       Lp.coeFn_sub (f.2.2 j k - (∑ i : Fin 4, (w1 i + w2 i))) wq2,
       Lp.coeFn_sub (f.2.2 j k) (∑ i : Fin 4, (w1 i + w2 i)),
       Lp.coeFn_add (∑ i : Fin 4, w3 i) wq1j,
       lp_coeFn_sum Finset.univ (fun i => w1 i + w2 i),
       lp_coeFn_sum Finset.univ w3,
       (hf.2.2 j k).2, hAll12, hAll1, hAll2, hAll3, hwq2Supp, hwq1kSupp, hwq1jSupp]
      with x hs1 hs2 hs3 hs4 ha3 hsum12 hsum3 hfjk h12 h1 h2 h3 hq2 hqk hqj hxK
    rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hs3, Pi.sub_apply, hs4, Pi.sub_apply,
      ha3, Pi.add_apply, hsum12, hsum3, hfjk hxK, hq2 hxK, hqk hxK, hqj hxK]
    simp only [h12, h1 _ hxK, h2 _ hxK, h3 _ hxK, add_zero, Finset.sum_const_zero, sub_zero]
  have htRawAe :
      (fun x : E4 => s x - (∑ i : Fin 4, dx (P i) k x (u.2.2.1 j i x)) - dx Q k x (u.2.1 j x)) =ᵐ[volume]
      (fun x : E4 => t x) := by
    filter_upwards [hsMem.coeFn_toLp, htAe] with x hsx htx
    rw [hsx, htx]
    simp only [secondForcing, firstCorrection, sub_add_eq_sub_sub]
  have htWeak : weakFirstOrder P Q (u.2.2.1 j k) t :=
    weakFirstOrder_congr hComm2.2 EventuallyEq.rfl htRawAe
  have hS12 : ‖∑ i : Fin 4, (w1 i + w2 i)‖ ≤ 4 * (M * ‖u.2.1‖ + M * ‖u.2.2.1‖) := by
    calc
      ‖∑ i : Fin 4, (w1 i + w2 i)‖ ≤ ∑ i : Fin 4, ‖w1 i + w2 i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, (M * ‖u.2.1‖ + M * ‖u.2.2.1‖) := Finset.sum_le_sum fun i _ => by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (hw1 i).2.2.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u.2.1 i) hM.1)
        · exact (hw2 i).2.2.trans (mul_le_mul_of_nonneg_left
            ((norm_le_pi_norm (u.2.2.1 i) k).trans (norm_le_pi_norm u.2.2.1 i)) hM.1)
      _ = 4 * (M * ‖u.2.1‖ + M * ‖u.2.2.1‖) := by simp [mul_add]
  have hS3 : ‖∑ i : Fin 4, w3 i‖ ≤ 4 * (M * ‖u.2.2.1‖) := by
    calc
      ‖∑ i : Fin 4, w3 i‖ ≤ ∑ i : Fin 4, ‖w3 i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, M * ‖u.2.2.1‖ := Finset.sum_le_sum fun i _ =>
        (hw3 i).2.2.trans (mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm (u.2.2.1 j) i).trans (norm_le_pi_norm u.2.2.1 j)) hM.1)
      _ = 4 * (M * ‖u.2.2.1‖) := by simp
  have hq1kB : ‖wq1k‖ ≤ M * ‖u.2.1‖ :=
    hwq1kNorm.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u.2.1 k) hM.1)
  have hq1jB : ‖wq1j‖ ≤ M * ‖u.2.1‖ :=
    hwq1jNorm.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u.2.1 j) hM.1)
  have htNorm : ‖t‖ ≤ ‖f‖ + M * (6 * ‖u.2.1‖ + 8 * ‖u.2.2.1‖ + ‖u.1‖) := by
    have h1 := norm_sub_le (f.2.2 j k - (∑ i : Fin 4, (w1 i + w2 i)) - wq2 - wq1k)
      ((∑ i : Fin 4, w3 i) + wq1j)
    have h2 := norm_sub_le (f.2.2 j k - (∑ i : Fin 4, (w1 i + w2 i)) - wq2) wq1k
    have h3 := norm_sub_le (f.2.2 j k - (∑ i : Fin 4, (w1 i + w2 i))) wq2
    have h4 := norm_sub_le (f.2.2 j k) (∑ i : Fin 4, (w1 i + w2 i))
    have h5 := norm_add_le (∑ i : Fin 4, w3 i) wq1j
    have hfB : ‖f.2.2 j k‖ ≤ ‖f‖ := jet_second_norm_le f j k
    change ‖f.2.2 j k - (∑ i : Fin 4, (w1 i + w2 i)) - wq2 - wq1k - ((∑ i : Fin 4, w3 i) + wq1j)‖ ≤ _
    linarith
  exact ⟨r, s, t, hrAe, hsMem.coeFn_toLp, htAe, hrsJet, htSupp, htWeak, htNorm⟩

/-! Theorem 7: Compact Coulomb field H²/H³ weak jet existence via AGY132. -/

theorem the_same_compact_coulomb_field_has_its_actual_three_weak_jets :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (P : Fin 4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (Q : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (C ε : ℝ)
    (f : OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.Jet)
    (v : OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.L),
    CompactOperator K P Q C ε →
    OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.actualJetRows K f → supported K v →
    OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q v f.1 →
    ∃ u : FieldJet, u.1 = v ∧ FieldRows K u := by
  intro K P Q C ε f v hOp hf hv hWeak
  obtain ⟨hvMem, hvSupp, hvAe⟩ := supportedValue_spec hOp.compact hv
  obtain ⟨hf0Mem, hf0Supp, hf0Ae⟩ := supportedValue_spec hOp.compact hf.1
  have hf1Spec (j : Fin 4) := supportedValue_spec hOp.compact (hf.2.1 j).2
  have hf2Spec (j k : Fin 4) := supportedValue_spec hOp.compact (hf.2.2 j k).2
  have hWeak' : weakFirstOrder P Q (supportedValue K v) (supportedValue K f.1) :=
    weakFirstOrder_congr hWeak hvAe hf0Ae
  obtain ⟨J, D, R, hJ, hD, hR, hJS, hDS, hRS⟩ :=
    OriginalCoulombSameFieldHasItsActualHigherWeakJets.the_same_original_compact_coulomb_field_has_its_actual_h2_h3_jets
      P Q K (supportedValue K v) (supportedValue K f.1)
      (fun j => supportedValue K (f.2.1 j)) (fun j k => supportedValue K (f.2.2 j k)) C ε
      hOp.principal hOp.lowerSmooth hOp.lowerCompact hOp.compact
      hvSupp hf0Supp hvMem hf0Mem hWeak'
      (fun j => ⟨(hf1Spec j).2.1, (hf1Spec j).1,
        firstWeakJet_congr (hf.2.1 j).1 hf0Ae (hf1Spec j).2.2⟩)
      (fun j k => ⟨(hf2Spec j k).2.1, (hf2Spec j k).1,
        firstWeakJet_congr (hf.2.2 j k).1 (hf1Spec j).2.2 (hf2Spec j k).2.2⟩)
      hOp.nonneg hOp.radius hOp.smoothEstimate
  refine ⟨(v, J, D, R), rfl, hv,
    fun i => ⟨firstWeakJet_congr (hJ i) hvAe.symm EventuallyEq.rfl, hJS i⟩,
    fun i j => ⟨hD i j, hDS i j⟩,
    fun i j k => ⟨hR i j k, hRS i j k⟩⟩

/-! Theorem 8: Uniqueness of actual weak jets from L² test-function orthogonality. -/

theorem the_same_compact_coulomb_value_has_unique_actual_jets :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4) (u v : FieldJet),
    FieldRows K u → FieldRows K v → u.1 = v.1 → u = v := by
  intro K u v hu hv h1
  have h2 : u.2.1 = v.2.1 := by
    funext i
    exact firstWeakJet_unique (hu.first i).1 (h1 ▸ (hv.first i).1)
  have h3 : u.2.2.1 = v.2.2.1 := by
    funext i j
    exact firstWeakJet_unique (hu.second i j).1 (congrFun h2 i ▸ (hv.second i j).1)
  have h4 : u.2.2.2 = v.2.2.2 := by
    funext i j k
    exact firstWeakJet_unique (hu.third i j k).1 (congrFun (congrFun h3 i) j ▸ (hv.third i j k).1)
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-! Theorem 9: Difference of two actual Coulomb graphs preserves rows and weak equation. -/

private theorem supported_sub {K : Set E4} {a b : L} (ha : supported K a) (hb : supported K b) :
    supported K (a - b) := by
  filter_upwards [Lp.coeFn_sub a b, ha, hb] with x hsub hax hbx hxK
  rw [hsub, Pi.sub_apply, hax hxK, hbx hxK, sub_self]

private theorem firstWeakJet_sub_lp {a da b db : L} {i : Fin 4}
    (h1 : firstWeakJet a da i) (h2 : firstWeakJet b db i) :
    firstWeakJet (a - b : L) (da - db : L) i := by
  intro φ hφ hc
  have hφL := smooth_lp hφ hc
  have hdφL := smooth_dx_lp hφ hc i
  have hL : (fun x : E4 => inner ℂ (φ x) ((da - db : L) x)) =ᵐ[volume]
      fun x => inner ℂ (φ x) (da x) - inner ℂ (φ x) (db x) := by
    filter_upwards [Lp.coeFn_sub da db] with x hx
    rw [hx, Pi.sub_apply, inner_sub_right]
  have hR : (fun x : E4 => inner ℂ (dx φ i x) ((a - b : L) x)) =ᵐ[volume]
      fun x => inner ℂ (dx φ i x) (a x) - inner ℂ (dx φ i x) (b x) := by
    filter_upwards [Lp.coeFn_sub a b] with x hx
    rw [hx, Pi.sub_apply, inner_sub_right]
  change (∫ x : E4, inner ℂ (φ x) ((da - db : L) x)) =
    -(∫ x : E4, inner ℂ (dx φ i x) ((a - b : L) x))
  rw [integral_congr_ae hL, integral_congr_ae hR,
    integral_sub (integrable_pair hφL (Lp.memLp da)) (integrable_pair hφL (Lp.memLp db)),
    integral_sub (integrable_pair hdφL (Lp.memLp a)) (integrable_pair hdφL (Lp.memLp b)),
    h1 φ hφ hc, h2 φ hφ hc]
  abel

theorem the_same_coulomb_graphs_have_their_actual_difference :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (P : Fin 4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (Q : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (f g : OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.Jet) (u v : FieldJet),
    OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.actualJetRows K f →
    OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.actualJetRows K g →
    FieldRows K u → FieldRows K v →
    OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q u.1 f.1 →
    OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q v.1 g.1 →
    OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.actualJetRows K (f - g) ∧
    FieldRows K (u - v) ∧
    OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q (u - v).1 (f - g).1 := by
  intro K P Q f g u v hf hg hu hv hwU hwV
  refine ⟨⟨supported_sub hf.1 hg.1,
      fun i => ⟨firstWeakJet_sub_lp (hf.2.1 i).1 (hg.2.1 i).1, supported_sub (hf.2.1 i).2 (hg.2.1 i).2⟩,
      fun i j => ⟨firstWeakJet_sub_lp (hf.2.2 i j).1 (hg.2.2 i j).1,
        supported_sub (hf.2.2 i j).2 (hg.2.2 i j).2⟩⟩,
    ⟨supported_sub hu.valueSupported hv.valueSupported,
      fun i => ⟨firstWeakJet_sub_lp (hu.first i).1 (hv.first i).1,
        supported_sub (hu.first i).2 (hv.first i).2⟩,
      fun i j => ⟨firstWeakJet_sub_lp (hu.second i j).1 (hv.second i j).1,
        supported_sub (hu.second i j).2 (hv.second i j).2⟩,
      fun i j k => ⟨firstWeakJet_sub_lp (hu.third i j k).1 (hv.third i j k).1,
        supported_sub (hu.third i j k).2 (hv.third i j k).2⟩⟩, ?_⟩
  intro φ hφ hc
  let a : E4 → C4 := fun x =>
    -(∑ i : Fin 4, fderiv ℝ (fun y => (P i y).adjoint (φ y)) x (basis i)) + (Q x).adjoint (φ x)
  have hfInt : Integrable (fun x : E4 => inner ℂ (φ x) (f.1 x)) volume := (hwU φ hφ hc).1
  have huInt : Integrable (fun x : E4 => inner ℂ (a x) (u.1 x)) volume := (hwU φ hφ hc).2.1
  have hEqU : (∫ x : E4, inner ℂ (φ x) (f.1 x)) = ∫ x : E4, inner ℂ (a x) (u.1 x) := (hwU φ hφ hc).2.2
  have hgInt : Integrable (fun x : E4 => inner ℂ (φ x) (g.1 x)) volume := (hwV φ hφ hc).1
  have hvInt : Integrable (fun x : E4 => inner ℂ (a x) (v.1 x)) volume := (hwV φ hφ hc).2.1
  have hEqV : (∫ x : E4, inner ℂ (φ x) (g.1 x)) = ∫ x : E4, inner ℂ (a x) (v.1 x) := (hwV φ hφ hc).2.2
  have hFgAe : (fun x : E4 => inner ℂ (φ x) (f.1 x) - inner ℂ (φ x) (g.1 x)) =ᵐ[volume]
      fun x => inner ℂ (φ x) ((f - g).1 x) := by
    filter_upwards [Lp.coeFn_sub f.1 g.1] with x hx
    change inner ℂ (φ x) (f.1 x) - inner ℂ (φ x) (g.1 x) = inner ℂ (φ x) ((f.1 - g.1 : L) x)
    rw [hx, Pi.sub_apply, inner_sub_right]
  have hUvAe : (fun x : E4 => inner ℂ (a x) (u.1 x) - inner ℂ (a x) (v.1 x)) =ᵐ[volume]
      fun x => inner ℂ (a x) ((u - v).1 x) := by
    filter_upwards [Lp.coeFn_sub u.1 v.1] with x hx
    change inner ℂ (a x) (u.1 x) - inner ℂ (a x) (v.1 x) = inner ℂ (a x) ((u.1 - v.1 : L) x)
    rw [hx, Pi.sub_apply, inner_sub_right]
  change Integrable (fun x => inner ℂ (φ x) ((f - g).1 x)) volume ∧
    Integrable (fun x => inner ℂ (a x) ((u - v).1 x)) volume ∧
    (∫ x : E4, inner ℂ (φ x) ((f - g).1 x)) = ∫ x : E4, inner ℂ (a x) ((u - v).1 x)
  refine ⟨(hfInt.sub hgInt).congr hFgAe, (huInt.sub hvInt).congr hUvAe, ?_⟩
  rw [← integral_congr_ae hFgAe, ← integral_congr_ae hUvAe,
    integral_sub hfInt hgInt, integral_sub huInt hvInt, hEqU, hEqV]

/-! Theorem 10: Quantitative full third-order graph estimate. -/

theorem the_same_compact_coulomb_graph_has_its_actual_third_order_bound :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (P : Fin 4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (Q : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (C ε M : ℝ)
    (f : OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.Jet) (u : FieldJet),
    CompactOperator K P Q C ε → coefficientBounds P Q M →
    OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.actualJetRows K f → FieldRows K u →
    OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q u.1 f.1 →
    ‖u‖ ≤ fieldBound C M * (‖u.1‖ + ‖f‖) := by
  intro K P Q C ε M f u hOp hM hf hu hWeak
  let C₂ : ℝ := C * (1 + M * (4 * C + 1))
  let C₃ : ℝ := C * (1 + M * (6 * C + 8 * C₂ + 1))
  let S : ℝ := ‖u.1‖ + ‖f‖
  have hC0 : 0 ≤ C := hOp.nonneg
  have hM0 : 0 ≤ M := hM.1
  have hC₂0 : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₃0 : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  have hS0 : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hB0 : 0 ≤ fieldBound C M * S := by
    change 0 ≤ (1 + C + C₂ + C₃) * S
    positivity
  have hU1 : ‖u.2.1‖ ≤ C * S := by
    obtain ⟨J, hJ⟩ := the_same_compact_l2_pair_has_its_actual_estimated_first_jets
      K P Q C ε u.1 f.1 hOp hu.valueSupported hf.1 hWeak
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hS0)).2 fun i => ?_
    have hEq : u.2.1 i = J i := firstWeakJet_unique (hu.first i).1 (hJ i).1
    rw [hEq]
    have hf1 : ‖f.1‖ ≤ S := (jet_fst_norm_le f).trans (le_add_of_nonneg_left (norm_nonneg _))
    exact (hJ i).2.2.trans (mul_le_mul_of_nonneg_left hf1 hC0)
  have hU2 : ‖u.2.2.1‖ ≤ C₂ * S := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC₂0 hS0)).2 fun j =>
      (pi_norm_le_iff_of_nonneg (mul_nonneg hC₂0 hS0)).2 fun k => ?_
    obtain ⟨r, _, hrSupp, hrWeak, hrNorm⟩ :=
      the_same_first_coulomb_derivative_has_its_actual_forcing K P Q C ε M f u j hOp hM hf hu hWeak
    obtain ⟨J', hJ'⟩ := the_same_compact_l2_pair_has_its_actual_estimated_first_jets
      K P Q C ε (u.2.1 j) r hOp (hu.first j).2 hrSupp hrWeak
    have hEq : u.2.2.1 j k = J' k := firstWeakJet_unique (hu.second j k).1 (hJ' k).1
    rw [hEq]
    have hrS : ‖r‖ ≤ (1 + M * (4 * C + 1)) * S := by
      have h1 : 4 * ‖u.2.1‖ + ‖u.1‖ ≤ (4 * C + 1) * S := by
        have hu1S : ‖u.1‖ ≤ S := le_add_of_nonneg_right (norm_nonneg _)
        linarith
      have hfS : ‖f‖ ≤ S := le_add_of_nonneg_left (norm_nonneg _)
      have hMul := mul_le_mul_of_nonneg_left h1 hM0
      linarith
    calc
      ‖J' k‖ ≤ C * ‖r‖ := (hJ' k).2.2
      _ ≤ C * ((1 + M * (4 * C + 1)) * S) := mul_le_mul_of_nonneg_left hrS hC0
      _ = C₂ * S := by dsimp only [C₂]; ring
  have hU3 : ‖u.2.2.2‖ ≤ C₃ * S := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC₃0 hS0)).2 fun j =>
      (pi_norm_le_iff_of_nonneg (mul_nonneg hC₃0 hS0)).2 fun k =>
        (pi_norm_le_iff_of_nonneg (mul_nonneg hC₃0 hS0)).2 fun l => ?_
    obtain ⟨_, _, t, _, _, _, _, htSupp, htWeak, htNorm⟩ :=
      the_same_ordered_second_coulomb_derivative_has_its_actual_forcing
        K P Q C ε M f u j k hOp hM hf hu hWeak
    obtain ⟨J'', hJ''⟩ := the_same_compact_l2_pair_has_its_actual_estimated_first_jets
      K P Q C ε (u.2.2.1 j k) t hOp (hu.second j k).2 htSupp htWeak
    have hEq : u.2.2.2 j k l = J'' l := firstWeakJet_unique (hu.third j k l).1 (hJ'' l).1
    rw [hEq]
    have htS : ‖t‖ ≤ (1 + M * (6 * C + 8 * C₂ + 1)) * S := by
      have h1 : 6 * ‖u.2.1‖ + 8 * ‖u.2.2.1‖ + ‖u.1‖ ≤ (6 * C + 8 * C₂ + 1) * S := by
        have hu1S : ‖u.1‖ ≤ S := le_add_of_nonneg_right (norm_nonneg _)
        linarith
      have hfS : ‖f‖ ≤ S := le_add_of_nonneg_left (norm_nonneg _)
      have hMul := mul_le_mul_of_nonneg_left h1 hM0
      linarith
    calc
      ‖J'' l‖ ≤ C * ‖t‖ := (hJ'' l).2.2
      _ ≤ C * ((1 + M * (6 * C + 8 * C₂ + 1)) * S) := mul_le_mul_of_nonneg_left htS hC0
      _ = C₃ * S := by dsimp only [C₃]; ring
  have hFBEq : fieldBound C M * S = (1 + C + C₂ + C₃) * S := rfl
  rw [hFBEq]
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩⟩
  · have hu1S : ‖u.1‖ ≤ S := le_add_of_nonneg_right (norm_nonneg _)
    have hGe : 1 * S ≤ (1 + C + C₂ + C₃) * S :=
      mul_le_mul_of_nonneg_right (by linarith) hS0
    linarith
  · exact hU1.trans (mul_le_mul_of_nonneg_right (by linarith) hS0)
  · exact hU2.trans (mul_le_mul_of_nonneg_right (by linarith) hS0)
  · exact hU3.trans (mul_le_mul_of_nonneg_right (by linarith) hS0)

/-! Theorem 11: Strong convergence through the full third weak Coulomb graph. -/

theorem the_same_actual_coulomb_fields_converge_in_their_full_third_graph :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (P : Fin 4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (Q : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (C ε : ℝ)
    (f : ℕ → OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.Jet)
    (g : OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.Jet)
    (v : ℕ → OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.L)
    (w : OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.L),
    CompactOperator K P Q C ε →
    (∀ n, OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.actualJetRows K (f n) ∧
      supported K (v n) ∧ OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q (v n) (f n).1) →
    OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.actualJetRows K g →
    supported K w → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q w g.1 →
    Tendsto f atTop (𝓝 g) → Tendsto v atTop (𝓝 w) →
    ∃ (u : ℕ → FieldJet) (z : FieldJet),
      (∀ n, (u n).1 = v n ∧ FieldRows K (u n)) ∧ z.1 = w ∧ FieldRows K z ∧
      Tendsto u atTop (𝓝 z) := by
  intro K P Q C ε f g v w hOp hfn hg hw hwg hfLim hvLim
  obtain ⟨M, hM⟩ := the_same_compact_operator_has_two_bounded_coefficient_derivatives K P Q C ε hOp
  have hExU : ∀ n, ∃ un : FieldJet, un.1 = v n ∧ FieldRows K un := fun n =>
    the_same_compact_coulomb_field_has_its_actual_three_weak_jets
      K P Q C ε (f n) (v n) hOp (hfn n).1 (hfn n).2.1 (hfn n).2.2
  choose u hu using hExU
  obtain ⟨z, hz1, hzRows⟩ :=
    the_same_compact_coulomb_field_has_its_actual_three_weak_jets K P Q C ε g w hOp hg hw hwg
  refine ⟨u, z, hu, hz1, hzRows, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hEst : ∀ n, ‖u n - z‖ ≤ fieldBound C M * (‖v n - w‖ + ‖f n - g‖) := by
    intro n
    have hDiff := the_same_coulomb_graphs_have_their_actual_difference
      K P Q (f n) g (u n) z (hfn n).1 hg (hu n).2 hzRows
      ((hu n).1.symm ▸ (hfn n).2.2) (hz1.symm ▸ hwg)
    have hB := the_same_compact_coulomb_graph_has_its_actual_third_order_bound
      K P Q C ε M (f n - g) (u n - z) hOp hM hDiff.1 hDiff.2.1 hDiff.2.2
    have hVSub : (u n - z).1 = v n - w := by
      change (u n).1 - z.1 = v n - w
      rw [(hu n).1, hz1]
    rwa [hVSub] at hB
  have hRhsLim : Tendsto (fun n => fieldBound C M * (‖v n - w‖ + ‖f n - g‖)) atTop (𝓝 0) := by
    have hv0 : Tendsto (fun n => ‖v n - w‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hvLim
    have hf0 : Tendsto (fun n => ‖f n - g‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hfLim
    simpa only [add_zero, mul_zero] using (hv0.add hf0).const_mul (fieldBound C M)
  exact squeeze_zero (fun _ => norm_nonneg _) hEst hRhsLim

/-! Theorem 12: Holonomy series from AGY141 supplies strong third-order Coulomb convergence. -/

private theorem jet_eq_of_ae_eq {p q : Jet}
    (h0 : (fun x : E4 => p.1 x) =ᵐ[volume] fun x => q.1 x)
    (h1 : ∀ i, (fun x : E4 => p.2.1 i x) =ᵐ[volume] fun x => q.2.1 i x)
    (h2 : ∀ i j, (fun x : E4 => p.2.2 i j x) =ᵐ[volume] fun x => q.2.2 i j x) :
    p = q :=
  Prod.ext (Lp.ext h0) (Prod.ext (funext fun i => Lp.ext (h1 i))
    (funext fun i => funext fun j => Lp.ext (h2 i j)))

theorem the_same_holonomy_series_supplies_the_actual_strong_third_coulomb_graph :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (χ : ℕ → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → ℝ)
    (a : ℕ → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.C4) (m : ℕ → NNReal)
    (A : ℕ → ℕ → OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Generator)
    (U : ℕ → ℕ → OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Propagator)
    (V : ℕ → OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Propagator)
    (D : ℕ → OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.D1)
    (H : ℕ → OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.D2)
    (δ : ℕ → ℕ → NNReal) (c b : ℕ → ℝ)
    (p : ℕ → ℕ → OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.Jet)
    (q : ℕ → OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.Jet)
    (P : Fin 4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (Q : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (C ε : ℝ)
    (v : ℕ → OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.L)
    (w : OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.L),
    CompactOperator K P Q C ε →
    (∀ n, OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.compactCutRows K (χ n) (m n) ∧
      OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.sameCutApproximation K (A n) (U n) (V n) (D n) (H n) (δ n)) →
    OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.uniformReadEnvelope χ a U b →
    Summable (fun n => |c n| * b n) →
    (∀ t n, OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.readsSmoothAtom (p t n) (χ n) (U n t) (a n)) →
    (∀ n, OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets.sameAtomJets K (χ n) (V n) (D n) (H n) (a n) (q n).1 (q n).2.1 (q n).2.2) →
    (∀ t, supported K (v t) ∧
      OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q (v t)
        (OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.series c (p t)).1) →
    supported K w →
    OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder P Q w
      (OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.series c q).1 →
    Tendsto v atTop (𝓝 w) →
    ∃ (u : ℕ → FieldJet) (z : FieldJet),
      (∀ t, OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.actualJetRows K
        (OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.series c (p t)) ∧
        (u t).1 = v t ∧ FieldRows K (u t)) ∧
      OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.actualJetRows K
        (OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.series c q) ∧
      z.1 = w ∧ FieldRows K z ∧
      Tendsto (fun t => OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.series c (p t))
        atTop (𝓝 (OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.series c q)) ∧
      Tendsto u atTop (𝓝 z) := by
  intro K χ a m A U V D H δ c b p q P Q C ε v w hOp hFamily hEnv hSum hpRead hqJets hvt hw hwg hvLim
  obtain ⟨p', q', hp'Read, hq'Jets, hRowsP', hRowsQ', hSeriesLim'⟩ :=
    OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits.the_original_holonomy_series_has_its_same_strong_three_jet_limit
      K χ a m A U V D H δ c b hOp.compact hFamily hEnv hSum
  have hpEq : p' = p := by
    funext t n
    exact jet_eq_of_ae_eq
      ((hp'Read t n).1.trans (hpRead t n).1.symm)
      (fun i => ((hp'Read t n).2.1 i).trans ((hpRead t n).2.1 i).symm)
      (fun i j => ((hp'Read t n).2.2 i j).trans ((hpRead t n).2.2 i j).symm)
  have hqEq : q' = q := by
    funext n
    exact jet_eq_of_ae_eq
      ((hq'Jets n).1.trans (hqJets n).1.symm)
      (fun i => ((hq'Jets n).2.1 i).1.trans ((hqJets n).2.1 i).1.symm)
      (fun i j => ((hq'Jets n).2.2 i j).1.trans ((hqJets n).2.2 i j).1.symm)
  subst hpEq
  subst hqEq
  obtain ⟨u, z, hu, hz1, hzRows, huLim⟩ :=
    the_same_actual_coulomb_fields_converge_in_their_full_third_graph
      K P Q C ε (fun t => series c (p' t)) (series c q') v w hOp
      (fun t => ⟨hRowsP' t, (hvt t).1, (hvt t).2⟩) hRowsQ' hw hwg hSeriesLim' hvLim
  exact ⟨u, z, fun t => ⟨hRowsP' t, (hu t).1, (hu t).2⟩, hRowsQ', hz1, hzRows, hSeriesLim', huLim⟩

end KnotHolonomy.ProofExecution20261113.OriginalHolonomyCoulombFieldsHaveTheirActualStrongThirdJets
