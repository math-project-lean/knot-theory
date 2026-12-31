import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndStripProfilesHaveEveryUniformOrdinaryDerivative


private theorem higherSupport (f : ℝ → ℝ) (j : ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => rw [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

private theorem compactFamilyBound {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (hs : ∀ i, Continuous (f i))
    (hc : ∀ i, HasCompactSupport (f i)) :
    ∃ D > (0 : ℝ), ∀ i t, |f i t| ≤ D := by
  classical
  have hBound (i : ι) : ∃ B : ℝ, ∀ t, |f i t| ≤ B := by
    simpa only [Real.norm_eq_abs] using (hs i).bounded_above_of_compact_support (hc i)
  choose B hB using hBound
  have hNonneg (i : ι) : 0 ≤ B i := (abs_nonneg (f i 0)).trans (hB i 0)
  have hsum : 0 ≤ ∑ i, B i := Finset.sum_nonneg (fun i _ => hNonneg i)
  refine ⟨1 + ∑ i, B i, by linarith, ?_⟩
  intro i t
  have hi : B i ≤ ∑ i, B i :=
    Finset.single_le_sum (fun j _ => hNonneg j) (Finset.mem_univ i)
  linarith [hB i t]

theorem the_actual_end_strip_and_plateau_profiles_have_uniform_supported_derivatives_at_every_finite_order :
let tr := Real.smoothTransition;
let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * tr (t - 2));
let step := fun t : ℝ => tr (2 * (t - 3 / 2));
let A := fun m : ℕ => Icc ((3 / 2 : ℝ) + m) (3 + m);
let B := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
let b := fun (m : ℕ) (t : ℝ) => step (t - m) - step (t - (m + 1 : ℕ));
let c := fun (p : Fin 2) (m : ℕ) (t : ℝ) => cut t ^ (p.val + 1) * b m t;
let σ := fun t : ℝ => tr (8 * (t - 11 / 8)) * tr (8 * (25 / 8 - t));
let plate := fun (m : ℕ) (t : ℝ) => σ (t-m);
(∀ m, ContDiff ℝ ∞ (b m) ∧ ContDiff ℝ ∞ (plate m)) ∧
(∀ p m, ContDiff ℝ ∞ (c p m)) ∧
(∀ j m, tsupport (iteratedDeriv j (b m)) ⊆ A m ∧
  tsupport (iteratedDeriv j (plate m)) ⊆ Icc ((11 / 8 : ℝ) + m) (25 / 8 + m)) ∧
(∀ j p m, tsupport (iteratedDeriv j (c p m)) ⊆ A m) ∧
(∀ j m t, iteratedDeriv j (b m) t = iteratedDeriv j (b 0) (t-m) ∧
  iteratedDeriv j (plate m) t = iteratedDeriv j σ (t-m)) ∧
(∀ j p m, 2 ≤ m → ∀ t, iteratedDeriv j (c p m) t = iteratedDeriv j (b 0) (t-m)) ∧
(∀ k : ℕ, ∃ D > (0 : ℝ), ∀ j ≤ k, ∀ p m t,
  |iteratedDeriv j (c p m) t| ≤ D ∧ |iteratedDeriv j (plate m) t| ≤ D) ∧
(∀ j p m t, t ∉ B m →
  iteratedDeriv j (c p m) t = 0 ∧ iteratedDeriv j (plate m) t = 0) ∧
∀ p (t : ℝ), HasSum (fun m : ℕ => c p m t) (cut t ^ (p.val + 1)) := by
  classical
  intro tr cut step A B b c σ plate
  have hOld :=
    OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips.the_same_original_end_cutoff_and_square_have_uniform_translated_strip_partition.{0}
  obtain ⟨hInterval, _, _, hBValues, hCuts, hSum, _⟩ := hOld
  have hBTrans (m : ℕ) (t : ℝ) : b m t = b 0 (t-m) := (hBValues m t).1
  have hCsmooth (p : Fin 2) (m : ℕ) : ContDiff ℝ ∞ (c p m) := (hCuts p m).1
  have hC0 (p : Fin 2) (m : ℕ) : tsupport (c p m) ⊆ A m := (hCuts p m).2.1
  have hStepZero {t : ℝ} (ht : t ≤ 3/2) : step t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hStepOne {t : ℝ} (ht : 2 ≤ t) : step t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hB0 (m : ℕ) : tsupport (b m) ⊆ A m := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra h
    apply ht
    change ¬ ((3/2 : ℝ) + m ≤ t ∧ t ≤ 3 + m) at h
    change step (t-m) - step (t-(m+1 : ℕ)) = 0
    simp only [Nat.cast_add, Nat.cast_one]
    by_cases hlow : t < (3/2 : ℝ) + m
    · rw [hStepZero (by linarith), hStepZero (by linarith), sub_self]
    · have hhigh : 3 + (m : ℝ) < t := lt_of_not_ge fun hh =>
        h ⟨le_of_not_gt hlow, hh⟩
      rw [hStepOne (by linarith), hStepOne (by linarith), sub_self]
  have hP0 (m : ℕ) : tsupport (plate m) ⊆ Icc ((11/8 : ℝ)+m) (25/8+m) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra h
    apply ht
    change ¬ ((11/8 : ℝ) + m ≤ t ∧ t ≤ 25/8 + m) at h
    change tr (8 * ((t-m)-11/8)) * tr (8 * (25/8-(t-m))) = 0
    by_cases hlow : t < (11/8 : ℝ) + m
    · have harg : 8 * ((t-(m:ℝ))-11/8) ≤ 0 := by linarith
      rw [show tr (8 * ((t-(m:ℝ))-11/8)) = 0 from Real.smoothTransition.zero_of_nonpos harg, zero_mul]
    · have hhigh : 25/8 + (m : ℝ) < t := lt_of_not_ge fun hh => h ⟨le_of_not_gt hlow, hh⟩
      have harg : 8 * (25/8-(t-(m:ℝ))) ≤ 0 := by linarith
      rw [show tr (8 * (25/8-(t-(m:ℝ)))) = 0 from Real.smoothTransition.zero_of_nonpos harg, mul_zero]
  have hBSmooth (m : ℕ) : ContDiff ℝ ∞ (b m) := by
    change ContDiff ℝ ∞ (fun t : ℝ =>
      Real.smoothTransition (2 * ((t-m)-3/2)) - Real.smoothTransition (2 * ((t-(m+1 : ℕ))-3/2)))
    fun_prop
  have hPSmooth (m : ℕ) : ContDiff ℝ ∞ (plate m) := by
    change ContDiff ℝ ∞ (fun t : ℝ =>
      Real.smoothTransition (8 * ((t-m)-11/8)) * Real.smoothTransition (8 * (25/8-(t-m))))
    fun_prop
  have hsSmooth : ContDiff ℝ ∞ σ := by
    simpa only [plate, Nat.cast_zero, sub_zero] using hPSmooth 0
  have hBS (j m : ℕ) : tsupport (iteratedDeriv j (b m)) ⊆ A m :=
    (higherSupport (b m) j).trans (hB0 m)
  have hCS (j : ℕ) (p : Fin 2) (m : ℕ) : tsupport (iteratedDeriv j (c p m)) ⊆ A m :=
    (higherSupport (c p m) j).trans (hC0 p m)
  have hPS (j m : ℕ) : tsupport (iteratedDeriv j (plate m)) ⊆ Icc ((11/8 : ℝ)+m) (25/8+m) :=
    (higherSupport (plate m) j).trans (hP0 m)
  have hDerivB (j m : ℕ) (t : ℝ) :
      iteratedDeriv j (b m) t = iteratedDeriv j (b 0) (t-m) := by
    rw [show b m = (fun x : ℝ => b 0 (x-m)) from funext (hBTrans m)]
    exact congrFun (iteratedDeriv_comp_sub_const (f := b 0) (s := (m : ℝ)) (n := j)) t
  have hDerivP (j m : ℕ) (t : ℝ) :
      iteratedDeriv j (plate m) t = iteratedDeriv j σ (t-m) :=
    congrFun (iteratedDeriv_comp_sub_const (f := σ) (s := (m : ℝ)) (n := j)) t
  have hEqual (p : Fin 2) (m : ℕ) (hm : 2 ≤ m) : c p m = b m := by
    funext t
    by_cases ht : t ∈ A m
    · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have hlow : (3/2 : ℝ) + m ≤ t := ht.1
      have hc : cut t = 1 := by
        change Real.sin ((Real.pi/2) * Real.smoothTransition (t-2)) = 1
        rw [Real.smoothTransition.one_of_one_le (by linarith : (1:ℝ) ≤ t-2), mul_one, Real.sin_pi_div_two]
      change cut t ^ (p.val+1) * b m t = b m t
      rw [hc, one_pow, one_mul]
    · have hb0 : b m t = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => ht (hB0 m h))
      change cut t ^ (p.val+1) * b m t = b m t
      rw [hb0, mul_zero]
  have hLater (j : ℕ) (p : Fin 2) (m : ℕ) (hm : 2 ≤ m) (t : ℝ) :
      iteratedDeriv j (c p m) t = iteratedDeriv j (b 0) (t-m) := by
    rw [hEqual p m hm]
    exact hDerivB j m t
  refine ⟨fun m => ⟨hBSmooth m, hPSmooth m⟩, hCsmooth, fun j m => ⟨hBS j m, hPS j m⟩,
    hCS, fun j m t => ⟨hDerivB j m t, hDerivP j m t⟩, hLater, ?_, ?_, hSum⟩
  · intro k
    obtain ⟨Db, hDb, Hb⟩ := compactFamilyBound
      (fun i : Fin (k+1) => iteratedDeriv i.val (b 0))
      (fun i => (contDiff_iff_iteratedDeriv.mp (hBSmooth 0)).1 i.val le_top)
      (fun i => isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hBS i.val 0))
    obtain ⟨Dp, hDp, Hp⟩ := compactFamilyBound
      (fun i : Fin (k+1) => iteratedDeriv i.val σ)
      (fun i => (contDiff_iff_iteratedDeriv.mp hsSmooth).1 i.val le_top)
      (fun i => by
        have h : tsupport (iteratedDeriv i.val σ) ⊆ Icc (11/8 : ℝ) (25/8) := by
          simpa only [plate, Nat.cast_zero, sub_zero, add_zero] using hPS i.val 0
        exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h)
    obtain ⟨Dc, hDc, Hc⟩ := compactFamilyBound
      (fun i : Fin (k+1) × Fin 2 × Fin 2 => iteratedDeriv i.1.val (c i.2.1 i.2.2.val))
      (fun i => (contDiff_iff_iteratedDeriv.mp (hCsmooth i.2.1 i.2.2.val)).1 i.1.val le_top)
      (fun i => isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hCS i.1.val i.2.1 i.2.2.val))
    refine ⟨Db+Dp+Dc, by positivity, ?_⟩
    intro j hj p m t
    let i : Fin (k+1) := ⟨j, Nat.lt_succ_of_le hj⟩
    constructor
    · by_cases hm : 2 ≤ m
      · rw [hLater j p m hm]
        have h := Hb i (t-m)
        change |iteratedDeriv j (b 0) (t-m)| ≤ Db at h
        linarith
      · have hm' : m < 2 := Nat.lt_of_not_ge hm
        have h := Hc (i,p,⟨m,hm'⟩) t
        change |iteratedDeriv j (c p m) t| ≤ Dc at h
        linarith
    · rw [hDerivP j m t]
      have h := Hp i (t-m)
      change |iteratedDeriv j σ (t-m)| ≤ Dp at h
      linarith
  · intro j p m t ht
    refine ⟨image_eq_zero_of_notMem_tsupport (fun hh => ht ((hInterval m).2.1 (hCS j p m hh))),
      image_eq_zero_of_notMem_tsupport (fun hh => ?_)⟩
    have hp := hPS j m hh
    change (11/8 : ℝ) + m ≤ t ∧ t ≤ 25/8 + m at hp
    apply ht
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩

#print axioms the_actual_end_strip_and_plateau_profiles_have_uniform_supported_derivatives_at_every_finite_order

end KnotHolonomy.ProofExecution20261113.OriginalASDEndStripProfilesHaveEveryUniformOrdinaryDerivative
