import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeCountablePerturbationsHaveTheirTameWeights
import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeWeightedPerturbationHasItsPhysicalC2Series
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section

open Set Function Filter
open scoped BigOperators ContDiff _root_.Topology ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyHasItsAllOrderPhysicalSeries

universe u v w

private abbrev Body := lp (fun _ : ℕ => ℝ) 1

private def bodyAtom (n : ℕ) : Body := lp.single 1 n 1

private def bodyCut (N : ℕ) (p : Body) : Body :=
  ∑ n ∈ Finset.range N, p n • bodyAtom n

private theorem body_hasSum_atoms (p : Body) : HasSum (fun n => p n • bodyAtom n) p := by
  convert lp.hasSum_single (by simp : (1 : ENNReal) ≠ ⊤) p using 1
  ext n : 1
  simp only [bodyAtom, ← lp.single_smul, smul_eq_mul, mul_one]

private theorem body_hasSum_norm (p : Body) : HasSum (fun n => ‖p n‖) ‖p‖ := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (1 : ENNReal).toReal) p

private theorem body_hasSum_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : Body →L[ℝ] Z) (p : Body) :
    HasSum (fun n => p n • T (bodyAtom n)) (T p) := by
  simpa only [map_smul] using T.hasSum (body_hasSum_atoms p)

private theorem body_sum_bound {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (c : ℕ → Z) (p : Body) {z : Z} {K : ℝ}
    (hc : ∀ n, ‖c n‖ ≤ K) (hs : HasSum (fun n => p n • c n) z) :
    ‖z‖ ≤ K * ‖p‖ := by
  apply hs.norm_le_of_bounded ((body_hasSum_norm p).mul_left K)
  intro n
  rw [norm_smul, mul_comm K]
  exact mul_le_mul_of_nonneg_left (hc n) (norm_nonneg _)

private theorem body_operator_norm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : Body →L[ℝ] Z) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n, ‖T (bodyAtom n)‖ ≤ K) : ‖T‖ ≤ K :=
  T.opNorm_le_bound hK fun p => body_sum_bound _ p h (body_hasSum_apply T p)

private theorem body_operator_ext {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S T : Body →L[ℝ] Z} (h : ∀ n, S (bodyAtom n) = T (bodyAtom n)) : S = T := by
  apply ContinuousLinearMap.ext
  intro p
  exact (body_hasSum_apply S p).unique (by simpa only [h] using body_hasSum_apply T p)

section Synthesis

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

private theorem body_summable (c : ℕ → Z) {K : ℝ} (hc : ∀ n, ‖c n‖ ≤ K) (p : Body) :
    Summable (fun n => p n • c n) :=
  Summable.of_norm_bounded ((body_hasSum_norm p).mul_left K).summable fun n => by
    rw [norm_smul, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hc n) (norm_nonneg _)

/-- A uniformly bounded sequence in a Banach space defines an operator on the original ℓ¹. -/
private def bodySynthesis (c : ℕ → Z) {K : ℝ} (_hK : 0 ≤ K) (hc : ∀ n, ‖c n‖ ≤ K) :
    Body →L[ℝ] Z := by
  let L : Body →ₗ[ℝ] Z :=
    { toFun := fun p => ∑' n, p n • c n
      map_add' := fun p q => by
        change (∑' n, (p n + q n) • c n) = (∑' n, p n • c n) + ∑' n, q n • c n
        simpa only [add_smul] using ((body_summable c hc p).tsum_add
          (body_summable c hc q))
      map_smul' := fun r p => by
        change (∑' n, (r * p n) • c n) = r • ∑' n, p n • c n
        simp only [mul_smul, Summable.tsum_const_smul _ (body_summable c hc p)] }
  exact L.mkContinuous K fun p => body_sum_bound c p hc (body_summable c hc p).hasSum

private theorem bodySynthesis_atom (c : ℕ → Z) {K : ℝ} (hK : 0 ≤ K) (hc : ∀ n, ‖c n‖ ≤ K)
    (n : ℕ) : bodySynthesis c hK hc (bodyAtom n) = c n := by
  change (∑' m, bodyAtom n m • c m) = c n
  rw [tsum_eq_single n]
  · simp only [bodyAtom, lp.single_apply_self, one_smul]
  · intro m hm
    simp only [bodyAtom, lp.single_apply_ne _ _ _ hm, zero_smul]

end Synthesis

section BodyJets

variable {X : Type u} {Y : Type v}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private abbrev Jet (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (j : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin j => X) Z

private theorem body_jet_norm (j : ℕ) (J : Jet (X := X) (Body →L[ℝ] Y) j)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ n, ‖J.flipLinear (bodyAtom n)‖ ≤ K) :
    ‖J‖ ≤ K := by
  apply ContinuousMultilinearMap.opNorm_le_bound hK
  intro v
  apply body_operator_norm (J v) (mul_nonneg hK (Finset.prod_nonneg fun i _ => norm_nonneg (v i)))
  intro n
  exact (J.flipLinear (bodyAtom n)).le_of_opNorm_le (h n) v

/-- A uniform bound on the second Fréchet derivative controls the linearization on any segment. -/
private theorem quadratic_remainder {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Z} {D : X → X →L[ℝ] Z} {DD : X → X →L[ℝ] (X →L[ℝ] Z)} {K : ℝ}
    (hK : 0 ≤ K) (hD : ∀ x, HasFDerivAt f (D x) x) (hDD : ∀ x, HasFDerivAt D (DD x) x)
    (hBound : ∀ x, ‖DD x‖ ≤ K) (x y : X) :
    ‖f y - f x - D x (y - x)‖ ≤ K * ‖y - x‖ ^ 2 := by
  have hLipschitz (z : X) : ‖D z - D x‖ ≤ K * ‖z - x‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun q _ => (hDD q).hasFDerivWithinAt) (fun q _ => hBound q) (mem_univ x) (mem_univ z)
  have hSegment (z : X) (hz : z ∈ segment ℝ x y) : ‖D z - D x‖ ≤ K * ‖y - x‖ :=
    (hLipschitz z).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hK)
  simpa only [pow_two, mul_assoc] using
    (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z _ => (hD z).hasFDerivWithinAt) hSegment
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

variable [CompleteSpace Y]

/-- Synthesize each physical multilinear coefficient and turn the parameter slot into a CLM. -/
private def bodyJets (evaluate : X → Body →L[ℝ] Y) (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hControl : ∀ j n x, ‖iteratedFDeriv ℝ j (fun y => evaluate y (bodyAtom n)) x‖ ≤ M j)
    (x : X) : FormalMultilinearSeries ℝ X (Body →L[ℝ] Y) :=
  fun j =>
    (bodySynthesis (fun n => iteratedFDeriv ℝ j (fun y => evaluate y (bodyAtom n)) x)
      (hM j) (fun n => hControl j n x)).flipMultilinear

private theorem bodyJets_atom
    (evaluate : X → Body →L[ℝ] Y) (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hControl : ∀ j n x, ‖iteratedFDeriv ℝ j (fun y => evaluate y (bodyAtom n)) x‖ ≤ M j)
    (j n : ℕ) (x : X) :
    (bodyJets evaluate M hM hControl x j).flipLinear (bodyAtom n) =
      iteratedFDeriv ℝ j (fun y => evaluate y (bodyAtom n)) x := by
  rw [bodyJets, ContinuousLinearMap.flipLinear_flipMultilinear, bodySynthesis_atom]

private theorem body_taylor
    (evaluate : X → Body →L[ℝ] Y) (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hSmooth : ∀ n, ContDiff ℝ ∞ (fun x => evaluate x (bodyAtom n)))
    (hControl : ∀ j n x, ‖iteratedFDeriv ℝ j (fun y => evaluate y (bodyAtom n)) x‖ ≤ M j) :
    HasFTaylorSeriesUpTo ∞ evaluate (bodyJets evaluate M hM hControl) := by
  let a (n : ℕ) (x : X) : FormalMultilinearSeries ℝ X Y :=
    ftaylorSeries ℝ (fun y => evaluate y (bodyAtom n)) x
  let J := bodyJets evaluate M hM hControl
  have hAtom (x : X) (j n : ℕ) : (J x j).flipLinear (bodyAtom n) = a n x j :=
    bodyJets_atom evaluate M hM hControl j n x
  have hAtomApply (x : X) (j n : ℕ) (v : Fin j → X) :
      J x j v (bodyAtom n) = a n x j v :=
    DFunLike.congr_fun (hAtom x j n) v
  have hAT (n : ℕ) : HasFTaylorSeriesUpTo ∞ (fun y => evaluate y (bodyAtom n)) (a n) :=
    (hSmooth n).ftaylorSeries
  have hD (j n : ℕ) (x : X) :
      HasFDerivAt (fun y => a n y j) (a n x (j + 1)).curryLeft x :=
    (hAT n).fderiv j (by exact_mod_cast ENat.natCast_lt_top j) x
  let curry (j : ℕ) : Jet (X := X) Y (j + 1) →L[ℝ] (X →L[ℝ] Jet (X := X) Y j) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => X) Y).toContinuousLinearEquiv.toContinuousLinearMap
  have hDD (j n : ℕ) (x : X) :
      HasFDerivAt (fun y => (a n y (j + 1)).curryLeft)
        ((curry j).comp (a n x (j + 2)).curryLeft) x :=
    by
      change HasFDerivAt ((curry j) ∘ fun y => a n y (j + 1))
        ((curry j).comp (a n x (j + 1 + 1)).curryLeft) x
      have hC : HasFDerivAt (curry j) (curry j) (a n x (j + 1)) := (curry j).hasFDerivAt
      exact HasFDerivAt.comp (f := fun y => a n y (j + 1)) (f' := (a n x (j + 2)).curryLeft)
        (g := (curry j : Jet (X := X) Y (j + 1) → X →L[ℝ] Jet (X := X) Y j))
        (g' := curry j) x hC (hD (j + 1) n x)
  have hAtomRem (j n : ℕ) (x y : X) :
      ‖a n y j - a n x j - (a n x (j + 1)).curryLeft (y - x)‖ ≤ M (j + 2) * ‖y - x‖ ^ 2 := by
    refine quadratic_remainder (hM (j + 2)) (hD j n) (hDD j n) (fun z => ?_) x y
    refine ContinuousLinearMap.opNorm_le_bound _ (hM (j + 2)) fun t => ?_
    change ‖((a n z (j + 2)).curryLeft t).curryLeft‖ ≤ M (j + 2) * ‖t‖
    rw [ContinuousMultilinearMap.curryLeft_norm]
    apply ContinuousLinearMap.le_of_opNorm_le
    rw [ContinuousMultilinearMap.curryLeft_norm]
    exact hControl (j + 2) n z
  have hRem (j : ℕ) (x y : X) :
      ‖J y j - J x j - (J x (j + 1)).curryLeft (y - x)‖ ≤ M (j + 2) * ‖y - x‖ ^ 2 := by
    apply body_jet_norm j _ (mul_nonneg (hM _) (sq_nonneg _))
    intro n
    have hRead :
        (J y j - J x j - (J x (j + 1)).curryLeft (y - x)).flipLinear (bodyAtom n) =
          a n y j - a n x j - (a n x (j + 1)).curryLeft (y - x) := by
      apply ContinuousMultilinearMap.ext
      intro v
      change (J y j v (bodyAtom n) - J x j v (bodyAtom n)) -
          ((J x (j + 1)).curryLeft (y - x) v) (bodyAtom n) = _
      simp only [ContinuousMultilinearMap.curryLeft_apply, hAtomApply, sub_apply]
    exact hRead ▸ hAtomRem j n x y
  refine (hasFTaylorSeriesUpTo_top_iff' (le_refl (∞ : ℕ∞ω))).2 ⟨?_, ?_⟩
  · intro x
    apply body_operator_ext
    intro n
    rw [ContinuousMultilinearMap.curry0_apply, hAtomApply, ← ContinuousMultilinearMap.curry0_apply]
    exact (hAT n).zero_eq x
  · intro j x
    apply HasFDerivAt.of_isLittleO
    have hBig : (fun y => J y j - J x j - (J x (j + 1)).curryLeft (y - x)) =O[𝓝 x]
        (fun y => ‖y - x‖ ^ 2) := by
      apply Asymptotics.IsBigO.of_bound (M (j + 2))
      exact Eventually.of_forall fun y => by simpa only [norm_pow, norm_norm] using hRem j x y
    exact hBig.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub x (by decide : 1 < 2))

end BodyJets

/-- The actual evaluation on the entire ℓ¹ body has the same physical coefficients in each
Fréchet order. Its finite-coordinate error is bounded by the original parameter tail. -/
theorem the_original_full_body_has_its_all_order_physical_series :
  ∀ (X : Type u) (Y : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
  let BD := lp (fun _ : ℕ => ℝ) 1
  let atom := fun n : ℕ => (lp.single 1 n (1 : ℝ) : BD)
  let cut := fun (N : ℕ) (p : BD) => ∑ n ∈ Finset.range N, p n • atom n
  ∀ (evaluate : X → BD →L[ℝ] Y) (M : ℕ → ℝ)
    (base : X → Y),
  (∀ j, 0 ≤ M j) →
  (∀ n, ContDiff ℝ ∞ (fun x => evaluate x (atom n))) →
  (∀ (j n : ℕ) (x : X),
    ‖iteratedFDeriv ℝ j (fun y => evaluate y (atom n)) x‖ ≤ M j) →
  ContDiff ℝ ∞ base →
  ContDiff ℝ ∞ evaluate ∧
  ContDiff ℝ ∞ (fun xp : X × BD => base xp.1 + evaluate xp.1 xp.2) ∧
  (∀ p : BD, Tendsto (fun N => cut N p) atTop (𝓝 p)) ∧
  (∀ (j : ℕ) (x : X), ‖iteratedFDeriv ℝ j evaluate x‖ ≤ M j) ∧
  (∀ (j : ℕ) (x : X) (v : Fin j → X) (p : BD),
    HasSum (fun n => p n • iteratedFDeriv ℝ j (fun y => evaluate y (atom n)) x v)
      (iteratedFDeriv ℝ j evaluate x v p)) ∧
  ∀ (j N : ℕ) (x : X) (v : Fin j → X) (p : BD),
    ‖iteratedFDeriv ℝ j evaluate x v p -
      ∑ n ∈ Finset.range N, p n • iteratedFDeriv ℝ j (fun y => evaluate y (atom n)) x v‖
      ≤ M j * (∏ i, ‖v i‖) * ‖p - cut N p‖ := by
  intro X Y _ _ _ _ _ BD atom cut evaluate M base hM hSmooth hControl hBase
  let J := bodyJets evaluate M hM hControl
  have hTaylor : HasFTaylorSeriesUpTo ∞ evaluate J :=
    body_taylor evaluate M hM hSmooth hControl
  have hSmoothEval : ContDiff ℝ ∞ evaluate := ⟨J, hTaylor⟩
  have hJet (j : ℕ) (x : X) : J x j = iteratedFDeriv ℝ j evaluate x :=
    hTaylor.eq_iteratedFDeriv (by simp) x
  have hAtom (j n : ℕ) (x : X) :
      (iteratedFDeriv ℝ j evaluate x).flipLinear (bodyAtom n) =
        iteratedFDeriv ℝ j (fun y => evaluate y (atom n)) x := by
    rw [← hJet]
    exact bodyJets_atom evaluate M hM hControl j n x
  have hAtomApply (j n : ℕ) (x : X) (v : Fin j → X) :
      iteratedFDeriv ℝ j evaluate x v (bodyAtom n) =
        iteratedFDeriv ℝ j (fun y => evaluate y (atom n)) x v :=
    DFunLike.congr_fun (hAtom j n x) v
  have hNorm (j : ℕ) (x : X) : ‖iteratedFDeriv ℝ j evaluate x‖ ≤ M j :=
    body_jet_norm j _ (hM j) fun n => (hAtom j n x).symm ▸ hControl j n x
  refine ⟨hSmoothEval, (hBase.comp contDiff_fst).add
    ((hSmoothEval.comp contDiff_fst).clm_apply contDiff_snd),
    fun p => (body_hasSum_atoms p).tendsto_sum_nat, hNorm, ?_, ?_⟩
  · intro j x v p
    simpa only [hAtomApply] using body_hasSum_apply (iteratedFDeriv ℝ j evaluate x v) p
  · intro j N x v p
    let T := iteratedFDeriv ℝ j evaluate x v
    have hFinite : T (cut N p) =
        ∑ n ∈ Finset.range N, p n • iteratedFDeriv ℝ j (fun y => evaluate y (atom n)) x v := by
      change T (bodyCut N p) = _
      rw [bodyCut, map_sum]
      simp only [map_smul, T, hAtomApply]
    change ‖T p - _‖ ≤ _
    rw [← hFinite, ← map_sub]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((iteratedFDeriv ℝ j evaluate x).le_of_opNorm_le (hNorm j x) v) (norm_nonneg _))

/-- The same extension and its exact truncations have termwise physical derivatives in every order. -/
theorem the_same_weighted_extension_has_its_all_order_physical_series :
  ∀ (X : Type u) (A : Type w) (Y : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (atom : ℕ → A) (tame : ℕ → ℕ → ℝ) (evaluate : X → A →L[ℝ] Y),
  let P := lp (fun _ : ℕ => ℝ) 2
  let coordinate := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2
  let decay := fun n : ℕ => (1 / 2 : ℝ) ^ n
  ∀ (scale : ℕ → ℝ) (E : P →L[ℝ] A) (EN : ℕ → P →L[ℝ] A),
  let weight := fun n => decay n * scale n
  let atomValue := fun n x => evaluate x (atom n)
  let term := fun n x => (coordinate n).smulRight (weight n • atomValue n x)
  let full := fun x => (evaluate x).comp E
  let truncation := fun N x => (evaluate x).comp (EN N)
  (∀ n, 0 < scale n) → (∀ j n, 0 ≤ tame j n) →
  (∀ j n, j ≤ n → weight n * tame j n ≤ decay n) →
  (∀ j, Summable (fun n => weight n * tame j n)) →
  (∀ p : P, HasSum (fun n => (weight n * p n) • atom n) (E p)) →
  (∀ N p, EN N p = ∑ n ∈ Finset.range N, (weight n * p n) • atom n) →
  (∀ n, E (lp.single 2 n (weight n)⁻¹) = atom n) →
  (∀ n, ContDiff ℝ ∞ (atomValue n)) →
  (∀ (j n : ℕ) (x : X), ‖iteratedFDeriv ℝ j (atomValue n) x‖ ≤ tame j n) →
  ContDiff ℝ ∞ full ∧
  (∀ N, ContDiff ℝ ∞ (truncation N)) ∧
  ContDiff ℝ ∞ (fun xp : X × P => full xp.1 xp.2) ∧
  (∀ n x, full x (lp.single 2 n (weight n)⁻¹) = atomValue n x) ∧
  (∀ (j : ℕ) (x : X), HasSum (fun n => iteratedFDeriv ℝ j (term n) x)
    (iteratedFDeriv ℝ j full x)) ∧
  ∀ (j N : ℕ) (x : X), j ≤ N →
    ‖iteratedFDeriv ℝ j full x - iteratedFDeriv ℝ j (truncation N) x‖ ≤ 2 * decay N := by
  intro X A Y _ _ _ _ _ _ _ _ atom tame evaluate P coordinate decay scale E EN
    weight atomValue term full truncation hScale hTame hDecay hTameSum hE hEN hRead hSmooth hControl
  let lift (n : ℕ) : Y →L[ℝ] (P →L[ℝ] Y) :=
    (ContinuousLinearMap.smulRightL ℝ P Y (coordinate n)).comp
      (weight n • ContinuousLinearMap.id ℝ Y)
  have hWeight (n : ℕ) : 0 ≤ weight n :=
    mul_nonneg (pow_nonneg (by norm_num) n) (hScale n).le
  have hCoordinate (n : ℕ) : ‖coordinate n‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) p n
  have hLift (n : ℕ) : ‖lift n‖ ≤ weight n := by
    apply ContinuousLinearMap.opNorm_le_bound _ (hWeight n)
    intro y
    change ‖(coordinate n).smulRight (weight n • y)‖ ≤ weight n * ‖y‖
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg (hWeight n)]
    exact mul_le_of_le_one_left (mul_nonneg (hWeight n) (norm_nonneg y)) (hCoordinate n)
  have hTerm (n : ℕ) : term n = lift n ∘ atomValue n := rfl
  have hTermSmooth (n : ℕ) : ContDiff ℝ ∞ (term n) := by
    rw [hTerm n]
    exact (lift n).contDiff.comp (hSmooth n)
  have hBound (j n : ℕ) (x : X) :
      ‖iteratedFDeriv ℝ j (term n) x‖ ≤ weight n * tame j n := by
    rw [hTerm n]
    calc
      ‖iteratedFDeriv ℝ j (lift n ∘ atomValue n) x‖ ≤
          ‖lift n‖ * ‖iteratedFDeriv ℝ j (atomValue n) x‖ :=
        (lift n).norm_iteratedFDeriv_comp_left (hSmooth n).contDiffAt (by simp)
      _ ≤ weight n * tame j n :=
        mul_le_mul (hLift n) (hControl j n x) (norm_nonneg _) (hWeight n)
  have hTermApply (n : ℕ) (x : X) (p : P) :
      term n x p = evaluate x ((weight n * p n) • atom n) := by
    change p n • (weight n • evaluate x (atom n)) = _
    rw [map_smul, smul_smul, mul_comm (p n) (weight n)]
  have hFullEq : (fun x => ∑' n, term n x) = full := by
    funext x
    apply ContinuousLinearMap.ext
    intro p
    have hSum : Summable (fun n => term n x) := Summable.of_norm_bounded (hTameSum 0) fun n => by
      simpa only [norm_iteratedFDeriv_zero] using hBound 0 n x
    have hActual : HasSum (fun n => term n x p) (full x p) := by
      simpa only [hTermApply, full, ContinuousLinearMap.comp_apply] using (evaluate x).hasSum (hE p)
    exact ((ContinuousLinearMap.apply ℝ Y p).hasSum hSum.hasSum).unique hActual
  have hFiniteEq (N : ℕ) : truncation N = fun x => ∑ n ∈ Finset.range N, term n x := by
    funext x
    apply ContinuousLinearMap.ext
    intro p
    change evaluate x (EN N p) = (∑ n ∈ Finset.range N, term n x) p
    rw [hEN N p, map_sum, sum_apply]
    simp only [hTermApply]
  have hFullSmooth : ContDiff ℝ ∞ full := by
    rw [← hFullEq]
    exact contDiff_tsum (N := (⊤ : ℕ∞)) hTermSmooth (fun j _ => hTameSum j) (fun j n x _ => hBound j n x)
  have hFiniteSmooth (N : ℕ) : ContDiff ℝ ∞ (truncation N) := by
    rw [hFiniteEq N]
    exact ContDiff.sum fun n _ => hTermSmooth n
  have hDerivativeSum (j : ℕ) (x : X) :
      HasSum (fun n => iteratedFDeriv ℝ j (term n) x) (iteratedFDeriv ℝ j full x) := by
    rw [← hFullEq, iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) hTermSmooth
      (fun k _ => hTameSum k) (fun k n y _ => hBound k n y) le_top]
    exact (Summable.of_norm_bounded (hTameSum j) fun n => hBound j n x).hasSum
  have hDecaySummable : Summable decay :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hDecayTotal : (∑' n, decay n) = 2 := by
    dsimp [decay]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hFullSmooth, hFiniteSmooth, (hFullSmooth.comp contDiff_fst).clm_apply contDiff_snd,
    fun n x => ?_, hDerivativeSum, ?_⟩
  · change evaluate x (E (lp.single 2 n (weight n)⁻¹)) = evaluate x (atom n)
    rw [hRead n]
  · intro j N x hjN
    let dj (n : ℕ) := iteratedFDeriv ℝ j (term n) x
    have hPartial : iteratedFDeriv ℝ j (truncation N) x = ∑ n ∈ Finset.range N, dj n := by
      rw [hFiniteEq N]
      exact iteratedFDeriv_fun_sum_apply fun n _ => ((hTermSmooth n).of_le (by simp)).contDiffAt
    have hTailEq : iteratedFDeriv ℝ j full x - iteratedFDeriv ℝ j (truncation N) x =
        ∑' n, dj (n + N) := by
      rw [← (hDerivativeSum j x).tsum_eq, hPartial,
        ← (hDerivativeSum j x).summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
    have hTailDecay : HasSum (fun n : ℕ => decay (n + N)) (2 * decay N) := by
      have hDecaySum : HasSum decay 2 := hDecayTotal ▸ hDecaySummable.hasSum
      simpa only [decay, pow_add] using hDecaySum.mul_right (decay N)
    rw [hTailEq]
    apply tsum_of_norm_bounded hTailDecay
    intro n
    exact (hBound j (n + N) x).trans (hDecay j (n + N) (by omega))

private abbrev WeightedBody := lp (fun _ : ℕ => ℝ) 2

open OriginalASDRelativeCountablePerturbationsHaveTheirTameWeights in
/-- Use the published tame selection itself. Its extension serves both the weighted series and
the affine chart inside the full original body, with the same shift and remainder. -/
private theorem tame_selection_supplies_the_original_finite_shift
    (X : Type u) (Y : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (allowed : Submodule ℝ Body) (atoms : ℕ → Body) (tame : ℕ → ℕ → ℝ)
    (evaluate : X → Body →L[ℝ] Y) (base : X → Y) (M : ℕ → ℝ)
    (hClosed : IsClosed (allowed : Set Body)) (hAllowed : ∀ n, atoms n ∈ allowed)
    (hTame : ∀ j n, 0 ≤ tame j n) (hM : ∀ j, 0 ≤ M j)
    (hAtoms : ∀ n, ContDiff ℝ ∞ (fun x => evaluate x (atoms n)))
    (hPhysical : ∀ (j n : ℕ) (x : X),
      ‖iteratedFDeriv ℝ j (fun y => evaluate y (atoms n)) x‖ ≤ tame j n)
    (hCoordinates : ∀ n, ContDiff ℝ ∞ (fun x => evaluate x (bodyAtom n)))
    (hCoordinateBound : ∀ (j n : ℕ) (x : X),
      ‖iteratedFDeriv ℝ j (fun y => evaluate y (bodyAtom n)) x‖ ≤ M j)
    (hBase : ContDiff ℝ ∞ base) :
    ∃ (scale : ℕ → ℝ) (E : WeightedBody →L[ℝ] Body) (EN : ℕ → WeightedBody →L[ℝ] Body),
      let decay := fun n : ℕ => (1 / 2 : ℝ) ^ n
      (∀ n, E (lp.single 2 n (decay n * scale n)⁻¹) = atoms n) ∧
      (∀ p, E p ∈ allowed) ∧
      ContDiff ℝ ∞ (fun xp : X × WeightedBody => evaluate xp.1 (E xp.2)) ∧
      (∀ (j N : ℕ) (x : X), j ≤ N →
        ‖iteratedFDeriv ℝ j (fun y => (evaluate y).comp E) x -
          iteratedFDeriv ℝ j (fun y => (evaluate y).comp (EN N)) x‖ ≤ 2 * decay N) ∧
      ∀ (c : ℕ) (W K : Submodule ℝ X) (read : Body →L[ℝ] EuclideanSpace ℝ (Fin c))
        (L : EuclideanSpace ℝ (Fin c) →L[ℝ] WeightedBody) (x₀ : X) (p₀ : Body),
        let Vars := (W × EuclideanSpace ℝ (Fin c)) × (K × read.ker)
        let xAt := fun z : Vars => x₀ + (z.1.1 : X) + (z.2.1 : X)
        ContDiff ℝ ∞ (fun z : Vars =>
          base (xAt z) + evaluate (xAt z) (p₀ + (E.comp L) z.1.2 + (z.2.2 : Body))) := by
  obtain ⟨scale, E, EN, hScale, hDecay, hSummable, _, _, hE, hEN, hRead, _⟩ :=
    the_same_countable_relative_atoms_have_positive_tame_weights_and_uniform_tails
      Body allowed atoms tame hClosed hAllowed hTame
  have hWeighted :=
    the_same_weighted_extension_has_its_all_order_physical_series
      X Body Y atoms tame evaluate scale E EN (fun n => (hScale n).1)
      hTame hDecay hSummable (fun p => (hE p).1) (fun N p => (hEN N p).1)
      (fun n => (hRead n).2) hAtoms hPhysical
  have hBody :=
    the_original_full_body_has_its_all_order_physical_series
      X Y evaluate M base hM hCoordinates hCoordinateBound hBase
  refine ⟨scale, E, EN, fun n => (hRead n).2, fun p => (hE p).2, hWeighted.2.2.1,
    hWeighted.2.2.2.2.2, ?_⟩
  intro c W K read L x₀ p₀ Vars xAt
  have hx : ContDiff ℝ ∞ xAt :=
    (contDiff_const.add (W.subtypeL.contDiff.comp (contDiff_fst.comp contDiff_fst))).add
      (K.subtypeL.contDiff.comp (contDiff_fst.comp contDiff_snd))
  have hp : ContDiff ℝ ∞ (fun z : Vars => p₀ + (E.comp L) z.1.2 + (z.2.2 : Body)) :=
    (contDiff_const.add ((E.comp L).contDiff.comp (contDiff_snd.comp contDiff_fst))).add
      (read.ker.subtypeL.contDiff.comp (contDiff_snd.comp contDiff_snd))
  exact hBody.2.1.comp (hx.prodMk hp)

end KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyHasItsAllOrderPhysicalSeries
