import KnotHolonomy.ContractRevision20261030.ActualTranslatedTargetForcingEnergy

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY until a matching full-file native receipt exists.

The density used in every translated outer patch is the SAME low pair
zero-jet square plus the SAME genuine scalar/rank-two target finite-jet
energy. Its global integral is controlled once, after the overlap sum.
No high jet of the low pair, solution-dependent constant, or analytic
premise is supplied here. The original finite-jet and pair norms are
used literally, and the target remains the original genuine submodule.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairHighEnergy

private theorem piL2_enorm_square {I : Type*} [Fintype I]
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] (v : PiLp 2 E) :
    ‖v‖ₑ^(2 : ℕ) = ∑ i, ‖v i‖ₑ^(2 : ℕ) := by
  have h := congrArg ENNReal.ofReal (PiLp.norm_sq_eq_of_L2 E v)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg _) 2,ofReal_norm] using h

private theorem lp_square_integral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (mu : Measure X) (v : Lp E 2 mu) :
    (∫⁻ q, ‖v q‖ₑ^(2 : ℕ) ∂mu) = ‖v‖ₑ^(2 : ℕ) := by
  rw [Lp.enorm_def]
  symm
  simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_two] using
    eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
      (Lp.memLp v).aestronglyMeasurable

private theorem lp_square_measurable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (mu : Measure X) (v : Lp E 2 mu) :
    Measurable (fun q => ‖v q‖ₑ^(2 : ℕ)) := by
  simpa only [Function.comp_apply,ofReal_norm] using
    (ENNReal.measurable_ofReal.comp (Lp.stronglyMeasurable v).norm.measurable).pow_const (2 : ℕ)

private theorem enorm_square_le_product {E : Type*} [NormedAddCommGroup E]
    (v : E) (N M : ℝ) (hN : 0 ≤ N) (hv : ‖v‖ ≤ N*M) :
    ‖v‖ₑ^2 ≤ (ENNReal.ofReal N)^2*ENNReal.ofReal (M^2) := by
  have h := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg v) hv 2)
  rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg N),ENNReal.ofReal_pow hN 2] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg v) 2,ofReal_norm] using h

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.SobolevOrderRestrictionLinearMap
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualTranslatedRestrictedBesselEnergy ActualTranslatedTargetForcingEnergy

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

private theorem finiteEnergy_measurable (p k : ℕ)
    (v : OriginalTensorSobolevModule S p k) :
    Measurable (actualOriginalFiniteJetEnergy S p k v) :=
  Finset.measurable_sum Finset.univ (fun j _ => lp_square_measurable S.measure (v.val j))

/-- Exact energy of the original completed whole finite-jet array. -/
theorem actualOriginalFiniteJetEnergy_integral_eq (p k : ℕ)
    (v : OriginalTensorSobolevModule S p k) :
    (∫⁻ q, actualOriginalFiniteJetEnergy S p k v q ∂S.measure) = ‖v‖ₑ^(2 : ℕ) := by
  change (∫⁻ q, ∑ j : Fin (k+1), ‖v.val j q‖ₑ^(2 : ℕ) ∂S.measure) = ‖v.val‖ₑ^(2 : ℕ)
  rw [lintegral_finsetSum Finset.univ
    (fun j _ => lp_square_measurable S.measure (v.val j)),piL2_enorm_square]
  exact Finset.sum_congr rfl (fun j _ => lp_square_integral S.measure (v.val j))

/-- The literal common density of all outer-patch estimates. -/
def actualReferencePairHighEnergyDensity (ell : ℕ) (hell : ell ≤ S.order-1)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) (y : actualGraphTarget S)
    (q : ASDGeometry.Complement S.completion) : ℝ≥0∞ :=
  ‖(actualReferencePairValue S D0 x).val 0 q‖ₑ^(2 : ℕ) +
    actualTranslatedHighTargetJetEnergy S ell hell y q

/-- Measurability belongs to the actual original Lp representatives. -/
theorem actualReferencePairHighEnergy_measurable (ell : ℕ) (hell : ell ≤ S.order-1)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) (y : actualGraphTarget S) :
    Measurable (actualReferencePairHighEnergyDensity S ell hell D0 x y) :=
  (lp_square_measurable S.measure ((actualReferencePairValue S D0 x).val 0)).add
    ((finiteEnergy_measurable S 0 ell
      (sobolevOrderRestrictionLinearMap S 0 ell (S.order-1) hell (actualTargetScalarPart S y))).add
     (finiteEnergy_measurable S 2 ell
      (sobolevOrderRestrictionLinearMap S 2 ell (S.order-1) hell (actualTargetTwoPart S y))))

/-- One actual global source-energy bound, used only after finite overlap.
The finite constant precedes D0 and both data. No high norm of x occurs. -/
theorem actualReferencePairHighEnergy_integral_bound
    (ell : ℕ) (hell : ell ≤ S.order-1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
        (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
        (∫⁻ q, actualReferencePairHighEnergyDensity S ell hell D0 x y q ∂S.measure) ≤
          C*ENNReal.ofReal ((‖x‖+‖y‖)^(2 : ℕ)) := by
  let N : ℝ := (ell : ℝ)+1
  let C : ℝ≥0∞ := 1+2*(ENNReal.ofReal N)^2
  have hC : C < ⊤ := ENNReal.add_lt_top.mpr ⟨by norm_num,
    ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)⟩
  refine ⟨C,hC,?_⟩
  intro D0 x y
  let v := actualReferencePairValue S D0 x
  let a := sobolevOrderRestrictionLinearMap S 0 ell (S.order-1) hell (actualTargetScalarPart S y)
  let b := sobolevOrderRestrictionLinearMap S 2 ell (S.order-1) hell (actualTargetTwoPart S y)
  let M : ℝ := ‖x‖+‖y‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hv : ‖v‖ ≤ M := by
    have h : ‖v‖ ≤ ‖x‖ := by
      change ‖x.val.ofLp.1‖ ≤ ‖x.val‖
      exact WithLp.norm_fst_le _ x.val
    exact h.trans (le_add_of_nonneg_right (norm_nonneg _))
  have ha : ‖a‖ ≤ N*M := by
    have hy : ‖actualTargetScalarPart S y‖ ≤ ‖y‖ := by
      change ‖y.val.ofLp.1‖ ≤ ‖y.val‖
      exact WithLp.norm_fst_le _ y.val
    have h := sobolevOrderRestriction_norm_bound S 0 ell (S.order-1) hell (actualTargetScalarPart S y)
    exact h.trans (mul_le_mul_of_nonneg_left
      (hy.trans (le_add_of_nonneg_left (norm_nonneg _))) hN)
  have hb : ‖b‖ ≤ N*M := by
    have hy : ‖actualTargetTwoPart S y‖ ≤ ‖y‖ := by
      change ‖y.val.ofLp.2‖ ≤ ‖y.val‖
      exact WithLp.norm_snd_le _ y.val
    have h := sobolevOrderRestriction_norm_bound S 2 ell (S.order-1) hell (actualTargetTwoPart S y)
    exact h.trans (mul_le_mul_of_nonneg_left
      (hy.trans (le_add_of_nonneg_left (norm_nonneg _))) hN)
  have hve : ‖v‖ₑ^2 ≤ ENNReal.ofReal (M^2) := by
    simpa only [ENNReal.ofReal_pow (norm_nonneg _) 2,ofReal_norm] using
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg v) hv 2)
  have hae := enorm_square_le_product a N M hN ha
  have hbe := enorm_square_le_product b N M hN hb
  have hvenergy : (∫⁻ q, ‖v.val 0 q‖ₑ^2 ∂S.measure) = ‖v‖ₑ^2 := by
    have h := actualOriginalFiniteJetEnergy_integral_eq S 1 0 v
    change (∫⁻ q, ∑ j : Fin 1, ‖v.val j q‖ₑ^2 ∂S.measure) = ‖v‖ₑ^2 at h
    simpa only [Fin.sum_univ_one] using h
  have heq : (∫⁻ q, actualReferencePairHighEnergyDensity S ell hell D0 x y q ∂S.measure) =
      ‖v‖ₑ^2+(‖a‖ₑ^2+‖b‖ₑ^2) := by
    change (∫⁻ q, ‖v.val 0 q‖ₑ^2+
      (actualOriginalFiniteJetEnergy S 0 ell a q+actualOriginalFiniteJetEnergy S 2 ell b q)
        ∂S.measure) = _
    rw [lintegral_add_left (lp_square_measurable S.measure (v.val 0)) _,
      lintegral_add_left (finiteEnergy_measurable S 0 ell a) _,
      hvenergy,actualOriginalFiniteJetEnergy_integral_eq S 0 ell a,
      actualOriginalFiniteJetEnergy_integral_eq S 2 ell b]
  rw [heq]
  calc
    _ ≤ ENNReal.ofReal (M^2)+((ENNReal.ofReal N)^2*ENNReal.ofReal (M^2)+
        (ENNReal.ofReal N)^2*ENNReal.ofReal (M^2)) := add_le_add hve (add_le_add hae hbe)
    _ = C*ENNReal.ofReal (M^2) := by simp only [C,add_mul,one_mul,two_mul]

#print axioms actualOriginalFiniteJetEnergy_integral_eq
#print axioms actualReferencePairHighEnergy_measurable
#print axioms actualReferencePairHighEnergy_integral_bound
end KnotHolonomy.ContractRevision20261030.ActualReferencePairHighEnergy
end
