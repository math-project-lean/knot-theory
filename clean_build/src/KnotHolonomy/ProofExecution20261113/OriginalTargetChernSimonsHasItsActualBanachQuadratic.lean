import KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeBochner
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold
open scoped ENNReal ContDiff Manifold Topology InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace GaugeGeometry
open KnotHolonomy.FullContracts20261013
open FloerPerturbations FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip
open KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip.FirstOrderCoverage

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic

/-- The ordered mixed comparison on the very same target, original reference
and positive cone frame. No integrated symmetry is built into this definition. -/
def nativeMixedQuadraticTrace (s : TargetSetup) (a b : TargetCore s)
    (p : Complement s.x.representative) : ℝ :=
  let e := targetConeFrame s p
  let d := actualHilbertExterior (targetReference s.x) b.val p
  (-2 : ℝ) * ⟪a.val p (e 0), d (e 1) (e 2)⟫_ℝ +
  (-2 : ℝ) * ⟪a.val p (e 1), d (e 2) (e 0)⟫_ℝ +
  (-2 : ℝ) * ⟪a.val p (e 2), d (e 0) (e 1)⟫_ℝ

/-- Specialize the same installed operator Norm dictionary before the native
PiLp telescope is present. This is exactly Mathlib's norm, not a new norm. -/
private abbrev canonicalBilinearNorm (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] : Norm (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.hasOpNorm

private theorem canonicalBilinearNorm_eval {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (q : E →L[ℝ] E →L[ℝ] ℝ) :
    @Norm.norm _ (canonicalBilinearNorm E) q = ContinuousLinearMap.opNorm q := rfl

private theorem canonicalBilinearNorm_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (q : E →L[ℝ] E →L[ℝ] ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ u v : E, ‖q u v‖ ≤ b * ‖u‖ * ‖v‖) :
    @Norm.norm _ (canonicalBilinearNorm E) q ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound q hb
  intro u
  exact ContinuousLinearMap.opNorm_le_bound (q u)
    (mul_nonneg hb (norm_nonneg u)) (h u)

attribute [local instance] canonicalBilinearNorm

def ExpectedWholeB2860 : Prop :=
  ∀ (s : TargetSetup),
    let U := s.BanachSpace
    let μ := patchedConeMeasure s.x.representative (s.degree : ℝ)
    let ν := complementMeasure s.x.representative
    let j := coreToBanach s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order
    ∃ Q : U →L[ℝ] U →L[ℝ] ℝ,
      ‖Q‖ ≤ 12 ∧
      (∀ (u v : U), ‖Q u v‖ ≤ 12 * ‖u‖ * ‖v‖) ∧
      (∀ (a b : TargetCore s),
        Integrable (nativeMixedQuadraticTrace s a b) μ ∧
        Integrable (fun p => targetConeRatio s p * nativeMixedQuadraticTrace s a b p) ν ∧
        Q (j a) (j b) = (∫ p, nativeMixedQuadraticTrace s a b p ∂μ) ∧
        Q (j a) (j b) = (∫ p, targetConeRatio s p * nativeMixedQuadraticTrace s a b p ∂ν)) ∧
      (∀ (a : TargetCore s),
        (∀ p : Complement s.x.representative,
          nativeMixedQuadraticTrace s a a p = coneQuadraticTrace s a p) ∧
        Q (j a) (j a) = (∫ p, coneQuadraticTrace s a p ∂μ))

set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000

section ActualCoreObservation

open private CoreCarrier CoreCarrier.toCore CoreCarrier.ofCore originalCoreEmbedding
  originalCoreEmbedding_dense from KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
open private target_cone_value_continuous target_d1_cone_continuous
  from KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel

private abbrev M (s : TargetSetup) := Complement s.x.representative
private def coneμ (s : TargetSetup) : Measure (M s) :=
  patchedConeMeasure s.x.representative (s.degree : ℝ)
private abbrev Y (s : TargetSetup) := Lp HilbertSU2 2 (coneμ s)
private abbrev j (s : TargetSetup) := coreToBanach s.x.representative s.degree
  s.exponent s.degree_ne_zero (targetReference s.x) s.order

private theorem targetModel (s : TargetSetup) :
    BanachModelComparisonGoal s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order :=
  the_original_boundary_sobolev_completion_is_its_actual_banach_model
    s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order

private abbrev SCore (s : TargetSetup) := CoreCarrier (targetModel s).1
private abbrev toCore (s : TargetSetup) := CoreCarrier.toCore (targetModel s).1
private abbrev ofCore (s : TargetSetup) := CoreCarrier.ofCore (targetModel s).1
private abbrev embed (s : TargetSetup) := originalCoreEmbedding (targetModel s)

private theorem embed_dense (s : TargetSetup) : DenseRange (embed s) :=
  originalCoreEmbedding_dense (targetModel s)

private def zeroField (s : TargetSetup) (i : Fin 3) :
    ConeSmoothOneForm s.x.representative HilbertSU2 →ₗ[ℝ] (M s → HilbertSU2) where
  toFun a p := a p (targetConeFrame s p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def dField (s : TargetSetup) (i k : Fin 3) :
    ConeSmoothOneForm s.x.representative HilbertSU2 →ₗ[ℝ] (M s → HilbertSU2) where
  toFun a p := actualHilbertExterior (targetReference s.x) a p
    (targetConeFrame s p i) (targetConeFrame s p k)
  map_add' a b := by
    funext p
    simp only [actualHilbertExterior, map_add, Pi.add_apply, ContinuousLinearMap.add_apply]
  map_smul' t a := by
    funext p
    simp only [actualHilbertExterior, map_smul, Pi.smul_apply, ContinuousLinearMap.smul_apply,
      RingHom.id_apply]

private abbrev zeroWhole (s : TargetSetup) (a : TargetCore s) :=
  fieldCoordinates s.x.representative (s.degree : ℝ) (1 : Circle)
    (smoothNativeField s.x.representative (BoundaryOrbifoldSobolev.oneAsExtended
      s.x.representative a.val))

private theorem zeroWhole_mem (s : TargetSetup) (a : TargetCore s) :
    MemLp (zeroWhole s a) 2 (coneμ s) :=
  regularCoverSmooth_memL2 s.x.representative (Nat.ne_of_gt s.degree_pos)
    s.exponent (1 : Circle)
    (BoundaryOrbifoldSobolev.oneAsExtended s.x.representative a.val) a.property.1

private theorem zeroPoint_le (s : TargetSetup) (a : TargetCore s)
    (i : Fin 3) (p : M s) : ‖zeroField s i a.val p‖ ≤ ‖zeroWhole s a p‖ := by
  have e : zeroWhole s a p i.succ = zeroField s i a.val p := by
    fin_cases i <;> rfl
  rw [← e]
  exact PiLp.norm_apply_le (zeroWhole s a p) i.succ

private theorem zeroField_mem (s : TargetSetup) (a : TargetCore s) (i : Fin 3) :
    MemLp (zeroField s i a.val) 2 (coneμ s) :=
  (zeroWhole_mem s a).mono (target_cone_value_continuous s a i).aestronglyMeasurable
    (Eventually.of_forall (zeroPoint_le s a i))

private abbrev firstWhole (s : TargetSetup) (a : TargetCore s) :=
  BoundaryOrbifoldSobolev.oneJet s.x.representative s.degree s.degree_ne_zero
    (targetReference s.x).val (targetReference s.x).property.1 a.val 1

private theorem firstWhole_mem (s : TargetSetup) (a : TargetCore s) :
    MemLp (firstWhole s a) 2 (coneμ s) :=
  actual_target_first_jet_is_physical_L2 s a

private theorem dPoint_le (s : TargetSetup) (a : TargetCore s)
    (i k : Fin 3) (p : M s) : ‖dField s i k a.val p‖ ≤ 2 * ‖firstWhole s a p‖ := by
  change ‖actualHilbertExterior (targetReference s.x) a.val p
    (targetConeFrame s p i) (targetConeFrame s p k)‖ ≤ _
  rw [actual_target_D1_is_antisymmetrized_first_cone_jet]
  exact (norm_sub_le _ _).trans (by
    linarith [actual_target_first_cone_component_bound s a p i k,
      actual_target_first_cone_component_bound s a p k i])

private theorem dField_mem (s : TargetSetup) (a : TargetCore s) (i k : Fin 3) :
    MemLp (dField s i k a.val) 2 (coneμ s) := by
  refine ((firstWhole_mem s a).const_smul (2 : ℝ)).mono
    (target_d1_cone_continuous s a i k).aestronglyMeasurable ?_
  filter_upwards [] with p
  simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    using dPoint_le s a i k p

private theorem normLp_mono {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {ν : Measure X}
    {f : X → E} {g : X → F} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hle : ∀ᵐ p ∂ν, ‖f p‖ ≤ ‖g p‖) :
    ‖hf.toLp f‖ ≤ ‖hg.toLp g‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf.aestronglyMeasurable hle)

private theorem zeroBound (s : TargetSetup) (a : TargetCore s) (i : Fin 3) :
    ‖(zeroField_mem s a i).toLp (zeroField s i a.val)‖ ≤ ‖j s a‖ := by
  apply (normLp_mono (zeroField_mem s a i) (zeroWhole_mem s a)
    (Eventually.of_forall (zeroPoint_le s a i))).trans
  change ‖(j s a).val.fst‖ ≤ ‖(j s a).val‖
  exact WithLp.norm_fst_le (H s.x.representative (s.degree : ℝ)) (j s a).val

private theorem firstBound (s : TargetSetup) (a : TargetCore s) :
    ‖(firstWhole_mem s a).toLp (firstWhole s a)‖ ≤ ‖j s a‖ := by
  let q : Fin s.order := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) s.order_large⟩
  change ‖(j s a).val.snd q‖ ≤ ‖(j s a).val‖
  exact (PiLp.norm_apply_le (j s a).val.snd q).trans
    (WithLp.norm_snd_le (H s.x.representative (s.degree : ℝ)) (j s a).val)

private theorem dBound (s : TargetSetup) (a : TargetCore s) (i k : Fin 3) :
    ‖(dField_mem s a i k).toLp (dField s i k a.val)‖ ≤ 2 * ‖j s a‖ := by
  have hb := normLp_mono (dField_mem s a i k) ((firstWhole_mem s a).const_smul (2 : ℝ))
    (show ∀ᵐ p ∂coneμ s, ‖dField s i k a.val p‖ ≤ ‖((2 : ℝ) • firstWhole s a) p‖ from
      Eventually.of_forall fun p => by
        simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using dPoint_le s a i k p)
  rw [MemLp.toLp_const_smul (2 : ℝ) (firstWhole_mem s a), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (firstBound s a) (by norm_num))

private def lpLinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : TargetSetup) (F : E →ₗ[ℝ] (M s → HilbertSU2))
    (h : ∀ x, MemLp (F x) 2 (coneμ s)) : E →ₗ[ℝ] Y s where
  toFun x := (h x).toLp (F x)
  map_add' x y := by
    rw [← MemLp.toLp_add (h x) (h y)]
    exact (MemLp.toLp_eq_toLp_iff _ _).2
      (Eventually.of_forall (congrFun (F.map_add x y)))
  map_smul' t x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul t (h x)]
    exact (MemLp.toLp_eq_toLp_iff _ _).2
      (Eventually.of_forall (congrFun (F.map_smul t x)))

private def zLin (s : TargetSetup) (i : Fin 3) : SCore s →ₗ[ℝ] Y s :=
  lpLinear s ((zeroField s i).comp (CoreCarrier (targetModel s).1).subtype)
    (fun a => zeroField_mem s (toCore s a) i)

private def dLin (s : TargetSetup) (i k : Fin 3) : SCore s →ₗ[ℝ] Y s :=
  lpLinear s ((dField s i k).comp (CoreCarrier (targetModel s).1).subtype)
    (fun a => dField_mem s (toCore s a) i k)

private theorem zLinBound (s : TargetSetup) (i : Fin 3) (a : SCore s) :
    ‖zLin s i a‖ ≤ 1 * ‖embed s a‖ := by
  rw [one_mul]
  exact zeroBound s (toCore s a) i

private theorem dLinBound (s : TargetSetup) (i k : Fin 3) (a : SCore s) :
    ‖dLin s i k a‖ ≤ 2 * ‖embed s a‖ :=
  dBound s (toCore s a) i k

private def Z (s : TargetSetup) (i : Fin 3) : s.BanachSpace →L[ℝ] Y s :=
  (zLin s i).extendOfNorm (embed s)

private def D1 (s : TargetSetup) (i k : Fin 3) : s.BanachSpace →L[ℝ] Y s :=
  (dLin s i k).extendOfNorm (embed s)

private theorem Z_norm (s : TargetSetup) (i : Fin 3) : ‖Z s i‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (f := zLin s i) (e := embed s)
    (embed_dense s) zero_le_one (zLinBound s i)

private theorem D1_norm (s : TargetSetup) (i k : Fin 3) : ‖D1 s i k‖ ≤ 2 :=
  LinearMap.opNorm_extendOfNorm_le (f := dLin s i k) (e := embed s)
    (embed_dense s) (by norm_num) (dLinBound s i k)

private theorem Z_actual (s : TargetSetup) (a : TargetCore s) (i : Fin 3) :
    (Z s i (j s a) : M s → HilbertSU2) =ᵐ[coneμ s] zeroField s i a.val := by
  have h : Z s i (j s a) = zLin s i (ofCore s a) :=
    LinearMap.extendOfNorm_eq (f := zLin s i) (e := embed s)
      (embed_dense s) ⟨1,zLinBound s i⟩ (ofCore s a)
  rw [h]
  exact (zeroField_mem s a i).coeFn_toLp

private theorem D1_actual (s : TargetSetup) (a : TargetCore s) (i k : Fin 3) :
    (D1 s i k (j s a) : M s → HilbertSU2) =ᵐ[coneμ s] dField s i k a.val := by
  have h : D1 s i k (j s a) = dLin s i k (ofCore s a) :=
    LinearMap.extendOfNorm_eq (f := dLin s i k) (e := embed s)
      (embed_dense s) ⟨2,dLinBound s i k⟩ (ofCore s a)
  rw [h]
  exact (dField_mem s a i k).coeFn_toLp

private def qVal (s : TargetSetup) (u v : s.BanachSpace) : ℝ :=
  (-2 : ℝ) * ⟪Z s 0 u, D1 s 1 2 v⟫_ℝ +
  (-2 : ℝ) * ⟪Z s 1 u, D1 s 2 0 v⟫_ℝ +
  (-2 : ℝ) * ⟪Z s 2 u, D1 s 0 1 v⟫_ℝ

private def qLinear (s : TargetSetup) : s.BanachSpace →ₗ[ℝ] s.BanachSpace →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (qVal s)
    (fun x y z => by simp only [qVal, map_add, inner_add_left]; ring)
    (fun t x z => by simp only [qVal, map_smul, real_inner_smul_left, smul_eq_mul]; ring)
    (fun x y z => by simp only [qVal, map_add, inner_add_right]; ring)
    (fun t x z => by simp only [qVal, map_smul, real_inner_smul_right, smul_eq_mul]; ring)

private theorem oneTerm_bound (s : TargetSetup) (i k l : Fin 3)
    (u v : s.BanachSpace) :
    ‖(-2 : ℝ) * ⟪Z s i u, D1 s k l v⟫_ℝ‖ ≤ 4 * ‖u‖ * ‖v‖ := by
  have hx : ‖Z s i u‖ ≤ ‖u‖ := by
    simpa only [one_mul] using ((Z s i).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (Z_norm s i) (norm_nonneg u))
  have hy : ‖D1 s k l v‖ ≤ 2 * ‖v‖ :=
    ((D1 s k l).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (D1_norm s k l) (norm_nonneg v))
  calc
    _ = 2 * ‖⟪Z s i u, D1 s k l v⟫_ℝ‖ := by
      rw [norm_mul, show ‖(-2 : ℝ)‖ = 2 by norm_num [Real.norm_eq_abs]]
    _ ≤ 2 * (‖Z s i u‖ * ‖D1 s k l v‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) _ _) (by norm_num)
    _ ≤ 2 * (‖u‖ * (2 * ‖v‖)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hx hy (norm_nonneg _) (norm_nonneg _))
        (by norm_num)
    _ = 4 * ‖u‖ * ‖v‖ := by ring

private theorem qVal_bound (s : TargetSetup) (u v : s.BanachSpace) :
    ‖qVal s u v‖ ≤ 12 * ‖u‖ * ‖v‖ := by
  unfold qVal
  calc
    _ ≤ ‖(-2 : ℝ) * ⟪Z s 0 u, D1 s 1 2 v⟫_ℝ‖ +
      ‖(-2 : ℝ) * ⟪Z s 1 u, D1 s 2 0 v⟫_ℝ‖ +
      ‖(-2 : ℝ) * ⟪Z s 2 u, D1 s 0 1 v⟫_ℝ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (4 * ‖u‖ * ‖v‖) + (4 * ‖u‖ * ‖v‖) + (4 * ‖u‖ * ‖v‖) :=
        add_le_add (add_le_add (oneTerm_bound s 0 1 2 u v) (oneTerm_bound s 1 2 0 u v))
          (oneTerm_bound s 2 0 1 u v)
    _ = 12 * ‖u‖ * ‖v‖ := by ring

private def Q (s : TargetSetup) : s.BanachSpace →L[ℝ] s.BanachSpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (qLinear s) 12 (qVal_bound s)

private theorem Q_apply_bound (s : TargetSetup) (u v : s.BanachSpace) :
    ‖Q s u v‖ ≤ 12 * ‖u‖ * ‖v‖ :=
  qVal_bound s u v

private theorem Q_norm (s : TargetSetup) : ‖Q s‖ ≤ 12 :=
  canonicalBilinearNorm_le (Q s) 12 (by norm_num) (Q_apply_bound s)

private def pairedCoreRows (s : TargetSetup) (a b : TargetCore s) (i k l : Fin 3)
    (p : M s) : ℝ := ⟪zeroField s i a.val p, dField s k l b.val p⟫_ℝ

private theorem pairedCoreRows_actual (s : TargetSetup) (a b : TargetCore s)
    (i k l : Fin 3) :
    Integrable (pairedCoreRows s a b i k l) (coneμ s) ∧
    ⟪Z s i (j s a), D1 s k l (j s b)⟫_ℝ =
      ∫ p, pairedCoreRows s a b i k l p ∂coneμ s := by
  let u := Z s i (j s a)
  let v := D1 s k l (j s b)
  have he : (fun p => ⟪u p, v p⟫_ℝ) =ᵐ[coneμ s] pairedCoreRows s a b i k l := by
    filter_upwards [Z_actual s a i, D1_actual s b k l] with p hp hq
    change ⟪u p, v p⟫_ℝ = ⟪zeroField s i a.val p, dField s k l b.val p⟫_ℝ
    change u p = zeroField s i a.val p at hp
    change v p = dField s k l b.val p at hq
    rw [hp,hq]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) u v).congr he,
    (L2.inner_def u v).trans (integral_congr_ae he)⟩

private theorem Q_matches_native_cone (s : TargetSetup) (a b : TargetCore s) :
    Integrable (nativeMixedQuadraticTrace s a b) (coneμ s) ∧
    Q s (j s a) (j s b) = ∫ p, nativeMixedQuadraticTrace s a b p ∂coneμ s := by
  obtain ⟨hm₀,h₀⟩ := pairedCoreRows_actual s a b 0 1 2
  obtain ⟨hm₁,h₁⟩ := pairedCoreRows_actual s a b 1 2 0
  obtain ⟨hm₂,h₂⟩ := pairedCoreRows_actual s a b 2 0 1
  let A : M s → ℝ := fun p => (-2 : ℝ) * pairedCoreRows s a b 0 1 2 p
  let B : M s → ℝ := fun p => (-2 : ℝ) * pairedCoreRows s a b 1 2 0 p
  let C : M s → ℝ := fun p => (-2 : ℝ) * pairedCoreRows s a b 2 0 1 p
  have ha : Integrable A (coneμ s) := hm₀.const_mul (-2)
  have hb : Integrable B (coneμ s) := hm₁.const_mul (-2)
  have hc : Integrable C (coneμ s) := hm₂.const_mul (-2)
  refine ⟨(ha.add hb).add hc,?_⟩
  change qVal s (j s a) (j s b) = ∫ p, A p + B p + C p ∂coneμ s
  have hSplit :
      (∫ p, A p + B p + C p ∂coneμ s) =
        (∫ p, A p ∂coneμ s) + (∫ p, B p ∂coneμ s) + (∫ p, C p ∂coneμ s) :=
    (integral_add (ha.add hb) hc).trans
      (congrArg (fun x : ℝ => x + ∫ p, C p ∂coneμ s) (integral_add ha hb))
  rw [hSplit]
  unfold qVal A B C
  simp only [integral_const_mul, h₀, h₁, h₂]

private theorem nativeMixed_diag (s : TargetSetup) (a : TargetCore s) (p : M s) :
    nativeMixedQuadraticTrace s a a p = coneQuadraticTrace s a p := rfl

/-- A bounded original Chern–Simons quadratic input, ordered in its two actual
arguments; the diagonal is the original geometric cone density. -/
theorem the_same_target_native_quadratic_trace_extends_to_its_actual_banach_space :
    ExpectedWholeB2860 := by
  intro s
  refine ⟨Q s, Q_norm s, Q_apply_bound s, ?_,?_⟩
  · intro a b
    obtain ⟨hCone,hEqCone⟩ := Q_matches_native_cone s a b
    have hr := patchedConeMeasure_integral_of_integrable s.x.representative
      s.degree_ne_zero (1 : Circle) (nativeMixedQuadraticTrace s a b) hCone
    obtain ⟨hRound,hEqRound⟩ :=
      (show Integrable (fun p => targetConeRatio s p * nativeMixedQuadraticTrace s a b p)
          (complementMeasure s.x.representative) ∧
        (∫ p, nativeMixedQuadraticTrace s a b p ∂coneμ s) =
          ∫ p, targetConeRatio s p * nativeMixedQuadraticTrace s a b p
            ∂complementMeasure s.x.representative from
        by simpa only [coneμ, targetConeRatio, smul_eq_mul] using hr)
    exact ⟨hCone,hRound,hEqCone,hEqCone.trans hEqRound⟩
  · intro a
    exact ⟨nativeMixed_diag s a, (Q_matches_native_cone s a a).2.trans
      (integral_congr_ae (Eventually.of_forall (nativeMixed_diag s a)))⟩

end ActualCoreObservation


/-- Independent exact reader frozen before implementation. -/
def IndependentWholeB2860 : Prop :=
  ∀ (s : TargetSetup),
    let U := s.BanachSpace
    let μ := patchedConeMeasure s.x.representative (s.degree : ℝ)
    let ν := complementMeasure s.x.representative
    let j := coreToBanach s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order
    ∃ Q : U →L[ℝ] U →L[ℝ] ℝ,
      ‖Q‖ ≤ 12 ∧
      (∀ (u v : U), ‖Q u v‖ ≤ 12 * ‖u‖ * ‖v‖) ∧
      (∀ (a b : TargetCore s),
        Integrable (nativeMixedQuadraticTrace s a b) μ ∧
        Integrable (fun p => targetConeRatio s p * nativeMixedQuadraticTrace s a b p) ν ∧
        Q (j a) (j b) = (∫ p, nativeMixedQuadraticTrace s a b p ∂μ) ∧
        Q (j a) (j b) = (∫ p, targetConeRatio s p * nativeMixedQuadraticTrace s a b p ∂ν)) ∧
      (∀ (a : TargetCore s),
        (∀ p : Complement s.x.representative,
          nativeMixedQuadraticTrace s a a p = coneQuadraticTrace s a p) ∧
        Q (j a) (j a) = (∫ p, coneQuadraticTrace s a p ∂μ))

example : ExpectedWholeB2860 = IndependentWholeB2860 := rfl

end KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic

open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic.the_same_target_native_quadratic_trace_extends_to_its_actual_banach_space
  let rows : Array (String × Name × Nat × String) := #[
    (".the_original_boundary_sobolev_completion_is_its_actual_banach_model",`KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel,6,"B2847_same_target_reference_original_model"),
    (".originalCoreEmbedding_dense",`KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace,0,"B2838_original_actual_core_dense_protected"),
    (".actual_target_D1_is_antisymmetrized_first_cone_jet",`KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip,5,"B2859_D1_same_ordered_antisym"),
    (".actual_target_first_jet_is_physical_L2",`KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip,2,"B2859_same_first_physical_L2"),
    (".actual_target_first_cone_component_bound",`KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip,5,"B2859_same_actual_ordered_first_component_norm"),
    (".patchedConeMeasure_integral_of_integrable",`KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeBochner,0,"original_weighted_round_exact_same_cone_measure")]
  let seen ← IO.mkRef (#[root] : Array Name)
  let pending ← IO.mkRef (#[root] : Array Name)
  let used ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in List.range 512 do
    let st ← pending.get
    if st.isEmpty then break
    let nm := st.back!
    pending.set st.pop
    let some d := env.find? nm | throwError "B2860_ORIGINAL_NATIVE_PROOF_NOT_FOUND {nm}"
    let some v := d.value? (allowOpaque := true) | continue
    let visit : BaseIO Unit := v.forEach fun x => do
      if let .const n _ := x then
        if (env.getModuleIdxFor? n).isNone then
          let oo ← seen.get
          if !oo.contains n then
            seen.modify (·.push n)
            pending.modify (·.push n)
      if x.isApp then
        if let .const n _ := x.getAppFn then
          if rows.any (fun row => n.toString.endsWith row.1) then
            used.modify (·.push (n,nm,x.getAppNumArgs'))
    liftM visit
  unless (← pending.get).isEmpty do throwError "B2860_ORIGINAL_NATIVE_PROOF_WALK_BUDGET"
  for (suffix,home,arity,label) in rows do
    let ys := (← used.get).filter fun y =>
      y.1.toString.endsWith suffix &&
        (env.getModuleIdxFor? y.1).map (fun k => env.header.moduleNames[k]!) == some home
    let n := ys.foldl (fun v y => max v y.2.2) 0
    unless n > 0 && (arity == 0 || n == arity) do
      throwError "B2860_ORIGINAL_NATIVE_REAL_PARENT_MISSING {label} argc {n} expected {arity}"
    logInfo m!"B2860_ACTUAL_NATIVE_MAIN_PARENT {label} argCount={n} through={(ys.filter fun y => y.2.2 == n).toList}"
  for nm in #[root, `KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic.IndependentWholeB2860] do
    let ax ← Lean.collectAxioms nm
    unless ax.size == 3 && ax.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "B2860_ORIGINAL_NATIVE_MAIN_AXIOMS_MISMATCH {nm} {ax}"
    logInfo m!"B2860_ORIGINAL_NATIVE_EXACT_CLOSED_MAIN_STD3 {nm} {ax}"
