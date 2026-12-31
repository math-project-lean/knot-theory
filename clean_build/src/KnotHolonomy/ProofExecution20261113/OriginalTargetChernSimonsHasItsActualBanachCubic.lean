import KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic
import KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeBochner
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.Module.Multilinear.Basic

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
open KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic

/-- This is the exact original full coordinate field L⁴ row, rather than an
assumed cubic integrability, an assumed extension, or an arbitrary Sobolev model. -/
def NativePhysicalL4At (s : TargetSetup) (C : ℝ) : Prop :=
  ∀ (a : Core s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order),
    let v := FixedCone.fieldCoordinates s.x.representative (s.degree : ℝ) (1 : Circle)
      (FixedCone.smoothNativeField s.x.representative
        (BoundaryOrbifoldSobolev.oneAsExtended s.x.representative a.val))
    let μ := patchedConeMeasure s.x.representative (s.degree : ℝ)
    MemLp v 4 μ ∧ (eLpNorm v 4 μ).toReal ≤ C *
      ‖coreToBanach s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order a‖

/-- Ordered mixed coefficient of the original signed Cartan trace in the genuine
positive cone frame. Its bracket has exactly the original adjoint convention. -/
def nativeMixedCubicTrace (s : TargetSetup) (a b c : TargetCore s)
    (p : Complement s.x.representative) : ℝ :=
  let e := targetConeFrame s p
  (-2 : ℝ) * ⟪a.val p (e 0), adjoint (toActual (b.val p (e 1))) (c.val p (e 2))⟫_ℝ +
  (-2 : ℝ) * ⟪a.val p (e 1), adjoint (toActual (b.val p (e 2))) (c.val p (e 0))⟫_ℝ +
  (-2 : ℝ) * ⟪a.val p (e 2), adjoint (toActual (b.val p (e 0))) (c.val p (e 1))⟫_ℝ

/-- Six-permutation polarization; not an assumption on the ordered mixed coefficient. -/
def signedSixfoldAverage {E : Type*} (f : E → E → E → ℝ) (x y z : E) : ℝ :=
  (f x y z + f x z y + f y x z + f y z x + f z x y + f z y x) / 6

def nativeSymmetricCubicTrace (s : TargetSetup) (a b c : TargetCore s)
    (p : Complement s.x.representative) : ℝ :=
  signedSixfoldAverage (fun x y z => nativeMixedCubicTrace s x y z p) a b c

abbrev CubicForm (U : Type*) [AddCommMonoid U] [Module ℝ U] [TopologicalSpace U] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin 3 => U) ℝ

def Symmetric (U : Type*) [AddCommMonoid U] [Module ℝ U] [TopologicalSpace U]
    (T : CubicForm U) : Prop :=
  ∀ u v w : U, T ![u,v,w] = T ![v,u,w] ∧ T ![u,v,w] = T ![u,w,v]

def ExpectedOriginalWholeB2865 : Prop :=
  ∀ (s : TargetSetup) (C : ℝ), 0 ≤ C → NativePhysicalL4At s C →
    let U := s.BanachSpace
    let μ := patchedConeMeasure s.x.representative (s.degree : ℝ)
    let μround := complementMeasure s.x.representative
    let j := coreToBanach s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order
    ∃ (O T : CubicForm U),
      (∀ u v w : U,
        ‖O ![u,v,w]‖ ≤ 12 * C ^ 2 * ‖u‖ * ‖v‖ * ‖w‖ ∧
        ‖T ![u,v,w]‖ ≤ 12 * C ^ 2 * ‖u‖ * ‖v‖ * ‖w‖ ∧
        T ![u,v,w] = signedSixfoldAverage (fun x y z => O ![x,y,z]) u v w) ∧
      Symmetric U T ∧
      (∀ a b c : TargetCore s,
        Integrable (nativeMixedCubicTrace s a b c) μ ∧
        Integrable (fun p => targetConeRatio s p * nativeMixedCubicTrace s a b c p) μround ∧
        O ![j a,j b,j c] = (∫ p, nativeMixedCubicTrace s a b c p ∂μ) ∧
        O ![j a,j b,j c] = (∫ p, targetConeRatio s p * nativeMixedCubicTrace s a b c p ∂μround) ∧
        Integrable (nativeSymmetricCubicTrace s a b c) μ ∧
        Integrable (fun p => targetConeRatio s p * nativeSymmetricCubicTrace s a b c p) μround ∧
        T ![j a,j b,j c] = (∫ p, nativeSymmetricCubicTrace s a b c p ∂μ) ∧
        T ![j a,j b,j c] = (∫ p, targetConeRatio s p * nativeSymmetricCubicTrace s a b c p ∂μround)) ∧
      (∀ a : TargetCore s,
        (∀ p : Complement s.x.representative,
          nativeMixedCubicTrace s a a a p = coneCubicTrace s a p ∧
          nativeSymmetricCubicTrace s a a a p = coneCubicTrace s a p) ∧
        T ![j a,j a,j a] = (∫ p, coneCubicTrace s a p ∂μ)) ∧
      (∀ R : CubicForm U, (∀ a b c : TargetCore s,
        R ![j a,j b,j c] = (∫ p, nativeMixedCubicTrace s a b c p ∂μ)) → R = O) ∧
      (∀ R : CubicForm U, Symmetric U R → (∀ a : TargetCore s,
        R ![j a,j a,j a] = (∫ p, coneCubicTrace s a p ∂μ)) → R = T)


set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000

open private coneμ M Y SCore toCore ofCore embed embed_dense j zeroField zeroWhole zeroPoint_le
  Z Z_norm Z_actual
  from KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic
open private target_cone_value_continuous hilbertBracketLinear
  from KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip

private abbrev H4 (s : TargetSetup) := Lp HilbertSU2 4 (coneμ s)

local instance fact_one_le_four : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance holder_four_four_two : (4 : ℝ≥0∞).HolderTriple 4 2 := by
  apply (ENNReal.holderTriple_iff (4 : ℝ≥0∞) 4 2).2
  have h₄ : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  calc
    (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ =
        (2 : ℝ≥0∞)⁻¹ / 2 + (2 : ℝ≥0∞)⁻¹ / 2 := by
      rw [h₄, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num)), div_eq_mul_inv]
    _ = _ := ENNReal.add_halves _

private theorem z4Mem (s : TargetSetup) (C : ℝ)
    (h : NativePhysicalL4At s C) (a : TargetCore s) (i : Fin 3) :
    MemLp (zeroField s i a.val) 4 (coneμ s) :=
  ((h a).1 : MemLp (zeroWhole s a) 4 (coneμ s)).mono
    (target_cone_value_continuous s a i).aestronglyMeasurable
    (Eventually.of_forall (fun p => (zeroPoint_le s a i p).trans le_rfl))

private def z4Lin (s : TargetSetup) (C : ℝ) (h : NativePhysicalL4At s C)
    (i : Fin 3) : SCore s →ₗ[ℝ] H4 s where
  toFun x := (z4Mem s C h (toCore s x) i).toLp (zeroField s i (toCore s x).val)
  map_add' x y := by
    rw [← MemLp.toLp_add (z4Mem s C h (toCore s x) i) (z4Mem s C h (toCore s y) i)]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall (fun _ => rfl))
  map_smul' t x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul t (z4Mem s C h (toCore s x) i)]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall (fun _ => rfl))

private theorem z4Lin_bound (s : TargetSetup) (C : ℝ)
    (h : NativePhysicalL4At s C) (i : Fin 3) (x : SCore s) :
    (norm (z4Lin s C h i x)) ≤ C * (norm (embed s x)) := by
  let a := toCore s x
  let hg : MemLp (zeroWhole s a) 4 (coneμ s) := (h a).1
  change (norm ((z4Mem s C h a i).toLp (zeroField s i a.val))) ≤ C * (norm (j s a))
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono hg.eLpNorm_ne_top
    (eLpNorm_mono_ae (z4Mem s C h a i).aestronglyMeasurable
      (Eventually.of_forall (fun p => (zeroPoint_le s a i p).trans le_rfl)))).trans (h a).2

private def Z4 (s : TargetSetup) (C : ℝ) (h : NativePhysicalL4At s C) (i : Fin 3) :
    s.BanachSpace →L[ℝ] H4 s :=
  (z4Lin s C h i).extendOfNorm (embed s)

private theorem Z4_norm (s : TargetSetup) (C : ℝ) (hC : 0 ≤ C)
    (h : NativePhysicalL4At s C) (i : Fin 3) : (norm (Z4 s C h i)) ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (f := z4Lin s C h i) (e := embed s)
    (embed_dense s) hC (z4Lin_bound s C h i)

private theorem Z4_actual (s : TargetSetup) (C : ℝ) (h : NativePhysicalL4At s C)
    (a : TargetCore s) (i : Fin 3) :
    (Z4 s C h i (j s a) : M s → HilbertSU2) =ᵐ[coneμ s] zeroField s i a.val := by
  have he : Z4 s C h i (j s a) = z4Lin s C h i (ofCore s a) :=
    LinearMap.extendOfNorm_eq (f := z4Lin s C h i) (e := embed s)
      (embed_dense s) ⟨C,z4Lin_bound s C h i⟩ (ofCore s a)
  rw [he]
  exact (z4Mem s C h a i).coeFn_toLp

private def nativeAdjointBilin : HilbertSU2 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2 :=
  LinearMap.mkContinuous₂ hilbertBracketLinear 2 (fun _ _ => norm_adjoint_apply_le _ _)

private theorem nativeAdjointBilin_apply (x y : HilbertSU2) :
    nativeAdjointBilin x y = adjoint (toActual x) y := rfl

private theorem nativeAdjointBilin_norm : (norm (nativeAdjointBilin)) ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (norm_nonneg x))
  intro y
  rw [nativeAdjointBilin_apply]
  exact norm_adjoint_apply_le _ _

private def nativeBracket4 (s : TargetSetup) : H4 s →L[ℝ] H4 s →L[ℝ] Y s :=
  ContinuousLinearMap.holderL (coneμ s) 4 4 2 nativeAdjointBilin

private theorem nativeBracket4_norm (s : TargetSetup) (f g : H4 s) :
    (norm (nativeBracket4 s f g)) ≤ 2 * (norm (f)) * (norm (g)) := by
  rw [nativeBracket4, ContinuousLinearMap.holderL_apply_apply]
  apply (ContinuousLinearMap.norm_holder_apply_apply_le (r := (2 : ℝ≥0∞)) nativeAdjointBilin f g).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right nativeAdjointBilin_norm (norm_nonneg f)) (norm_nonneg g)

private theorem nativeBracket4_actual (s : TargetSetup) (f g : H4 s) :
    (nativeBracket4 s f g : M s → HilbertSU2) =ᵐ[coneμ s]
      (fun p => adjoint (toActual (f p)) (g p)) := by
  rw [nativeBracket4,ContinuousLinearMap.holderL_apply_apply]
  simpa only [nativeAdjointBilin_apply] using
    ContinuousLinearMap.coeFn_holder (r := (2 : ℝ≥0∞)) nativeAdjointBilin f g

private def nativeThirdTerm (s : TargetSetup) (C : ℝ) (h : NativePhysicalL4At s C)
    (i k l : Fin 3) (u v w : s.BanachSpace) : ℝ :=
  (-2 : ℝ) * ⟪Z s i u, nativeBracket4 s (Z4 s C h k v) (Z4 s C h l w)⟫_ℝ

private def nativeOrderedVal (s : TargetSetup) (C : ℝ) (h : NativePhysicalL4At s C)
    (u v w : s.BanachSpace) : ℝ :=
  nativeThirdTerm s C h 0 1 2 u v w + nativeThirdTerm s C h 1 2 0 u v w +
    nativeThirdTerm s C h 2 0 1 u v w

private theorem nativeThirdTerm_bound (s : TargetSetup) (C : ℝ) (hC : 0 ≤ C)
    (h : NativePhysicalL4At s C) (i k l : Fin 3) (u v w : s.BanachSpace) :
    (norm (nativeThirdTerm s C h i k l u v w)) ≤ 4*C ^ 2*(norm (u))*(norm (v))*(norm (w)) := by
  have hu : (norm (Z s i u)) ≤ (norm (u)) := by
    simpa only [one_mul] using ((Z s i).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (Z_norm s i) (norm_nonneg u))
  have hv : (norm (Z4 s C h k v)) ≤ C*(norm (v)) :=
    ((Z4 s C h k).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (Z4_norm s C hC h k) (norm_nonneg v))
  have hw : (norm (Z4 s C h l w)) ≤ C*(norm (w)) :=
    ((Z4 s C h l).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (Z4_norm s C hC h l) (norm_nonneg w))
  let q := nativeBracket4 s (Z4 s C h k v) (Z4 s C h l w)
  have hq : (norm (q)) ≤ 2*(C*(norm (v)))*(C*(norm (w))) :=
    (nativeBracket4_norm s _ _).trans <|
      mul_le_mul
        (mul_le_mul_of_nonneg_left hv (by norm_num)) hw
        (norm_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hC (norm_nonneg v)))
  change (norm ((-2 : ℝ) * ⟪Z s i u,q⟫_ℝ)) ≤ _
  rw [norm_mul, show (norm ((-2 : ℝ))) = 2 by norm_num [Real.norm_eq_abs]]
  calc
    _ ≤ 2*((norm (Z s i u))*(norm (q))) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) _ _) (by norm_num)
    _ ≤ 2*((norm (u))*(2*(C*(norm (v)))*(C*(norm (w))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hu hq (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = 4*C ^ 2*(norm (u))*(norm (v))*(norm (w)) := by ring

private theorem nativeOrderedVal_bound (s : TargetSetup) (C : ℝ) (hC : 0 ≤ C)
    (h : NativePhysicalL4At s C) (u v w : s.BanachSpace) :
    (norm (nativeOrderedVal s C h u v w)) ≤ 12*C ^ 2*(norm (u))*(norm (v))*(norm (w)) := by
  unfold nativeOrderedVal
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  linarith [nativeThirdTerm_bound s C hC h 0 1 2 u v w,
    nativeThirdTerm_bound s C hC h 1 2 0 u v w,
    nativeThirdTerm_bound s C hC h 2 0 1 u v w]

private def nativeCoreTerm (s : TargetSetup) (a b c : TargetCore s) (i k l : Fin 3)
    (p : M s) : ℝ :=
  (-2 : ℝ) * ⟪zeroField s i a.val p,
    adjoint (toActual (zeroField s k b.val p)) (zeroField s l c.val p)⟫_ℝ

private theorem nativeThirdTerm_actual (s : TargetSetup) (C : ℝ) (h : NativePhysicalL4At s C)
    (a b c : TargetCore s) (i k l : Fin 3) :
    Integrable (nativeCoreTerm s a b c i k l) (coneμ s) ∧
    nativeThirdTerm s C h i k l (j s a) (j s b) (j s c) =
      ∫ p, nativeCoreTerm s a b c i k l p ∂coneμ s := by
  let x := Z s i (j s a)
  let y := Z4 s C h k (j s b)
  let z := Z4 s C h l (j s c)
  let B := nativeBracket4 s y z
  have hE : (fun p => ⟪x p, B p⟫_ℝ) =ᵐ[coneμ s] fun p =>
      ⟪zeroField s i a.val p, adjoint (toActual (zeroField s k b.val p))
        (zeroField s l c.val p)⟫_ℝ := by
    filter_upwards [Z_actual s a i, Z4_actual s C h b k, Z4_actual s C h c l,
      nativeBracket4_actual s y z] with p h₀ h₁ h₂ hb
    change x p = zeroField s i a.val p at h₀
    change y p = zeroField s k b.val p at h₁
    change z p = zeroField s l c.val p at h₂
    change B p = adjoint (toActual (y p)) (z p) at hb
    simp only [h₀,h₁,h₂,hb]
  refine ⟨((L2.integrable_inner (𝕜 := ℝ) x B).congr hE).const_mul (-2),?_⟩
  change (-2 : ℝ)*⟪x,B⟫_ℝ = _
  unfold nativeCoreTerm
  rw [integral_const_mul, L2.inner_def x B, integral_congr_ae hE]

private theorem nativeOrderedVal_actual (s : TargetSetup) (C : ℝ) (h : NativePhysicalL4At s C)
    (a b c : TargetCore s) :
    Integrable (nativeMixedCubicTrace s a b c) (coneμ s) ∧
    nativeOrderedVal s C h (j s a) (j s b) (j s c) =
      ∫ p, nativeMixedCubicTrace s a b c p ∂coneμ s := by
  obtain ⟨hi₀,he₀⟩ := nativeThirdTerm_actual s C h a b c 0 1 2
  obtain ⟨hi₁,he₁⟩ := nativeThirdTerm_actual s C h a b c 1 2 0
  obtain ⟨hi₂,he₂⟩ := nativeThirdTerm_actual s C h a b c 2 0 1
  let f := nativeCoreTerm s a b c 0 1 2
  let g := nativeCoreTerm s a b c 1 2 0
  let k := nativeCoreTerm s a b c 2 0 1
  refine ⟨(hi₀.add hi₁).add hi₂,?_⟩
  change _ = ∫ p, (f p + g p) + k p ∂coneμ s
  have hSplit :
      (∫ p, (f p + g p) + k p ∂coneμ s) =
        ((∫ p, f p ∂coneμ s) + (∫ p, g p ∂coneμ s)) + (∫ p, k p ∂coneμ s) :=
    (integral_add (hi₀.add hi₁) hi₂).trans
      (congrArg (fun q : ℝ => q + ∫ p, k p ∂coneμ s) (integral_add hi₀ hi₁))
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) he₀ he₁) he₂).trans hSplit.symm

private theorem nativeMixed_diag (s : TargetSetup) (a : TargetCore s) (p : M s) :
    nativeMixedCubicTrace s a a a p = coneCubicTrace s a p := rfl

section ThreeVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev eval₃ (T : CubicForm E) (a b c : E) := T ![a,b,c]

private def ofThree (f : E → E → E → ℝ)
    (add₀ : ∀ x y v w, f (x+y) v w = f x v w + f y v w)
    (add₁ : ∀ u x y w, f u (x+y) w = f u x w + f u y w)
    (add₂ : ∀ u v x y, f u v (x+y) = f u v x + f u v y)
    (smul₀ : ∀ r x v w, f (r • x) v w = r * f x v w)
    (smul₁ : ∀ u r x w, f u (r • x) w = r * f u x w)
    (smul₂ : ∀ u v r x, f u v (r • x) = r * f u v x)
    (hc : Continuous fun x : Fin 3 → E => f (x 0) (x 1) (x 2)) :
    CubicForm E where
  toFun := fun v => f (v 0) (v 1) (v 2)
  map_update_add' := by
    intro _ v i x y
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · simpa only [Function.update_self, Function.update_of_ne (by omega : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 0)] using add₀ x y (v 1) (v 2)
    · simpa only [Function.update_self, Function.update_of_ne (by omega : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 1)] using add₁ (v 0) x y (v 2)
    · simpa only [Function.update_self, Function.update_of_ne (by omega : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 2)] using add₂ (v 0) (v 1) x y
  map_update_smul' := by
    intro _ v i r x
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · simpa only [Function.update_self, Function.update_of_ne (by omega : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 0),smul_eq_mul]
        using smul₀ r x (v 1) (v 2)
    · simpa only [Function.update_self, Function.update_of_ne (by omega : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 1),smul_eq_mul]
        using smul₁ (v 0) r x (v 2)
    · simpa only [Function.update_self, Function.update_of_ne (by omega : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 2),smul_eq_mul]
        using smul₂ (v 0) (v 1) r x
  cont := hc

private theorem triAdd₀ (T : CubicForm E) (a b x y : E) :
    eval₃ T (a+b) x y = eval₃ T a x y + eval₃ T b x y := by
  have he (q : E) : Function.update (![a,x,y] : Fin 3 → E) 0 q = ![q,x,y] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he] using T.map_update_add (![a,x,y] : Fin 3 → E) 0 a b

private theorem triAdd₁ (T : CubicForm E) (a b x y : E) :
    eval₃ T x (a+b) y = eval₃ T x a y + eval₃ T x b y := by
  have he (q : E) : Function.update (![x,a,y] : Fin 3 → E) 1 q = ![x,q,y] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he] using T.map_update_add (![x,a,y] : Fin 3 → E) 1 a b

private theorem triAdd₂ (T : CubicForm E) (a b x y : E) :
    eval₃ T x y (a+b) = eval₃ T x y a + eval₃ T x y b := by
  have he (q : E) : Function.update (![x,y,a] : Fin 3 → E) 2 q = ![x,y,q] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he] using T.map_update_add (![x,y,a] : Fin 3 → E) 2 a b

private theorem triSmul₀ (T : CubicForm E) (r : ℝ) (a x y : E) :
    eval₃ T (r • a) x y = r * eval₃ T a x y := by
  have he (q : E) : Function.update (![a,x,y] : Fin 3 → E) 0 q = ![q,x,y] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he,smul_eq_mul] using T.map_update_smul (![a,x,y] : Fin 3 → E) 0 r a

private theorem triSmul₁ (T : CubicForm E) (r : ℝ) (a x y : E) :
    eval₃ T x (r • a) y = r * eval₃ T x a y := by
  have he (q : E) : Function.update (![x,a,y] : Fin 3 → E) 1 q = ![x,q,y] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he,smul_eq_mul] using T.map_update_smul (![x,a,y] : Fin 3 → E) 1 r a

private theorem triSmul₂ (T : CubicForm E) (r : ℝ) (a x y : E) :
    eval₃ T x y (r • a) = r * eval₃ T x y a := by
  have he (q : E) : Function.update (![x,y,a] : Fin 3 → E) 2 q = ![x,y,q] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he,smul_eq_mul] using T.map_update_smul (![x,y,a] : Fin 3 → E) 2 r a

private theorem vec₃_norm_cont {X : Type*} [TopologicalSpace X] {a b c : X → E}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => (![a x,b x,c x] : Fin 3 → E)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private theorem eval₃_cont {X : Type*} [TopologicalSpace X] (T : CubicForm E)
    {a b c : X → E} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => eval₃ T (a x) (b x) (c x)) :=
  T.cont.comp (vec₃_norm_cont ha hb hc)

private theorem average_cont {X : Type*} [TopologicalSpace X] (T : CubicForm E)
    {a b c : X → E} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => signedSixfoldAverage (eval₃ T) (a x) (b x) (c x)) :=
  ((((((eval₃_cont T ha hb hc).add (eval₃_cont T ha hc hb)).add
      (eval₃_cont T hb ha hc)).add (eval₃_cont T hb hc ha)).add
      (eval₃_cont T hc ha hb)).add (eval₃_cont T hc hb ha)).div_const 6

private def sixfoldForm (T : CubicForm E) : CubicForm E :=
  ofThree (signedSixfoldAverage (eval₃ T))
    (fun _ _ _ _ => by simp only [signedSixfoldAverage,triAdd₀,triAdd₁,triAdd₂]; ring)
    (fun _ _ _ _ => by simp only [signedSixfoldAverage,triAdd₀,triAdd₁,triAdd₂]; ring)
    (fun _ _ _ _ => by simp only [signedSixfoldAverage,triAdd₀,triAdd₁,triAdd₂]; ring)
    (fun _ _ _ _ => by simp only [signedSixfoldAverage,triSmul₀,triSmul₁,triSmul₂]; ring)
    (fun _ _ _ _ => by simp only [signedSixfoldAverage,triSmul₀,triSmul₁,triSmul₂]; ring)
    (fun _ _ _ _ => by simp only [signedSixfoldAverage,triSmul₀,triSmul₁,triSmul₂]; ring)
    (average_cont T (continuous_apply 0) (continuous_apply 1) (continuous_apply 2))

private theorem sixfoldForm_apply (T : CubicForm E) (a b c : E) :
    eval₃ (sixfoldForm T) a b c = signedSixfoldAverage (eval₃ T) a b c := rfl

private theorem sixfoldForm_symmetric (T : CubicForm E) : Symmetric E (sixfoldForm T) := by
  intro u v w
  change eval₃ (sixfoldForm T) u v w = eval₃ (sixfoldForm T) v u w ∧
    eval₃ (sixfoldForm T) u v w = eval₃ (sixfoldForm T) u w v
  simp only [sixfoldForm_apply,signedSixfoldAverage]
  constructor <;> ring

private theorem sixfoldForm_bound (T : CubicForm E) (k : ℝ)
    (h : ∀ x y z : E, ‖eval₃ T x y z‖ ≤ k*‖x‖*‖y‖*‖z‖)
    (x y z : E) : ‖eval₃ (sixfoldForm T) x y z‖ ≤ k*‖x‖*‖y‖*‖z‖ := by
  let B := k*‖x‖*‖y‖*‖z‖
  have h₀ : ‖eval₃ T x y z‖ ≤ B := h x y z
  have h₁ : ‖eval₃ T x z y‖ ≤ B := by simpa only [B,mul_assoc,mul_left_comm,mul_comm] using h x z y
  have h₂ : ‖eval₃ T y x z‖ ≤ B := by simpa only [B,mul_assoc,mul_left_comm,mul_comm] using h y x z
  have h₃ : ‖eval₃ T y z x‖ ≤ B := by simpa only [B,mul_assoc,mul_left_comm,mul_comm] using h y z x
  have h₄ : ‖eval₃ T z x y‖ ≤ B := by simpa only [B,mul_assoc,mul_left_comm,mul_comm] using h z x y
  have h₅ : ‖eval₃ T z y x‖ ≤ B := by simpa only [B,mul_assoc,mul_left_comm,mul_comm] using h z y x
  rw [sixfoldForm_apply,signedSixfoldAverage,norm_div,
    show ‖(6 : ℝ)‖ = 6 by norm_num [Real.norm_eq_abs]]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).2
  change _ ≤ B*6
  have htmp := norm_add_le
    (eval₃ T x y z + eval₃ T x z y + eval₃ T y x z + eval₃ T y z x + eval₃ T z x y)
    (eval₃ T z y x)
  linarith [htmp,
    norm_add_le (eval₃ T x y z + eval₃ T x z y + eval₃ T y x z + eval₃ T y z x) (eval₃ T z x y),
    norm_add_le (eval₃ T x y z + eval₃ T x z y + eval₃ T y x z) (eval₃ T y z x),
    norm_add_le (eval₃ T x y z + eval₃ T x z y) (eval₃ T y x z),
    norm_add_le (eval₃ T x y z) (eval₃ T x z y)]

private theorem sixfoldForm_diag (T : CubicForm E) (x : E) :
    eval₃ (sixfoldForm T) x x x = eval₃ T x x x := by
  rw [sixfoldForm_apply,signedSixfoldAverage]
  ring

/-- Closed equalizer proof, with no topology or completeness assumption on the
domain of the original dense embedding itself. -/
theorem continuous_real_eq_of_same_dense_read {X : Type*} {V : Type*} [TopologicalSpace V]
    (j₀ : X → V) (hj : DenseRange j₀) {f g : V → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, f (j₀ x) = g (j₀ x)) : f = g := by
  have HE : closure (Set.range j₀) ⊆ {x | f x = g x} :=
    closure_minimal (by rintro _ ⟨x,rfl⟩; exact he x) (isClosed_eq hf hg)
  exact funext (fun x => HE (hj x))

private theorem cubic_eq_of_all_values (R O : CubicForm E)
    (h : ∀ x y z : E, eval₃ R x y z = eval₃ O x y z) : R = O := by
  ext v
  have he : (![v 0,v 1,v 2] : Fin 3 → E) = v := by
    funext i
    fin_cases i <;> rfl
  simpa only [eval₃,he] using h (v 0) (v 1) (v 2)

private theorem cubic_eq_of_mixed_dense {X : Type*} (j₀ : X → E) (hj : DenseRange j₀)
    (R O : CubicForm E)
    (h : ∀ a b c : X, eval₃ R (j₀ a) (j₀ b) (j₀ c) = eval₃ O (j₀ a) (j₀ b) (j₀ c)) :
    R = O := by
  have h₂ (a b : X) (z : E) : eval₃ R (j₀ a) (j₀ b) z = eval₃ O (j₀ a) (j₀ b) z :=
    congrFun (continuous_real_eq_of_same_dense_read j₀ hj
      (eval₃_cont R continuous_const continuous_const continuous_id)
      (eval₃_cont O continuous_const continuous_const continuous_id) (h a b)) z
  have h₁ (a : X) (y z : E) : eval₃ R (j₀ a) y z = eval₃ O (j₀ a) y z :=
    congrFun (continuous_real_eq_of_same_dense_read j₀ hj
      (eval₃_cont R continuous_const continuous_id continuous_const)
      (eval₃_cont O continuous_const continuous_id continuous_const) (fun b => h₂ a b z)) y
  exact cubic_eq_of_all_values R O (fun x y z =>
    congrFun (continuous_real_eq_of_same_dense_read j₀ hj
      (eval₃_cont R continuous_id continuous_const continuous_const)
      (eval₃_cont O continuous_id continuous_const continuous_const) (fun a => h₁ a y z)) x)

private theorem cubic_true_polarization (T : CubicForm E) (hT : Symmetric E T)
    (x y z : E) :
    let F := fun w => eval₃ T w w w
    F (x+y+z) - F (x+y) - F (x+z) - F (y+z) + F x + F y + F z =
      6 * eval₃ T x y z := by
  have h₁ : eval₃ T x z y = eval₃ T x y z := (hT x y z).2.symm
  have h₂ : eval₃ T y x z = eval₃ T x y z := (hT x y z).1.symm
  have h₃ : eval₃ T y z x = eval₃ T x y z := (hT y x z).2.symm.trans h₂
  have h₄ : eval₃ T z x y = eval₃ T x y z := (hT x z y).1.symm.trans h₁
  have h₅ : eval₃ T z y x = eval₃ T x y z := (hT z x y).2.symm.trans h₄
  dsimp only
  simp only [triAdd₀,triAdd₁,triAdd₂,h₁,h₂,h₃,h₄,h₅]
  ring

private theorem symmetric_eq_of_diag_dense {X : Type*} (j₀ : X → E) (hj : DenseRange j₀)
    (R T : CubicForm E) (hR : Symmetric E R) (hT : Symmetric E T)
    (h : ∀ a : X, eval₃ R (j₀ a) (j₀ a) (j₀ a) = eval₃ T (j₀ a) (j₀ a) (j₀ a)) :
    R = T := by
  have hd : (fun x : E => eval₃ R x x x) = fun x => eval₃ T x x x :=
    continuous_real_eq_of_same_dense_read j₀ hj
      (eval₃_cont R continuous_id continuous_id continuous_id)
      (eval₃_cont T continuous_id continuous_id continuous_id) h
  apply cubic_eq_of_all_values
  intro x y z
  have h₀ := cubic_true_polarization R hR x y z
  have h₁ := cubic_true_polarization T hT x y z
  dsimp only at h₀ h₁
  rw [congrFun hd (x+y+z), congrFun hd (x+y), congrFun hd (x+z),
    congrFun hd (y+z), congrFun hd x, congrFun hd y, congrFun hd z] at h₀
  linarith

end ThreeVariables

private def orderedTarget (s : TargetSetup) (C : ℝ) (h : NativePhysicalL4At s C) :
    CubicForm s.BanachSpace :=
  ofThree (nativeOrderedVal s C h)
    (fun _ _ _ _ => by
      simp only [nativeOrderedVal,nativeThirdTerm,map_add,inner_add_left]
      ring)
    (fun _ _ _ _ => by
      simp only [nativeOrderedVal,nativeThirdTerm,map_add,ContinuousLinearMap.add_apply,inner_add_right]
      ring)
    (fun _ _ _ _ => by
      simp only [nativeOrderedVal,nativeThirdTerm,map_add,inner_add_right]
      ring)
    (fun _ _ _ _ => by
      simp only [nativeOrderedVal,nativeThirdTerm,map_smul,real_inner_smul_left,smul_eq_mul]
      ring)
    (fun _ _ _ _ => by
      simp only [nativeOrderedVal,nativeThirdTerm,map_smul,ContinuousLinearMap.smul_apply,
        real_inner_smul_right,smul_eq_mul,RingHom.id_apply]
      ring)
    (fun _ _ _ _ => by
      simp only [nativeOrderedVal,nativeThirdTerm,map_smul,real_inner_smul_right,smul_eq_mul,
        RingHom.id_apply]
      ring)
    (by
      unfold nativeOrderedVal nativeThirdTerm
      fun_prop)

private theorem ordered_target_apply (s : TargetSetup) (C : ℝ) (h : NativePhysicalL4At s C)
    (x y z : s.BanachSpace) :
    orderedTarget s C h ![x,y,z] = nativeOrderedVal s C h x y z := rfl

theorem original_target_same_core_has_dense_native_j (s : TargetSetup) : DenseRange (j s) := by
  intro x
  refine closure_mono ?_ (embed_dense s x)
  rintro _ ⟨a,rfl⟩
  exact ⟨toCore s a,rfl⟩

private theorem finite_average_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f₀ f₁ f₂ f₃ f₄ f₅ : X → ℝ)
    (h₀ : Integrable f₀ μ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) :
    Integrable (fun p => (f₀ p + f₁ p + f₂ p + f₃ p + f₄ p + f₅ p) / 6) μ ∧
    (∫ p, (f₀ p + f₁ p + f₂ p + f₃ p + f₄ p + f₅ p) / 6 ∂μ) =
      ((∫ p, f₀ p ∂μ) + (∫ p, f₁ p ∂μ) + (∫ p, f₂ p ∂μ) +
       (∫ p, f₃ p ∂μ) + (∫ p, f₄ p ∂μ) + (∫ p, f₅ p ∂μ)) / 6 := by
  have h₀₁ := h₀.add h₁
  have h₀₂ := h₀₁.add h₂
  have h₀₃ := h₀₂.add h₃
  have h₀₄ := h₀₃.add h₄
  simp only [div_eq_mul_inv]
  constructor
  · exact (h₀₄.add h₅).mul_const _
  · rw [integral_mul_const]
    let I := fun f : X → ℝ => ∫ p, f p ∂μ
    have h01 : I (f₀+f₁) = I f₀ + I f₁ := integral_add h₀ h₁
    have h02 : I (f₀+f₁+f₂) = I f₀ + I f₁ + I f₂ :=
      (integral_add h₀₁ h₂).trans (congrArg (fun z => z+I f₂) h01)
    have h03 : I (f₀+f₁+f₂+f₃) = I f₀ + I f₁ + I f₂ + I f₃ :=
      (integral_add h₀₂ h₃).trans (congrArg (fun z => z+I f₃) h02)
    have h04 : I (f₀+f₁+f₂+f₃+f₄) = I f₀ + I f₁ + I f₂ + I f₃ + I f₄ :=
      (integral_add h₀₃ h₄).trans (congrArg (fun z => z+I f₄) h03)
    have h05 : I (f₀+f₁+f₂+f₃+f₄+f₅) = I f₀ + I f₁ + I f₂ + I f₃ + I f₄ + I f₅ :=
      (integral_add h₀₄ h₅).trans (congrArg (fun z => z+I f₅) h04)
    exact congrArg (fun z => z * (6 : ℝ)⁻¹) h05

private theorem symmetric_native_actual (s : TargetSetup) (C : ℝ) (h : NativePhysicalL4At s C)
    (a b c : TargetCore s) :
    Integrable (nativeSymmetricCubicTrace s a b c) (coneμ s) ∧
    sixfoldForm (orderedTarget s C h) ![j s a,j s b,j s c] =
      ∫ p, nativeSymmetricCubicTrace s a b c p ∂coneμ s := by
  have hpr (a₀ b₀ c₀ : TargetCore s) :=
    nativeOrderedVal_actual s C h a₀ b₀ c₀
  obtain ⟨hi,he⟩ := finite_average_integral (coneμ s)
    (nativeMixedCubicTrace s a b c) (nativeMixedCubicTrace s a c b)
    (nativeMixedCubicTrace s b a c) (nativeMixedCubicTrace s b c a)
    (nativeMixedCubicTrace s c a b) (nativeMixedCubicTrace s c b a)
    (hpr a b c).1 (hpr a c b).1 (hpr b a c).1 (hpr b c a).1 (hpr c a b).1 (hpr c b a).1
  refine ⟨hi,?_⟩
  rw [show (sixfoldForm (orderedTarget s C h)) ![j s a,j s b,j s c] =
      signedSixfoldAverage (eval₃ (orderedTarget s C h)) (j s a) (j s b) (j s c) from rfl]
  unfold nativeSymmetricCubicTrace signedSixfoldAverage
  rw [he]
  simp only [eval₃,ordered_target_apply, (hpr a b c).2, (hpr a c b).2, (hpr b a c).2,
    (hpr b c a).2, (hpr c a b).2,(hpr c b a).2]

private theorem nativeSymmetric_diag (s : TargetSetup) (a : TargetCore s) (p : M s) :
    nativeSymmetricCubicTrace s a a a p = coneCubicTrace s a p := by
  unfold nativeSymmetricCubicTrace signedSixfoldAverage
  dsimp only
  rw [nativeMixed_diag s a p]
  ring

private theorem exactRoundTransport (s : TargetSetup) (f : M s → ℝ)
    (h : Integrable f (coneμ s)) :
    Integrable (fun p => targetConeRatio s p * f p) (complementMeasure s.x.representative) ∧
    (∫ p, f p ∂coneμ s) =
      ∫ p, targetConeRatio s p * f p ∂complementMeasure s.x.representative := by
  simpa only [coneμ,targetConeRatio,smul_eq_mul] using
    patchedConeMeasure_integral_of_integrable s.x.representative s.degree_ne_zero (1 : Circle) f h

/-- The native ordered and polarized physical cubics, on the actual original
complete target Banach space. The one uniform original L4 premise is explicit. -/
theorem the_same_target_native_cubic_trace_extends_to_its_actual_banach_space :
    ExpectedOriginalWholeB2865 := by
  intro s C hC h
  let O := orderedTarget s C h
  let T := sixfoldForm O
  have hb (x y z : s.BanachSpace) : ‖O ![x,y,z]‖ ≤ 12*C ^ 2*‖x‖*‖y‖*‖z‖ :=
    nativeOrderedVal_bound s C hC h x y z
  have ho (a b c : TargetCore s) :
      Integrable (nativeMixedCubicTrace s a b c) (coneμ s) ∧
      O ![j s a,j s b,j s c] = ∫ p, nativeMixedCubicTrace s a b c p ∂coneμ s :=
    nativeOrderedVal_actual s C h a b c
  have ht (a b c : TargetCore s) :
      Integrable (nativeSymmetricCubicTrace s a b c) (coneμ s) ∧
      T ![j s a,j s b,j s c] = ∫ p, nativeSymmetricCubicTrace s a b c p ∂coneμ s :=
    symmetric_native_actual s C h a b c
  have hTd (a : TargetCore s) :
      T ![j s a,j s a,j s a] = ∫ p, coneCubicTrace s a p ∂coneμ s :=
    (ht a a a).2.trans (integral_congr_ae (Eventually.of_forall (nativeSymmetric_diag s a)))
  refine ⟨O,T,fun x y z => ⟨hb x y z,sixfoldForm_bound O (12*C ^ 2) hb x y z,rfl⟩,
    sixfoldForm_symmetric O,?_,?_,?_,?_⟩
  · intro a b c
    obtain ⟨ho₀,ho₁⟩ := ho a b c
    obtain ⟨ht₀,ht₁⟩ := ht a b c
    obtain ⟨ho₂,ho₃⟩ := exactRoundTransport s _ ho₀
    obtain ⟨ht₂,ht₃⟩ := exactRoundTransport s _ ht₀
    exact ⟨ho₀,ho₂,ho₁,ho₁.trans ho₃,ht₀,ht₂,ht₁,ht₁.trans ht₃⟩
  · intro a
    exact ⟨fun p => ⟨nativeMixed_diag s a p,nativeSymmetric_diag s a p⟩,hTd a⟩
  · intro R hR
    exact cubic_eq_of_mixed_dense (j s) (original_target_same_core_has_dense_native_j s)
      R O (fun a b c => (hR a b c).trans (ho a b c).2.symm)
  · intro R hR h₁
    exact symmetric_eq_of_diag_dense (j s) (original_target_same_core_has_dense_native_j s)
      R T hR (sixfoldForm_symmetric O) (fun a => (h₁ a).trans (hTd a).symm)

def IndependentOriginalWholeB2865 : Prop :=
  ∀ (s : TargetSetup) (C : ℝ), 0 ≤ C → NativePhysicalL4At s C →
    let U := s.BanachSpace
    let μ := patchedConeMeasure s.x.representative (s.degree : ℝ)
    let μround := complementMeasure s.x.representative
    let j := coreToBanach s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order
    ∃ (O T : CubicForm U),
      (∀ u v w : U,
        ‖O ![u,v,w]‖ ≤ 12 * C ^ 2 * ‖u‖ * ‖v‖ * ‖w‖ ∧
        ‖T ![u,v,w]‖ ≤ 12 * C ^ 2 * ‖u‖ * ‖v‖ * ‖w‖ ∧
        T ![u,v,w] = signedSixfoldAverage (fun x y z => O ![x,y,z]) u v w) ∧
      Symmetric U T ∧
      (∀ a b c : TargetCore s,
        Integrable (nativeMixedCubicTrace s a b c) μ ∧
        Integrable (fun p => targetConeRatio s p * nativeMixedCubicTrace s a b c p) μround ∧
        O ![j a,j b,j c] = (∫ p, nativeMixedCubicTrace s a b c p ∂μ) ∧
        O ![j a,j b,j c] = (∫ p, targetConeRatio s p * nativeMixedCubicTrace s a b c p ∂μround) ∧
        Integrable (nativeSymmetricCubicTrace s a b c) μ ∧
        Integrable (fun p => targetConeRatio s p * nativeSymmetricCubicTrace s a b c p) μround ∧
        T ![j a,j b,j c] = (∫ p, nativeSymmetricCubicTrace s a b c p ∂μ) ∧
        T ![j a,j b,j c] = (∫ p, targetConeRatio s p * nativeSymmetricCubicTrace s a b c p ∂μround)) ∧
      (∀ a : TargetCore s,
        (∀ p : Complement s.x.representative,
          nativeMixedCubicTrace s a a a p = coneCubicTrace s a p ∧
          nativeSymmetricCubicTrace s a a a p = coneCubicTrace s a p) ∧
        T ![j a,j a,j a] = (∫ p, coneCubicTrace s a p ∂μ)) ∧
      (∀ R : CubicForm U, (∀ a b c : TargetCore s,
        R ![j a,j b,j c] = (∫ p, nativeMixedCubicTrace s a b c p ∂μ)) → R = O) ∧
      (∀ R : CubicForm U, Symmetric U R → (∀ a : TargetCore s,
        R ![j a,j a,j a] = (∫ p, coneCubicTrace s a p ∂μ)) → R = T)

example : ExpectedOriginalWholeB2865 = IndependentOriginalWholeB2865 := rfl
example : IndependentOriginalWholeB2865 :=
  the_same_target_native_cubic_trace_extends_to_its_actual_banach_space

end KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic

open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic.the_same_target_native_cubic_trace_extends_to_its_actual_banach_space
  let rows : Array (String × Name × Nat × String) := #[
    (".zeroPoint_le",`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic,4,"B2860_same_zero_point_slot"),
    (".Z_actual",`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic,3,"B2860_same_native_L2_AE"),
    (".Z_norm",`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic,2,"B2860_same_native_L2_norm"),
    (".embed_dense",`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic,2,"B2860_same_original_dense_completion"),
    (".target_cone_value_continuous",`KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip,3,"B2859_same_real_cone_frame"),
    (".coeFn_holder",`Mathlib.MeasureTheory.Function.Holder,0,"actual_Holder_AE_representative"),
    (".norm_holder_apply_apply_le",`Mathlib.MeasureTheory.Function.Holder,0,"actual_Holder_4_4_2_norm"),
    (".patchedConeMeasure_integral_of_integrable",`KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeBochner,10,"original_exact_cone_to_ratio_weighted_round")]
  let seen ← IO.mkRef (#[root] : Array Name)
  let pending ← IO.mkRef (#[root] : Array Name)
  let used ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in List.range 768 do
    let st ← pending.get
    if st.isEmpty then break
    let nm := st.back!
    pending.set st.pop
    let some c := env.find? nm | throwError "B2865_NATIVE_WHOLE_ORIGINAL_ROOT_MISSING {nm}"
    let some v := c.value? (allowOpaque := true) | continue
    let visit : BaseIO Unit := v.forEach fun x => do
      if let .const d _ := x then
        if (env.getModuleIdxFor? d).isNone then
          let previous ← seen.get
          if !previous.contains d then
            seen.modify (·.push d)
            pending.modify (·.push d)
      if x.isApp then
        if let .const d _ := x.getAppFn then
          if rows.any (fun q => d.toString.endsWith q.1) then
            used.modify (·.push (d,nm,x.getAppNumArgs'))
    liftM visit
  unless (← pending.get).isEmpty do throwError "B2865_NATIVE_WHOLE_ROOT_CLOSURE_BUDGET"
  for (suffix,home,arity,label) in rows do
    let ys := (← used.get).filter fun y => y.1.toString.endsWith suffix &&
      (env.getModuleIdxFor? y.1).map (fun k => env.header.moduleNames[k]!) == some home
    let m := ys.foldl (fun v y => max v y.2.2) 0
    unless m > 0 && (arity == 0 || m == arity) do
      throwError "B2865_NATIVE_WHOLE_PARENT_MISSING {label} actual={m} expected={arity}"
    logInfo m!"B2865_NATIVE_WHOLE_ACTUAL_NATIVE_PARENT {label} argCount={m} through={(ys.filter (fun y => y.2.2 == m)).toList}"
  for n in #[root,`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic.IndependentOriginalWholeB2865] do
    let ax ← Lean.collectAxioms n
    unless ax.size == 3 && ax.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "B2865_NATIVE_WHOLE_RECURSIVE_AXIOMS {ax}"
    logInfo m!"B2865_NATIVE_WHOLE_ACTUAL_STD3 {n} {ax}"
