import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombIntoWeakSobolevGraph
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevCoulombInjectivity

noncomputable section

open Set MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombCompactCoreHasItsActualP3GradientEstimate

abbrev E4 := S4StereographicMetric.E4

def coulombSymbol (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
     -ξ 1,  ξ 0, -ξ 3,  ξ 2;
     -ξ 2,  ξ 3,  ξ 0, -ξ 1;
     -ξ 3, -ξ 2,  ξ 1,  ξ 0]

def derivativeRead (f : E4 → ℝ) (k : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (S4StereographicMetric.basis k)

def gradientRow (J : Fin 4 → Fin 4 → E4 → ℝ) (a : Fin 4) (x : E4) : ℝ :=
  ∑ j : Fin 4, ∑ i : Fin 4, coulombSymbol (Pi.single j (1 : ℝ)) a i * J j i x

def ExpectedHomogeneousL4GraphUniqueness : Prop :=
  let μ : Measure E4 := volume
  ∀ (u : Fin 4 → Lp ℝ 4 μ) (J : Fin 4 → Fin 4 → Lp ℝ 2 μ),
    (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => J j i x * φ x) μ ∧
      Integrable (fun x : E4 => u i x * derivativeRead φ j x) μ ∧
      (∫ x : E4, J j i x * φ x ∂μ) = -(∫ x : E4, u i x * derivativeRead φ j x ∂μ)) →
    (∀ a : Fin 4,
      gradientRow (fun j i x => J j i x) a =ᵐ[μ] (0 : E4 → ℝ)) →
    u = 0 ∧ J = 0

def ExpectedSameCompactP3Estimate : Prop :=
  let μ : Measure E4 := volume
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ C : ℝ, 0 < C ∧
    ∀ a : Fin 4 → E4 → ℝ,
      (∀ i, ContDiff ℝ ∞ (a i)) → (∀ i, HasCompactSupport (a i)) →
      ∃ (F : Fin 4 → Lp ℝ 3 μ) (J : Fin 4 → Fin 4 → Lp ℝ 3 μ),
        (∀ k, (fun x : E4 => F k x) =ᵐ[μ]
          gradientRow (fun j i => derivativeRead (a i) j) k) ∧
        (∀ j i, (fun x : E4 => J j i x) =ᵐ[μ] derivativeRead (a i) j) ∧
        ‖J‖ ≤ C * ‖F‖

private abbrev volume4 : Measure E4 := volume
private abbrev Values (p : ℝ≥0∞) := Fin 4 → Lp ℝ p volume4
private abbrev Jets (p : ℝ≥0∞) := Fin 4 → Fin 4 → Lp ℝ p volume4

private abbrev fourDual : ℝ≥0∞ := ENNReal.ofReal (4 / 3 : ℝ)
private abbrev threeDual : ℝ≥0∞ := ENNReal.ofReal (3 / 2 : ℝ)
private abbrev twelveDual : ℝ≥0∞ := ENNReal.ofReal (12 / 11 : ℝ)

local instance twoAtLeastOne : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance fourAtLeastOne : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance twelveAtLeastOne : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem ofReal_atLeastOne {r : ℝ} (h : 1 ≤ r) :
    Fact (1 ≤ ENNReal.ofReal r) :=
  ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h⟩

local instance fourDualAtLeastOne : Fact (1 ≤ fourDual) := ofReal_atLeastOne (by norm_num)
local instance threeDualAtLeastOne : Fact (1 ≤ threeDual) := ofReal_atLeastOne (by norm_num)
local instance twelveDualAtLeastOne : Fact (1 ≤ twelveDual) := ofReal_atLeastOne (by norm_num)

private theorem holder_of_real {p q : ℝ} (hp : 1 < p) (hInv : p⁻¹ + q⁻¹ = 1) :
    ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
  (Real.holderConjugate_iff.mpr ⟨hp, hInv⟩).ennrealOfReal

local instance twoHolder : ENNReal.HolderConjugate 2 2 := by
  simpa only [ENNReal.ofReal_ofNat] using
    holder_of_real (p := 2) (q := 2) (by norm_num) (by norm_num)

local instance fourHolder : ENNReal.HolderConjugate 4 fourDual := by
  simpa only [ENNReal.ofReal_ofNat] using
    holder_of_real (p := 4) (q := 4 / 3) (by norm_num) (by norm_num)

local instance threeHolder : ENNReal.HolderConjugate 3 threeDual := by
  simpa only [ENNReal.ofReal_ofNat] using
    holder_of_real (p := 3) (q := 3 / 2) (by norm_num) (by norm_num)

local instance twelveHolder : ENNReal.HolderConjugate 12 twelveDual := by
  simpa only [ENNReal.ofReal_ofNat] using
    holder_of_real (p := 12) (q := 12 / 11) (by norm_num) (by norm_num)

private abbrev Graph (r : ℝ≥0∞) [Fact (1 ≤ r)] [ENNReal.HolderConjugate r fourDual] :=
  FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 2 2 r fourDual

private abbrev InjectiveRows (r : ℝ≥0∞) [Fact (1 ≤ r)] [ENNReal.HolderConjugate r fourDual] :
    Prop :=
  ∀ u v : Graph r,
    (∀ a : Fin 4,
      gradientRow (fun j i x => (WithLp.ofLp u.val).2 j i x) a =ᵐ[volume4]
        gradientRow (fun j i x => (WithLp.ofLp v.val).2 j i x) a) → u = v

private theorem transport_injectivity (r : ℝ≥0∞) [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate r fourDual] (he : ENNReal.ofReal (4 : ℝ) = r)
    (hinj : letI : Fact (1 ≤ ENNReal.ofReal (4 : ℝ)) := ⟨he.symm ▸ (Fact.out : 1 ≤ r)⟩
            letI : ENNReal.HolderConjugate (ENNReal.ofReal (4 : ℝ)) fourDual :=
              he.symm ▸ inferInstanceAs (ENNReal.HolderConjugate r fourDual)
            InjectiveRows (ENNReal.ofReal (4 : ℝ))) :
    InjectiveRows r := by
  subst r
  exact hinj

private theorem actual_graph_injective : InjectiveRows 4 := by
  have he : ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) := ENNReal.ofReal_ofNat 4
  let fourOfRealFact : Fact (1 ≤ ENNReal.ofReal (4 : ℝ)) := ⟨he.symm ▸ (Fact.out : 1 ≤ (4 : ℝ≥0∞))⟩
  let fourOfRealHolder : ENNReal.HolderConjugate (ENNReal.ofReal (4 : ℝ)) fourDual :=
    he.symm ▸ inferInstanceAs (ENNReal.HolderConjugate 4 fourDual)
  exact transport_injectivity 4 he
    (FourCoordinateWeakSobolevCoulombInjectivity.original_weak_sobolev_coulomb_green_and_injective
      2 2 4 fourDual (by norm_num)).2

private abbrev WeakJet (u : Values 4) (J : Jets 2) : Prop :=
  ∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x : E4 => J j i x * φ x) volume4 ∧
    Integrable (fun x : E4 => u i x * derivativeRead φ j x) volume4 ∧
    (∫ x : E4, J j i x * φ x ∂volume4) =
      -(∫ x : E4, u i x * derivativeRead φ j x ∂volume4)

private def weakGraph (u : Values 4) (J : Jets 2) (h : WeakJet u J) : Graph 4 :=
  ⟨WithLp.toLp 1 (u, J),
   (FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph_value
      2 2 4 fourDual (WithLp.toLp 1 (u, J))).mpr h⟩

theorem the_same_homogeneous_coulomb_l4_graph_has_only_its_zero :
    ExpectedHomogeneousL4GraphUniqueness := by
  intro u J hWeak hRows
  let w := weakGraph u J hWeak
  have hZeroRow (a : Fin 4) :
      gradientRow (fun j i x => (WithLp.ofLp (0 : Graph 4).val).2 j i x) a =ᵐ[volume4]
        (0 : E4 → ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 volume4] with x hx
    change (∑ j : Fin 4, ∑ i : Fin 4,
      coulombSymbol (Pi.single j 1) a i * (0 : Lp ℝ 2 volume4) x) = 0
    change (0 : Lp ℝ 2 volume4) x = 0 at hx
    simp only [hx, mul_zero, Finset.sum_const_zero]
  have hEq : w = 0 :=
    actual_graph_injective w 0 (fun a => (hRows a).trans (hZeroRow a).symm)
  have hPair : (u, J) = (0, 0) :=
    congrArg (fun q : Graph 4 => WithLp.ofLp q.val) hEq
  exact ⟨congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩

private theorem derivativeRead_smooth {f : E4 → ℝ} (h : ContDiff ℝ ∞ f) (j : Fin 4) :
    ContDiff ℝ ∞ (derivativeRead f j) :=
  (ContinuousLinearMap.apply ℝ ℝ (S4StereographicMetric.basis j)).contDiff.comp
    (h.fderiv_right (by simp))

private theorem derivativeRead_compact {f : E4 → ℝ} (h : HasCompactSupport f) (j : Fin 4) :
    HasCompactSupport (derivativeRead f j) :=
  h.fderiv_apply ℝ (S4StereographicMetric.basis j)

private theorem compact_mul_integrable {f g : E4 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun x => f x * g x) volume4 :=
  (hf.mul hg).integrable_of_hasCompactSupport hgc.mul_left

private theorem smooth_weak_identity {f φ : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (j : Fin 4) :
    Integrable (fun x => derivativeRead f j x * φ x) volume4 ∧
    Integrable (fun x => f x * derivativeRead φ j x) volume4 ∧
    (∫ x, derivativeRead f j x * φ x ∂volume4) =
      -(∫ x, f x * derivativeRead φ j x ∂volume4) := by
  have hL := compact_mul_integrable (derivativeRead_smooth hf j).continuous hφ.continuous hφc
  have hR := compact_mul_integrable hf.continuous (derivativeRead_smooth hφ j).continuous
    (derivativeRead_compact hφc j)
  have hParts :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hL hR
      (compact_mul_integrable hf.continuous hφ.continuous hφc)
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)
  exact ⟨hL, hR, neg_eq_iff_eq_neg.mp hParts.symm⟩

private theorem weakJet_of_readouts {a : Fin 4 → E4 → ℝ} {u : Values 4} {J : Jets 2}
    (hs : ∀ i, ContDiff ℝ ∞ (a i))
    (hu : ∀ i, (fun x => u i x) =ᵐ[volume4] a i)
    (hJ : ∀ j i, (fun x => J j i x) =ᵐ[volume4] derivativeRead (a i) j) :
    WeakJet u J := by
  intro i j φ hφ hφc
  have hLeft : (fun x => J j i x * φ x) =ᵐ[volume4] fun x => derivativeRead (a i) j x * φ x :=
    (hJ j i).mono fun x hx => congrArg (fun y : ℝ => y * φ x) hx
  have hRight : (fun x => u i x * derivativeRead φ j x) =ᵐ[volume4]
      fun x => a i x * derivativeRead φ j x :=
    (hu i).mono fun x hx => congrArg (fun y : ℝ => y * derivativeRead φ j x) hx
  obtain ⟨hIntL, hIntR, hEq⟩ := smooth_weak_identity (hs i) hφ hφc j
  exact ⟨hIntL.congr hLeft.symm, hIntR.congr hRight.symm,
    (integral_congr_ae hLeft).trans (hEq.trans (congrArg Neg.neg (integral_congr_ae hRight).symm))⟩

private theorem gradientRow_ae {J J' : Fin 4 → Fin 4 → E4 → ℝ}
    (h : ∀ j i, J j i =ᵐ[volume4] J' j i) (k : Fin 4) :
    gradientRow J k =ᵐ[volume4] gradientRow J' k := by
  have hAll : ∀ᵐ x ∂volume4, ∀ j i, J j i x = J' j i x :=
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (h j))
  filter_upwards [hAll] with x hx
  exact Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun i _ => congrArg (fun y : ℝ => coulombSymbol (Pi.single j 1) k i * y)
      (hx j i)))

theorem the_same_compact_coulomb_field_has_its_actual_p3_gradient_estimate :
    ExpectedSameCompactP3Estimate := by
  let threeAtLeastOne : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have supplier :=
    FourCoordinateCoulombIntoWeakSobolevGraph.original_common_coulomb_into_weak_sobolev_graph
      2 threeDual fourDual twelveDual
  obtain ⟨_C₂, _C₃, Q₂, _Q₃, G₂, G₃, _G₆, _hC₂, _hC₃, _hQ₂, _hQ₃, _hG₂, _hG₃, _hG₆,
    _hCoreQ, _hCoreG₂, _hCoreG₃, _hCoreG₆, hWeak₂, _hWeak₃, hCommonG₂₃, _hCommonG₂₆, _hCommonQ,
    _hGraphs⟩ := supplier
  refine ⟨‖G₃‖ + 1, add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one, ?_⟩
  intro a ha hca
  let g : Fin 4 → E4 → ℝ := gradientRow (fun j i => derivativeRead (a i) j)
  have hNormal := FourCoordinateCoulombDifferentialProducts.original_flat_coulomb_differential_normal_products a ha
  have hgs (k : Fin 4) : ContDiff ℝ ∞ (g k) := (hNormal.1 k).1
  have hgc (k : Fin 4) : HasCompactSupport (g k) := (hNormal.2.2 hca k).1
  have hgLp (p : ℝ≥0∞) (k : Fin 4) : MemLp (g k) p volume4 :=
    (hgs k).continuous.memLp_of_hasCompactSupport (hgc k)
  let F₂ : Values 2 := fun k => (hgLp 2 k).toLp (g k)
  let F₃ : Values 3 := fun k => (hgLp 3 k).toLp (g k)
  have hF₂ (k : Fin 4) : (fun x => F₂ k x) =ᵐ[volume4] g k :=
    (hgLp 2 k).coeFn_toLp
  have hF₃ (k : Fin 4) : (fun x => F₃ k x) =ᵐ[volume4] g k :=
    (hgLp 3 k).coeFn_toLp
  have haLp (i : Fin 4) : MemLp (a i) 4 volume4 :=
    (ha i).continuous.memLp_of_hasCompactSupport (hca i)
  have hDaLp (j i : Fin 4) : MemLp (derivativeRead (a i) j) 2 volume4 :=
    (derivativeRead_smooth (ha i) j).continuous.memLp_of_hasCompactSupport
      (derivativeRead_compact (hca i) j)
  let a₄ : Values 4 := fun i => (haLp i).toLp (a i)
  let J₂ : Jets 2 := fun j i => (hDaLp j i).toLp (derivativeRead (a i) j)
  have hReadA (i : Fin 4) : (fun x => a₄ i x) =ᵐ[volume4] a i :=
    (haLp i).coeFn_toLp
  have hReadJ (j i : Fin 4) :
      (fun x => J₂ j i x) =ᵐ[volume4] derivativeRead (a i) j :=
    (hDaLp j i).coeFn_toLp
  let w := weakGraph a₄ J₂ (weakJet_of_readouts ha hReadA hReadJ)
  let q := weakGraph (Q₂ F₂) (G₂ F₂) (hWeak₂ F₂).1
  have hGraph : w = q := by
    apply actual_graph_injective
    intro k
    change gradientRow (fun j i x => J₂ j i x) k =ᵐ[volume4]
      gradientRow (fun j i x => G₂ F₂ j i x) k
    exact (gradientRow_ae hReadJ k).trans
      (((hWeak₂ F₂).2 k).trans (hF₂ k)).symm
  have hJet : J₂ = G₂ F₂ :=
    congrArg (fun z : Graph 4 => (WithLp.ofLp z.val).2) hGraph
  have hReadG₃ (j i : Fin 4) :
      (fun x => G₃ F₃ j i x) =ᵐ[volume4] derivativeRead (a i) j := by
    have hAgreement : (fun x => G₂ F₂ j i x) =ᵐ[volume4] fun x => G₃ F₃ j i x :=
      hCommonG₂₃ g (hgLp 2) (hgLp 3) j i
    exact hAgreement.symm.trans (hJet ▸ hReadJ j i)
  refine ⟨F₃, G₃ F₃, hF₃, hReadG₃, ?_⟩
  exact (G₃.le_opNorm F₃).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg F₃))

#print axioms the_same_homogeneous_coulomb_l4_graph_has_only_its_zero
#print axioms the_same_compact_coulomb_field_has_its_actual_p3_gradient_estimate

end KnotHolonomy.ProofExecution20261113.OriginalCoulombCompactCoreHasItsActualP3GradientEstimate
