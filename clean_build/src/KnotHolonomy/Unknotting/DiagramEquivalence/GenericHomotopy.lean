import KnotHolonomy.Unknotting.DiagramEquivalence.FinitePerturbation
import KnotHolonomy.Unknotting.DiagramEquivalence.ParametricSard
import KnotHolonomy.Unknotting.CircleRegularity

/-!
# Generic finite-dimensional perturbations of actual smooth homotopies

The perturbation is `H(t,z) + t²(1-t)² • vectorEval a z`, so both endpoint
curves are fixed. All four test maps below are actual values or actual angular
derivatives. Parameter transversality is applied to those concrete maps.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.GenericHomotopy

open FinitePerturbation
abbrev Param := VectorCoeff
abbrev Homotopy := ℝ × Circle → Space
abbrev AngleConfig (n : ℕ) := ℝ × (Fin n → ℝ)

/-- Endpoint-vanishing scalar factor, nonzero at every interior time. -/
def beta (t : ℝ) : ℝ := t ^ 2 * (1 - t) ^ 2

@[simp] theorem beta_zero : beta 0 = 0 := by norm_num [beta]
@[simp] theorem beta_one : beta 1 = 0 := by norm_num [beta]

theorem beta_ne_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : beta t ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ (ne_of_gt ht.1))
    (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt ht.2)))

theorem beta_contDiff : ContDiff ℝ ∞ beta :=
  (contDiff_id.pow 2).mul ((contDiff_const.sub contDiff_id).pow 2)

/-- The actual endpoint-fixed spatial perturbation. -/
def perturb (H : Homotopy) (a : Param) (t : ℝ) (z : Circle) : Space :=
  H (t, z) + beta t • vectorEval a z

@[simp] theorem perturb_zero (H : Homotopy) (a : Param) (z : Circle) :
    perturb H a 0 z = H (0, z) := by simp [perturb]
@[simp] theorem perturb_one (H : Homotopy) (a : Param) (z : Circle) :
    perturb H a 1 z = H (1, z) := by simp [perturb]

/-- The base homotopy in actual angular coordinates. -/
def baseAngular (H : Homotopy) (x : ℝ × ℝ) : Space := H (x.1, Circle.exp x.2)

/-- The full parameterized angular family on ordinary finite-dimensional spaces. -/
def full (H : Homotopy) (w : Param × (ℝ × ℝ)) : Space :=
  perturb H w.1 w.2.1 (Circle.exp w.2.2)

variable {H : Homotopy}
variable (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)

theorem baseAngular_contDiff (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) : ContDiff ℝ ∞ (baseAngular H) := by
  have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (fun x : ℝ × ℝ => (x.1, Circle.exp x.2)) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.prodMk
      (contMDiff_circleExp.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff)
  exact (hH.comp hp).contDiff

theorem full_contDiff (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) : ContDiff ℝ ∞ (full H) := by
  have he : ContMDiff 𝓘(ℝ, Param × (ℝ × ℝ)) (𝓘(ℝ, Param).prod (𝓡 1)) ∞
      (fun w : Param × (ℝ × ℝ) => (w.1, Circle.exp w.2.2)) :=
    (ContinuousLinearMap.fst ℝ Param (ℝ × ℝ)).contMDiff.prodMk
      (contMDiff_circleExp.comp
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ Param (ℝ × ℝ))).contMDiff))
  have hev : ContDiff ℝ ∞
      (fun w : Param × (ℝ × ℝ) => vectorEval w.1 (Circle.exp w.2.2)) :=
    (vectorEval_contMDiff.comp he).contDiff
  exact ((baseAngular_contDiff hH).comp contDiff_snd).add
    ((beta_contDiff.comp contDiff_snd.fst).smul hev)

/-- The actual angular derivative of the base family. -/
def baseVelocity (H : Homotopy) (x : ℝ × ℝ) : Space :=
  fderiv ℝ (baseAngular H) x (0, 1)

/-- The actual angular derivative of the full perturbed family. -/
def velocity (H : Homotopy) (w : Param × (ℝ × ℝ)) : Space :=
  fderiv ℝ (full H) w (0, (0, 1))

theorem velocity_contDiff (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) : ContDiff ℝ ∞ (velocity H) :=
  ((full_contDiff hH).fderiv_right (by simp)).clm_apply contDiff_const

theorem hasDerivAt_angular (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) (t θ : ℝ) :
    HasDerivAt (fun s : ℝ => perturb H a t (Circle.exp s))
      (velocity H (a, (t, θ))) θ := by
  have hp : HasDerivAt (fun s : ℝ => (a, (t, s))) (0, (0, 1)) θ :=
    (hasDerivAt_const θ a).prodMk ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
  exact ((full_contDiff hH).differentiable (by simp) (a, (t, θ))).hasFDerivAt.comp_hasDerivAt θ hp

private theorem eval_exp_hasDerivAt (a : Param) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => vectorEval a (Circle.exp s))
      (vectorAngularDerivativeCLM (Circle.exp θ) a) θ := by
  have hlocal : HasDerivAt
      (fun s : ℝ => vectorEval a (Circle.exp θ * Circle.exp s))
      (vectorAngularDerivativeCLM (Circle.exp θ) a) (θ - θ) := by
    simpa using hasDerivAt_vectorEval_angular a (Circle.exp θ)
  have hi : HasDerivAt (fun s : ℝ => s - θ) 1 θ := by
    simpa using (hasDerivAt_id θ).sub_const θ
  have h := hlocal.scomp (h := fun s : ℝ => s - θ) θ hi
  convert! h using 1
  · funext s
    dsimp only [Function.comp_def]
    rw [← Circle.exp_add]
    congr 2
    ring
  · simp

/-- Actual angular differentiation gives the stated coefficient-affine formula. -/
theorem velocity_eq (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) (x : ℝ × ℝ) :
    velocity H (a, x) = baseVelocity H x +
      beta x.1 • vectorAngularDerivativeCLM (Circle.exp x.2) a := by
  have hb : HasDerivAt (fun s : ℝ => H (x.1, Circle.exp s))
      (baseVelocity H x) x.2 :=
    by simpa only [Function.comp_def, baseAngular, baseVelocity, id_eq] using!
      ((baseAngular_contDiff hH).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.2
        ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))
  exact (hasDerivAt_angular hH a x.1 x.2).unique
    (hb.add ((eval_exp_hasDerivAt a x.2).const_smul (beta x.1)))

/-- Sample the actual family at one angle in a finite angle configuration. -/
def sample {n : ℕ} (H : Homotopy) (i : Fin n) (w : Param × AngleConfig n) : Space :=
  perturb H w.1 w.2.1 (Circle.exp (w.2.2 i))

theorem sample_contDiff (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (sample H i) :=
  (full_contDiff hH).comp
    (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
      ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_snd.snd)))

def pair (H : Homotopy) (w : Param × AngleConfig 2) : Space :=
  sample H 0 w - sample H 1 w

def triple (H : Homotopy) (w : Param × AngleConfig 3) : Space × Space :=
  (sample H 0 w - sample H 1 w, sample H 0 w - sample H 2 w)

def twoPairs (H : Homotopy) (w : Param × AngleConfig 4) : Space × Space :=
  (sample H 0 w - sample H 1 w, sample H 2 w - sample H 3 w)

theorem pair_contDiff (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) : ContDiff ℝ ∞ (pair H) :=
  (sample_contDiff hH 0).sub (sample_contDiff hH 1)

theorem triple_contDiff (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) : ContDiff ℝ ∞ (triple H) :=
  ((sample_contDiff hH 0).sub (sample_contDiff hH 1)).prodMk
    ((sample_contDiff hH 0).sub (sample_contDiff hH 2))

theorem twoPairs_contDiff (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) : ContDiff ℝ ∞ (twoPairs H) :=
  ((sample_contDiff hH 0).sub (sample_contDiff hH 1)).prodMk
    ((sample_contDiff hH 2).sub (sample_contDiff hH 3))

/-- Interior configurations of genuinely distinct circle points, not merely distinct angles. -/
def domain (n : ℕ) : Set (AngleConfig n) :=
  {x | x.1 ∈ Ioo (0 : ℝ) 1 ∧ Function.Injective (fun i => Circle.exp (x.2 i))}

def velocityDomain : Set (ℝ × ℝ) := {x | x.1 ∈ Ioo (0 : ℝ) 1}

private theorem affine_parameter_surjective
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Param × X → Y) (x : X) (b : Y) (r : ℝ) (L : Param →L[ℝ] Y)
    (hform : ∀ a, F (a, x) = b + r • L a)
    (hr : r ≠ 0) (hL : Function.Surjective L) (a : Param) :
    Function.Surjective (fderiv ℝ (fun q => F (q, x)) a) := by
  have he : (fun q => F (q, x)) = (fun q => b + r • L q) := funext hform
  have hd : HasFDerivAt (fun q : Param => b + r • L q) (r • L) a := by
    simpa only [Pi.add_apply, Pi.smul_apply, zero_add] using!
      (hasFDerivAt_const b a).add (L.hasFDerivAt.const_smul r)
  rw [he, hd.fderiv]
  intro y
  obtain ⟨q, hq⟩ := hL (r⁻¹ • y)
  refine ⟨q, ?_⟩
  simp [hq, smul_smul, hr]

theorem velocity_parameter_surjective (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) (x : ℝ × ℝ)
    (hx : x ∈ velocityDomain) :
    Function.Surjective (fderiv ℝ (fun q => velocity H (q, x)) a) :=
  affine_parameter_surjective _ x (baseVelocity H x) (beta x.1)
    (vectorAngularDerivativeCLM (Circle.exp x.2))
    (fun q => velocity_eq hH q x) (beta_ne_zero hx)
    (vectorAngularDerivativeCLM_surjective _) a

theorem pair_parameter_surjective (a : Param) (x : AngleConfig 2)
    (hx : x ∈ domain 2) :
    Function.Surjective (fderiv ℝ (fun q => pair H (q, x)) a) := by
  have hne : Circle.exp (x.2 0) ≠ Circle.exp (x.2 1) := by
    intro he
    have h := hx.2 he
    norm_num at h
  apply affine_parameter_surjective _ x
    (H (x.1, Circle.exp (x.2 0)) - H (x.1, Circle.exp (x.2 1))) (beta x.1)
    (vectorPairDifferenceCLM (Circle.exp (x.2 0)) (Circle.exp (x.2 1)))
    _ (beta_ne_zero hx.1) (vectorPairDifferenceCLM_surjective hne) a
  intro q
  simp only [pair, sample, perturb, vectorPairDifferenceCLM,
    sub_apply, vectorEvalCLM_apply, smul_sub]
  abel

theorem triple_parameter_surjective (a : Param) (x : AngleConfig 3)
    (hx : x ∈ domain 3) :
    Function.Surjective (fderiv ℝ (fun q => triple H (q, x)) a) := by
  apply affine_parameter_surjective _ x
    (H (x.1, Circle.exp (x.2 0)) - H (x.1, Circle.exp (x.2 1)),
      H (x.1, Circle.exp (x.2 0)) - H (x.1, Circle.exp (x.2 2))) (beta x.1)
    (tripleDifferenceCLM (fun i => Circle.exp (x.2 i)))
    _ (beta_ne_zero hx.1) (tripleDifferenceCLM_surjective _ hx.2) a
  intro q
  apply Prod.ext <;>
    simp only [triple, sample, perturb, tripleDifferenceCLM,
      ContinuousLinearMap.prod_apply, sub_apply,
      vectorEvalCLM_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_sub] <;> abel

theorem twoPairs_parameter_surjective (a : Param) (x : AngleConfig 4)
    (hx : x ∈ domain 4) :
    Function.Surjective (fderiv ℝ (fun q => twoPairs H (q, x)) a) := by
  apply affine_parameter_surjective _ x
    (H (x.1, Circle.exp (x.2 0)) - H (x.1, Circle.exp (x.2 1)),
      H (x.1, Circle.exp (x.2 2)) - H (x.1, Circle.exp (x.2 3))) (beta x.1)
    (doublePairDifferenceCLM (fun i => Circle.exp (x.2 i)))
    _ (beta_ne_zero hx.1) (doublePairDifferenceCLM_surjective _ hx.2) a
  intro q
  apply Prod.ext <;>
    simp only [twoPairs, sample, perturb, doublePairDifferenceCLM,
      ContinuousLinearMap.prod_apply, sub_apply,
      vectorEvalCLM_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_sub] <;> abel

/-- Parameters whose actual slice has a critical zero on the chosen domain. -/
def badParameters {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : Param × X → Y) (U : Set X) : Set Param :=
  Prod.fst '' {w : Param × X | w.2 ∈ U ∧ F w = 0 ∧
    ¬ Function.Surjective (fderiv ℝ (fun x => F (w.1, x)) w.2)}

private theorem badParameters_null {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (F : Param × X → Y) (U : Set X) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ a x, x ∈ U → Function.Surjective (fderiv ℝ (fun q => F (q, x)) a)) :
    (addHaar : Measure Param) (badParameters F U) = 0 := by
  apply addHaar_bad_parameters_eq_zero (ν := (addHaar : Measure Param)) hF
  intro w hwU hw0
  have hp' := hp w.1 w.2 hwU
  have hd := (hF.differentiable (by simp) w).hasFDerivAt.comp w.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) w.1 w.2)
  dsimp only [Function.comp_def] at hd
  rw [hd.fderiv] at hp'
  intro y
  obtain ⟨a, ha⟩ := hp' y
  exact ⟨(a, 0), ha⟩

/-- The union of the four concrete exceptional parameter sets. -/
def badUnion (H : Homotopy) : Set Param :=
  badParameters (velocity H) velocityDomain ∪
    (badParameters (pair H) (domain 2) ∪
      (badParameters (triple H) (domain 3) ∪ badParameters (twoPairs H) (domain 4)))

/-- All four exceptional sets are null simultaneously; density is not combined by intersection. -/
theorem badUnion_null (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) : (addHaar : Measure Param) (badUnion H) = 0 := by
  apply measure_union_null
  · exact badParameters_null _ _ (velocity_contDiff hH)
      (velocity_parameter_surjective hH)
  · apply measure_union_null
    · exact badParameters_null _ _ (pair_contDiff hH) (pair_parameter_surjective (H := H))
    · apply measure_union_null
      · exact badParameters_null _ _ (triple_contDiff hH) (triple_parameter_surjective (H := H))
      · exact badParameters_null _ _ (twoPairs_contDiff hH) (twoPairs_parameter_surjective (H := H))

private theorem not_surjective_of_finrank_lt {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (h : Module.finrank ℝ X < Module.finrank ℝ Y) (L : X →L[ℝ] Y) :
    ¬ Function.Surjective L := by
  intro hL
  exact (not_le_of_gt h) (LinearMap.finrank_le_finrank_of_surjective (f := L.toLinearMap) hL)

/-- Good coefficients satisfy four actual geometric tests at every interior angle configuration. -/
def GoodAngles (H : Homotopy) (a : Param) : Prop :=
  (∀ x ∈ velocityDomain, velocity H (a, x) ≠ 0) ∧
  (∀ x ∈ domain 2, pair H (a, x) = 0 →
    Function.Surjective (fderiv ℝ (fun y => pair H (a, y)) x)) ∧
  (∀ x ∈ domain 3, triple H (a, x) ≠ 0) ∧
  (∀ x ∈ domain 4, twoPairs H (a, x) ≠ 0)

/-- Dimension inequalities eliminate critical-zero-free velocity, triple and two-pair zeros. -/
theorem goodAngles_of_not_badUnion {a : Param} (ha : a ∉ badUnion H) : GoodAngles H a := by
  have hv : a ∉ badParameters (velocity H) velocityDomain := fun h => ha (Or.inl h)
  have hp : a ∉ badParameters (pair H) (domain 2) := fun h => ha (Or.inr (Or.inl h))
  have ht : a ∉ badParameters (triple H) (domain 3) :=
    fun h => ha (Or.inr (Or.inr (Or.inl h)))
  have hd : a ∉ badParameters (twoPairs H) (domain 4) :=
    fun h => ha (Or.inr (Or.inr (Or.inr h)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hz
    apply hv
    refine ⟨(a, x), ⟨hx, hz, ?_⟩, rfl⟩
    exact not_surjective_of_finrank_lt (by norm_num [Space, Module.finrank_prod]) _
  · intro x hx hz
    by_contra hc
    exact hp ⟨(a, x), ⟨hx, hz, hc⟩, rfl⟩
  · intro x hx hz
    apply ht
    refine ⟨(a, x), ⟨hx, hz, ?_⟩, rfl⟩
    exact not_surjective_of_finrank_lt
      (by norm_num [Space, AngleConfig, Module.finrank_prod]) _
  · intro x hx hz
    apply hd
    refine ⟨(a, x), ⟨hx, hz, ?_⟩, rfl⟩
    exact not_surjective_of_finrank_lt
      (by norm_num [Space, AngleConfig, Module.finrank_prod]) _

/-- Arbitrarily close coefficient perturbations satisfy all four interior conditions. -/
theorem dense_goodAngles (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) : Dense {a : Param | GoodAngles H a} := by
  have hd : Dense (badUnion H)ᶜ :=
    interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null (badUnion_null hH))
  exact hd.mono (fun a ha => goodAngles_of_not_badUnion ha)

/-- Every actual jointly smooth homotopy admits endpoint-fixed good angular perturbations. -/
theorem exists_goodAngles (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) : ∃ a : Param, GoodAngles H a := (dense_goodAngles hH).nonempty

/-- Each actual perturbed circle slice is smooth. -/
theorem perturb_slice_contMDiff (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) (t : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t) := by
  have hh : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z : Circle => H (t, z)) :=
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  apply contMDiff_pi_space.mpr
  intro i
  exact ((contMDiff_pi_space.mp hh) i).add
    (contMDiff_const.mul (eval_slice_contMDiff (a i)))

/-- Every interior slice of a good perturbation is a genuine differential immersion. -/
theorem goodAngles_regular (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) {a : Param} (ha : GoodAngles H a) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (perturb H a t) z := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  exact circle_isDiffImmersionAt_of_angular_hasDerivAt
    (perturb_slice_contMDiff hH a t) (hasDerivAt_angular hH a t θ) (ha.1 (t, θ) ht)

/-- Time and the two independent branch-angle directions in the three-dimensional event domain. -/
def coordinateFrame : Fin 3 → AngleConfig 2 :=
  ![(1, 0), (0, ![1, 0]), (0, ![0, 1])]

private theorem coordinateFrame_linearIndependent : LinearIndependent ℝ coordinateFrame := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrArg (fun x : AngleConfig 2 => x.1) hg
  have h1 := congrArg (fun x : AngleConfig 2 => x.2 0) hg
  have h2 := congrArg (fun x : AngleConfig 2 => x.2 1) hg
  simp [coordinateFrame, Fin.sum_univ_succ] at h0 h1 h2
  fin_cases i <;> assumption

/-- The actual pair-map differential's time, first-branch, and negative-second-branch columns. -/
def pairFrame (H : Homotopy) (a : Param) (x : AngleConfig 2) : Fin 3 → Space :=
  fun i => fderiv ℝ (fun y => pair H (a, y)) x (coordinateFrame i)

/-- Pair transversality is the independence of the actual time/branch frame. -/
theorem goodAngles_pairFrame_independent {a : Param} (ha : GoodAngles H a)
    {x : AngleConfig 2} (hx : x ∈ domain 2) (hz : pair H (a, x) = 0) :
    LinearIndependent ℝ (pairFrame H a x) := by
  let L := fderiv ℝ (fun y => pair H (a, y)) x
  have hs : Function.Surjective L := ha.2.1 x hx hz
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by norm_num [AngleConfig, Space, Module.finrank_prod])
      (f := L.toLinearMap)).mpr hs
  exact coordinateFrame_linearIndependent.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hi)

/-- The time column is the actual relative time velocity of the two branches. -/
theorem hasDerivAt_pair_time
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (x : AngleConfig 2) :
    HasDerivAt (fun s : ℝ => perturb H a s (Circle.exp (x.2 0)) -
      perturb H a s (Circle.exp (x.2 1))) (pairFrame H a x 0) x.1 := by
  have hs : ContDiff ℝ ∞ (fun y : AngleConfig 2 => pair H (a, y)) :=
    (pair_contDiff hH).comp (contDiff_const.prodMk contDiff_id)
  have hp : HasDerivAt (fun s : ℝ => (s, x.2)) (1, 0) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  simpa only [Function.comp_def, pair, sample, pairFrame, coordinateFrame,
    Matrix.cons_val_zero] using! (hs.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.1 hp

/-- The first angle column is the actual first-branch angular velocity. -/
theorem pairFrame_first_branch
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (x : AngleConfig 2) :
    pairFrame H a x 1 = velocity H (a, (x.1, x.2 0)) := by
  have hs : ContDiff ℝ ∞ (fun y : AngleConfig 2 => pair H (a, y)) :=
    (pair_contDiff hH).comp (contDiff_const.prodMk contDiff_id)
  have hx : (x.1, ![x.2 0, x.2 1]) = x := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  have hv : HasDerivAt (fun s : ℝ => (![s, x.2 1] : Fin 2 → ℝ)) ![1, 0] (x.2 0) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id _
    · exact hasDerivAt_const _ _
  have hp := (hasDerivAt_const (x.2 0) x.1).prodMk hv
  have hd := (hs.differentiable (by simp) (x.1, ![x.2 0, x.2 1])).hasFDerivAt.comp_hasDerivAt
    (x.2 0) hp
  rw [hx] at hd
  have hd' : HasDerivAt
      (fun s : ℝ => perturb H a x.1 (Circle.exp s) - perturb H a x.1 (Circle.exp (x.2 1)))
      (pairFrame H a x 1) (x.2 0) := by
    simpa only [Function.comp_def, pair, sample, pairFrame, coordinateFrame,
      Matrix.cons_val_zero, Matrix.cons_val_one] using! hd
  exact hd'.unique ((hasDerivAt_angular hH a x.1 (x.2 0)).sub_const _)

/-- The second angle column is the negative of the actual second-branch angular velocity. -/
theorem pairFrame_second_branch
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (x : AngleConfig 2) :
    pairFrame H a x 2 = -velocity H (a, (x.1, x.2 1)) := by
  have hs : ContDiff ℝ ∞ (fun y : AngleConfig 2 => pair H (a, y)) :=
    (pair_contDiff hH).comp (contDiff_const.prodMk contDiff_id)
  have hx : (x.1, ![x.2 0, x.2 1]) = x := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  have hv : HasDerivAt (fun s : ℝ => (![x.2 0, s] : Fin 2 → ℝ)) ![0, 1] (x.2 1) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id _
  have hp := (hasDerivAt_const (x.2 1) x.1).prodMk hv
  have hd := (hs.differentiable (by simp) (x.1, ![x.2 0, x.2 1])).hasFDerivAt.comp_hasDerivAt
    (x.2 1) hp
  rw [hx] at hd
  have hd' : HasDerivAt
      (fun s : ℝ => perturb H a x.1 (Circle.exp (x.2 0)) - perturb H a x.1 (Circle.exp s))
      (pairFrame H a x 2) (x.2 1) := by
    simpa only [Function.comp_def, pair, sample, pairFrame, coordinateFrame,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using! hd
  have hc := (hasDerivAt_const (x.2 1) (perturb H a x.1 (Circle.exp (x.2 0)))).sub
    (hasDerivAt_angular hH a x.1 (x.2 1))
  exact hd'.unique (by simpa only [Pi.sub_apply, zero_sub] using! hc)

/-- Three genuinely distinct source points never coincide at an interior time. -/
theorem goodAngles_noTriple {a : Param} (ha : GoodAngles H a) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (z : Fin 3 → Circle) (hz : Function.Injective z) :
    ¬ (perturb H a t (z 0) = perturb H a t (z 1) ∧
      perturb H a t (z 0) = perturb H a t (z 2)) := by
  classical
  choose θ hθ using fun i => Circle.exp_surjective (z i)
  have hi : Function.Injective (fun i => Circle.exp (θ i)) := by
    simpa only [hθ] using hz
  intro h
  apply ha.2.2.1 (t, θ) ⟨ht, hi⟩
  apply Prod.ext
  · dsimp only [triple, sample]
    rw [hθ 0, hθ 1]
    exact sub_eq_zero.mpr h.1
  · dsimp only [triple, sample]
    rw [hθ 0, hθ 2]
    exact sub_eq_zero.mpr h.2

/-- Two disjoint pairs of genuinely distinct source points never collide simultaneously. -/
theorem goodAngles_noTwoPairs {a : Param} (ha : GoodAngles H a) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (z : Fin 4 → Circle) (hz : Function.Injective z) :
    ¬ (perturb H a t (z 0) = perturb H a t (z 1) ∧
      perturb H a t (z 2) = perturb H a t (z 3)) := by
  classical
  choose θ hθ using fun i => Circle.exp_surjective (z i)
  have hi : Function.Injective (fun i => Circle.exp (θ i)) := by
    simpa only [hθ] using hz
  intro h
  apply ha.2.2.2 (t, θ) ⟨ht, hi⟩
  apply Prod.ext
  · dsimp only [twoPairs, sample]
    rw [hθ 0, hθ 1]
    exact sub_eq_zero.mpr h.1
  · dsimp only [twoPairs, sample]
    rw [hθ 2, hθ 3]
    exact sub_eq_zero.mpr h.2
end KnotHolonomy.Unknotting.DiagramEquivalence.GenericHomotopy




