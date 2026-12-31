import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative

universe u

private theorem rotation_data
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P J : X →L[ℝ] X) :
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J;
    ContDiff ℝ ∞ R ∧ R 0 = ContinuousLinearMap.id ℝ X ∧
    ∀ s : ℝ, HasDerivAt (fun t : ℝ => R (t * s)) (s • ((2 : ℝ) • J)) 0 := by
  intro R
  have hangle : ContDiff ℝ ∞ (fun r : ℝ => 2 * r) :=
    contDiff_const.mul contDiff_id
  have hR : ContDiff ℝ ∞ R :=
    (contDiff_const.add ((hangle.cos.sub contDiff_const).smul contDiff_const)).add
      (hangle.sin.smul contDiff_const)
  refine ⟨hR, by simp [R], ?_⟩
  intro s
  have ht : HasDerivAt (fun t : ℝ => 2 * (t * s)) (2 * s) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const s).const_mul (2 : ℝ))
  have hP : HasDerivAt (fun t : ℝ => (Real.cos (2 * (t * s)) - 1) • P) 0 0 := by
    simpa using ((ht.cos.sub_const 1).smul_const P)
  have hJ : HasDerivAt (fun t : ℝ => Real.sin (2 * (t * s)) • J)
      (s • ((2 : ℝ) • J)) 0 := by
    simpa [smul_smul, mul_comm s (2 : ℝ)] using (ht.sin.smul_const J)
  have hI := hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ X)
  have hr := (hI.add hP).add hJ
  simp only [zero_add] at hr
  exact hr

private theorem projected_exponential
    {W X : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)) :
    let F := ContinuousLinearMap.fst ℝ X ℝ;
    let T := fun ξ : W => F.comp (NormedSpace.exp (H ξ));
    ContDiff ℝ ∞ T ∧ T 0 = F ∧
    ∀ ξ : W, HasDerivAt (fun t : ℝ => T (t • ξ)) (F.comp (H ξ)) 0 := by
  intro F T
  have he : ContDiff ℝ ∞
      (NormedSpace.exp : ((X × ℝ) →L[ℝ] (X × ℝ)) → ((X × ℝ) →L[ℝ] (X × ℝ))) := by
    apply contDiff_iff_contDiffAt.mpr
    intro S
    apply AnalyticAt.contDiffAt
    exact NormedSpace.exp_analytic S
  have hF : ContDiff ℝ ∞ (fun _ : W => F) := contDiff_const
  have hT : ContDiff ℝ ∞ T := hF.clm_comp (he.comp H.contDiff)
  have hzero : T 0 = F := by
    simp only [T, map_zero, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id]
  refine ⟨hT, hzero, ?_⟩
  intro ξ
  have hline : HasDerivAt (fun t : ℝ => NormedSpace.exp (H (t • ξ))) (H ξ) 0 := by
    simpa only [map_smul, zero_smul, NormedSpace.exp_zero, mul_one] using
      (hasDerivAt_exp_smul_const' (H ξ) (0 : ℝ))
  have hproj := (hasDerivAt_const (0 : ℝ) F).clm_comp hline
  simpa only [ContinuousLinearMap.zero_comp, zero_add] using hproj

private theorem extract_affine_blocks
    {W X : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X)
    (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ))
    (hH : ∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) :
    ∃ (E : W → X →L[ℝ] X) (b : W → X),
      ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ b ∧
      E 0 = ContinuousLinearMap.id ℝ X ∧ b 0 = 0 ∧
      (∀ ξ z, (NormedSpace.exp (H ξ) (z, 1)).1 = E ξ z + b ξ) ∧
      ∀ ξ : W, HasDerivAt (fun t : ℝ => E (t • ξ)) (B ξ) 0 ∧
        HasDerivAt (fun t : ℝ => b (t • ξ)) (-d ξ) 0 := by
  let F := ContinuousLinearMap.fst ℝ X ℝ
  let T := fun ξ : W => F.comp (NormedSpace.exp (H ξ))
  let ι := ContinuousLinearMap.inl ℝ X ℝ
  let e : X × ℝ := (0, 1)
  let E := fun ξ => (T ξ).comp ι
  let b := fun ξ => T ξ e
  have hdata : ContDiff ℝ ∞ T ∧ T 0 = F ∧
      ∀ ξ : W, HasDerivAt (fun t : ℝ => T (t • ξ)) (F.comp (H ξ)) 0 :=
    projected_exponential H
  obtain ⟨hT, hT₀, hdT⟩ := hdata
  have hE : ContDiff ℝ ∞ E := hT.clm_comp contDiff_const
  have hb : ContDiff ℝ ∞ b := hT.clm_apply contDiff_const
  have hE₀ : E 0 = ContinuousLinearMap.id ℝ X := by
    dsimp only [E]
    exact (congrArg (fun A : (X × ℝ) →L[ℝ] X => A.comp ι) hT₀)
  have hb₀ : b 0 = 0 := by
    exact congrArg (fun A : (X × ℝ) →L[ℝ] X => A e) hT₀
  refine ⟨E, b, hE, hb, hE₀, hb₀, ?_, ?_⟩
  · intro ξ z
    have hz : (z, (1 : ℝ)) = ι z + e := by
      apply Prod.ext <;> simp [ι, e]
    change T ξ (z, 1) = T ξ (ι z) + T ξ e
    rw [hz, map_add]
  · intro ξ
    have hlin : (F.comp (H ξ)).comp ι = B ξ := by
      apply ContinuousLinearMap.ext
      intro z
      simp [F, ι, hH]
    have hshift : (F.comp (H ξ)) e = -d ξ := by
      simp [F, e, hH]
    constructor
    · have h := (hdT ξ).clm_comp (hasDerivAt_const (0 : ℝ) ι)
      simpa only [ContinuousLinearMap.comp_zero, add_zero, hlin] using h
    · have h := (hdT ξ).clm_apply (hasDerivAt_const (0 : ℝ) e)
      simpa only [map_zero, add_zero, hshift] using h

theorem the_physical_affine_exponential_and_double_angle_have_one_orbit_derivative :
    ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let G := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let j := (2 : ℝ) • J;
    (∀ z, G 0 z = z) ∧ ContDiff ℝ ∞ (fun u : (W × ℝ) × X => G u.1 u.2) ∧
    ∃ (L : (W × ℝ) → X →L[ℝ] X) (v : (W × ℝ) → X),
      ContDiff ℝ ∞ L ∧ ContDiff ℝ ∞ v ∧
      L 0 = ContinuousLinearMap.id ℝ X ∧ v 0 = 0 ∧
      (∀ p z, G p z = L p z + v p) ∧
      ∀ p : W × ℝ,
        HasDerivAt (fun t : ℝ => L (t • p)) (B p.1 + p.2 • j) 0 ∧
        HasDerivAt (fun t : ℝ => v (t • p)) (-d p.1) 0 ∧
        ∀ x : X, HasDerivAt (fun t : ℝ => G (t • p) x)
          (B p.1 x - d p.1 + p.2 • j x) 0 := by
  intro W X _ _ _ _ _ d B P J H hH R a G j
  obtain ⟨E, b, hE, hb, hE₀, hb₀, ha, hlines⟩ :=
    extract_affine_blocks d B H hH
  have hrot : ContDiff ℝ ∞ R ∧ R 0 = ContinuousLinearMap.id ℝ X ∧
      ∀ s : ℝ, HasDerivAt (fun t : ℝ => R (t * s)) (s • j) 0 :=
    rotation_data P J
  obtain ⟨hR, hR₀, hdR⟩ := hrot
  let L := fun p : W × ℝ => (E p.1).comp (R p.2)
  let v := fun p : W × ℝ => b p.1
  have hL : ContDiff ℝ ∞ L :=
    (hE.comp contDiff_fst).clm_comp (hR.comp contDiff_snd)
  have hv : ContDiff ℝ ∞ v := hb.comp contDiff_fst
  have hL₀ : L 0 = ContinuousLinearMap.id ℝ X := by
    change (E 0).comp (R 0) = _
    rw [hE₀, hR₀, ContinuousLinearMap.id_comp]
  have hv₀ : v 0 = 0 := hb₀
  have hG : ∀ p z, G p z = L p z + v p := by
    intro p z
    exact ha p.1 (R p.2 z)
  have hG₀ : ∀ z, G 0 z = z := by
    intro z
    rw [hG, hL₀, hv₀, add_zero, ContinuousLinearMap.id_apply]
  have hsmooth : ContDiff ℝ ∞ (fun u : (W × ℝ) × X => G u.1 u.2) := by
    simp only [hG]
    exact ((hL.comp contDiff_fst).clm_apply contDiff_snd).add (hv.comp contDiff_fst)
  refine ⟨hG₀, hsmooth, L, v, hL, hv, hL₀, hv₀, hG, ?_⟩
  intro p
  obtain ⟨hEp, hbp⟩ := hlines p.1
  have hLp : HasDerivAt (fun t : ℝ => L (t • p)) (B p.1 + p.2 • j) 0 := by
    have h := hEp.clm_comp (hdR p.2)
    simp only [zero_mul, zero_smul, hR₀, hE₀, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp] at h
    exact h
  have hvp : HasDerivAt (fun t : ℝ => v (t • p)) (-d p.1) 0 := hbp
  refine ⟨hLp, hvp, ?_⟩
  intro x
  have hx := (hLp.clm_apply (hasDerivAt_const (0 : ℝ) x)).add hvp
  simp only [hG, sub_eq_add_neg]
  simp only [map_zero, add_zero, _root_.add_apply,
    _root_.smul_apply, add_right_comm (B p.1 x) (p.2 • j x)] at hx
  exact hx

private theorem checkedExpected :
  ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let G := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let j := (2 : ℝ) • J;
    (∀ z, G 0 z = z) ∧ ContDiff ℝ ∞ (fun u : (W × ℝ) × X => G u.1 u.2) ∧
    ∃ (L : (W × ℝ) → X →L[ℝ] X) (v : (W × ℝ) → X),
      ContDiff ℝ ∞ L ∧ ContDiff ℝ ∞ v ∧
      L 0 = ContinuousLinearMap.id ℝ X ∧ v 0 = 0 ∧
      (∀ p z, G p z = L p z + v p) ∧
      ∀ p : W × ℝ,
        HasDerivAt (fun t : ℝ => L (t • p)) (B p.1 + p.2 • j) 0 ∧
        HasDerivAt (fun t : ℝ => v (t • p)) (-d p.1) 0 ∧
        ∀ x : X, HasDerivAt (fun t : ℝ => G (t • p) x)
          (B p.1 x - d p.1 + p.2 • j x) 0 := the_physical_affine_exponential_and_double_angle_have_one_orbit_derivative.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative
