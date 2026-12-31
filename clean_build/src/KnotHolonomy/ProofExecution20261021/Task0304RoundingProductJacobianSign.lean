import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace KnotHolonomy.ProofExecution20261021.Task0304RoundingProductJacobianSign

/-- The actual real coordinate of rho, extended by zero only outside its open domain. -/
def actualRhoReal {T V : TopologicalSpace.Opens ℝ}
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞) (r : ℝ) : ℝ := by
  classical
  exact if hr : r ∈ T then (rho ⟨r, hr⟩ : ℝ) else 0

/-- Angle is coordinate zero and the real collar parameter is coordinate one. -/
def actualRhoProd {T V : TopologicalSpace.Opens ℝ}
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (actualRhoReal rho (x 1))

private theorem actualRhoReal_apply {T V : TopologicalSpace.Opens ℝ}
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞) (r : ℝ) (hr : r ∈ T) :
    actualRhoReal rho r = (rho ⟨r, hr⟩ : ℝ) := by
  exact dif_pos hr

private theorem actualRhoReal_contDiffAt {T V : TopologicalSpace.Opens ℝ}
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞) (r : ℝ) (hr : r ∈ T) :
    ContDiffAt ℝ ∞ (actualRhoReal rho) r := by
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun p : ↥T => (rho p : ℝ)) :=
    contMDiff_subtype_val.comp rho.contMDiff
  have heq : (fun p : ↥T => actualRhoReal rho (p : ℝ)) =
      (fun p : ↥T => (rho p : ℝ)) := by
    funext p
    exact dif_pos p.property
  have hat : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun p : ↥T => actualRhoReal rho (p : ℝ)) (⟨r, hr⟩ : ↥T) := by
    rw [heq]
    exact hs.contMDiffAt
  exact (contMDiffAt_subtype_iff.mp hat).contDiffAt

private theorem actualRhoReal_deriv_ne_zero {T V : TopologicalSpace.Opens ℝ}
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞) (r : ℝ) (hr : r ∈ T) :
    deriv (actualRhoReal rho) r ≠ 0 := by
  have hF : DifferentiableAt ℝ (actualRhoReal rho) r :=
    (actualRhoReal_contDiffAt rho r hr).differentiableAt (by simp)
  have hmem : actualRhoReal rho r ∈ V := by
    simpa only [actualRhoReal, dif_pos hr] using (rho ⟨r, hr⟩).property
  have hG : DifferentiableAt ℝ (actualRhoReal rho.symm) (actualRhoReal rho r) :=
    (actualRhoReal_contDiffAt rho.symm _ hmem).differentiableAt (by simp)
  have heq : (actualRhoReal rho.symm ∘ actualRhoReal rho) =ᶠ[𝓝 r] id := by
    filter_upwards [T.isOpen.mem_nhds hr] with s hs
    have hval : actualRhoReal rho s = (rho ⟨s, hs⟩ : ℝ) := dif_pos hs
    change actualRhoReal rho.symm (actualRhoReal rho s) = s
    rw [hval]
    simpa only [actualRhoReal, dif_pos (rho ⟨s, hs⟩).property] using
      congrArg Subtype.val (rho.symm_apply_apply (⟨s, hs⟩ : ↥T))
  have hchain := hG.hasDerivAt.comp r hF.hasDerivAt
  have hid : HasDerivAt id
      (deriv (actualRhoReal rho.symm) (actualRhoReal rho r) *
        deriv (actualRhoReal rho) r) r :=
    hchain.congr_of_eventuallyEq heq.symm
  have hmul := hid.unique (hasDerivAt_id r)
  intro hz
  rw [hz, mul_zero] at hmul
  exact zero_ne_one hmul

private theorem actualRhoProd_det {T V : TopologicalSpace.Opens ℝ}
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x 1 ∈ T) :
    LinearMap.det (fderiv ℝ (actualRhoProd rho) x).toLinearMap =
      deriv (actualRhoReal rho) (x 1) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  let d : ℝ := deriv (actualRhoReal rho) (x 1)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    p0.smulRight (EuclideanSpace.single 0 1) +
      (d • p1).smulRight (EuclideanSpace.single 1 1)
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 0) p0 x :=
    p0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 1) p1 x :=
    p1.hasFDerivAt
  have hreal : HasDerivAt (actualRhoReal rho) d (x 1) :=
    ((actualRhoReal_contDiffAt rho _ hx).differentiableAt (by simp)).hasDerivAt
  have hsecond : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) => actualRhoReal rho (y 1)) (d • p1) x := by
    have hc : HasFDerivAt
        ((actualRhoReal rho) ∘ (fun y : EuclideanSpace ℝ (Fin 2) => y 1))
        (d • p1) x :=
      HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) (𝕜' := ℝ)
        (h₂ := actualRhoReal rho) (h₂' := d)
        (f := fun y : EuclideanSpace ℝ (Fin 2) => y 1) (f' := p1) x hreal h1
    simpa only [Function.comp_def] using hc
  have heq : actualRhoProd rho =
      ((fun y : EuclideanSpace ℝ (Fin 2) => y 0 • EuclideanSpace.single 0 1) +
        (fun y : EuclideanSpace ℝ (Fin 2) =>
          actualRhoReal rho (y 1) • EuclideanSpace.single 1 1)) := by
    funext y
    ext i
    fin_cases i <;> simp [actualRhoProd, EuclideanSpace.single_apply]
  have hsum : HasFDerivAt
      ((fun y : EuclideanSpace ℝ (Fin 2) => y 0 • EuclideanSpace.single 0 1) +
        (fun y : EuclideanSpace ℝ (Fin 2) =>
          actualRhoReal rho (y 1) • EuclideanSpace.single 1 1)) D x :=
    (h0.smul_const (EuclideanSpace.single 0 1)).add
      (hsecond.smul_const (EuclideanSpace.single 1 1))
  have hprod : HasFDerivAt (actualRhoProd rho) D x := by
    rw [heq]
    exact hsum
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hrepr (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : b.repr v i = v i := by
    simp [b, OrthonormalBasis.coe_toBasis_repr_apply]
  have hb (i : Fin 2) : b i = EuclideanSpace.single i 1 :=
    EuclideanSpace.basisFun_apply (𝕜 := ℝ) (ι := Fin 2) i
  rw [hprod.fderiv, ← LinearMap.det_toMatrix b]
  simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, hrepr, hb]
  simp [D, p0, p1, d, PiLp.proj, PiLp.projₗ, EuclideanSpace.single_apply]

/-- The given zero-side order chooses the sign; no derivative or monotonicity is assumed. -/
theorem actual_rounding_product_jacobian_sign_from_existing_order
    (eta : ℝ) (heta : 0 < eta) (V : TopologicalSpace.Opens ℝ) :
    let T : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta) eta, isOpen_Ioo⟩
    ∀ (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞) (r0 sigma : ℝ),
      (sigma = 1 ∨ sigma = -1) →
      (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = r0 →
      (∀ s : ↥T, s.val ≤ 0 ↔ sigma * ((rho s : ℝ) - r0) ≤ 0) →
      (∀ s : ↥T, 0 ≤ s.val ↔ 0 ≤ sigma * ((rho s : ℝ) - r0)) →
      ∀ x : EuclideanSpace ℝ (Fin 2), x 1 ∈ T →
        0 < sigma * LinearMap.det (fderiv ℝ (actualRhoProd rho) x).toLinearMap := by
  dsimp only
  intro rho r0 sigma hsigma hzero hnonpos hnonneg x hx
  let T : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta) eta, isOpen_Ioo⟩
  have hz : (0 : ℝ) ∈ T := by constructor <;> linarith
  have hp : eta / 2 ∈ T := by constructor <;> linarith
  have hn : -eta / 2 ∈ T := by constructor <;> linarith
  have hval0 : actualRhoReal rho 0 = r0 := by
    rw [actualRhoReal_apply rho 0 hz]
    exact hzero
  have hcont : ContinuousOn (actualRhoReal rho) (Ioo (-eta) eta) := by
    intro r hr
    exact (actualRhoReal_contDiffAt rho r hr).continuousAt.continuousWithinAt
  have hinj : InjOn (actualRhoReal rho) (Ioo (-eta) eta) := by
    intro r hr s hs heq
    have hsub : rho ⟨r, hr⟩ = rho ⟨s, hs⟩ := Subtype.ext (by
      rw [actualRhoReal_apply rho r hr, actualRhoReal_apply rho s hs] at heq
      exact heq)
    exact congrArg Subtype.val (rho.injective hsub)
  have hmono := ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith : -eta < eta)
    hcont hinj
  have hne := actualRhoReal_deriv_ne_zero rho (x 1) hx
  have hsign : 0 < sigma * deriv (actualRhoReal rho) (x 1) := by
    rcases hsigma with rfl | rfl
    · rcases hmono with hinc | hdec
      · have hge : 0 ≤ deriv (actualRhoReal rho) (x 1) := by
          rw [← derivWithin_of_isOpen isOpen_Ioo hx]
          exact hinc.monotoneOn.derivWithin_nonneg
        simpa using (lt_of_le_of_ne hge (Ne.symm hne))
      · have hbad := hdec hn hz (by linarith : -eta / 2 < 0)
        have hle : actualRhoReal rho (-eta / 2) ≤ r0 := by
          have h := (hnonpos (⟨-eta / 2, hn⟩ : ↥T)).mp (by linarith)
          rw [actualRhoReal_apply rho (-eta / 2) hn]
          simpa only [one_mul, sub_nonpos] using h
        rw [hval0] at hbad
        exact False.elim (not_lt_of_ge hle hbad)
    · rcases hmono with hinc | hdec
      · have hbad := hinc hz hp (by linarith : 0 < eta / 2)
        have hle : actualRhoReal rho (eta / 2) ≤ r0 := by
          have h := (hnonneg (⟨eta / 2, hp⟩ : ↥T)).mp (by linarith)
          have hv : actualRhoReal rho (eta / 2) = (rho ⟨eta / 2, hp⟩ : ℝ) :=
            dif_pos hp
          rw [hv]
          linarith
        rw [hval0] at hbad
        exact False.elim (not_lt_of_ge hle hbad)
      · have hle : deriv (actualRhoReal rho) (x 1) ≤ 0 := by
          rw [← derivWithin_of_isOpen isOpen_Ioo hx]
          exact hdec.antitoneOn.derivWithin_nonpos
        have hlt : deriv (actualRhoReal rho) (x 1) < 0 := lt_of_le_of_ne hle hne
        simpa using neg_pos.mpr hlt
  rw [actualRhoProd_det rho x hx]
  exact hsign

end KnotHolonomy.ProofExecution20261021.Task0304RoundingProductJacobianSign
