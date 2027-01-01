import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Atlas
import KnotHolonomy.ContractRevision20261125.P003.BoundaryFullCore

/-!
Actual retained-chart 0+1 coefficients for the I01 boundary specialization.
The covector is pulled back through the genuine inverse-chart derivative.
Every overlap equation includes that derivative and every family is extended
by zero only outside the corresponding open chart target.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Regular
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open GaugeGeometry SingularAnalysis SU2HilbertTrace FixedCone
open BoundaryI01Atlas

abbrev Fiber := HilbertSU2 × (E3 →L[ℝ] HilbertSU2)

def regularScalar {K : Representative} {n ell : ℕ} (u : BoundaryFullCore.Core K n ell)
    (p : Complement K) (x : E3) : HilbertSU2 :=
  (BoundaryFullCore.regular (K := K) (n := n) (ell := ell) u).1 ((regularChart K p).symm x)

def regularCovector {K : Representative} {n ell : ℕ} (u : BoundaryFullCore.Core K n ell)
    (p : Complement K) (x : E3) : E3 →L[ℝ] HilbertSU2 :=
  ((BoundaryFullCore.regular (K := K) (n := n) (ell := ell) u).2 ((regularChart K p).symm x)).comp
    ((mfderiv 𝓘(ℝ,E3) (𝓡 3) (regularChart K p).symm x).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)

def regularCoefficients {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (p : Complement K) (x : E3) : Fiber :=
  (regularScalar (K := K) (n := n) (ell := ell) u p x, regularCovector (K := K) (n := n) (ell := ell) u p x)

theorem regularScalar_contDiffOn {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (p : Complement K) :
    ContDiffOn ℝ ∞ (regularScalar (K := K) (n := n) (ell := ell) u p) (regularChart K p).target := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ (BoundaryFullCore.regular (K := K) (n := n) (ell := ell) u).1 :=
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp
      (BoundaryFullCore.regular (K := K) (n := n) (ell := ell) u).1.contMDiff
  exact (hs.comp_contMDiffOn (regularChartPartial K p).contMDiffOn_invFun).contDiffOn

theorem regularCovector_eval_contMDiffOn {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (p : Complement K) (w : E3) :
    ContMDiffOn 𝓘(ℝ,E3) 𝓘(ℝ,HilbertSU2) ∞
      (fun x => regularCovector (K := K) (n := n) (ell := ell) u p x w) (regularChart K p).target := by
  have he : ContMDiff (𝓡 3).tangent 𝓘(ℝ,HilbertSU2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        (BoundaryFullCore.regular (K := K) (n := n) (ell := ell) u).2 z.proj z.2) := by
    intro z
    exact (Bundle.contMDiffAt_totalSpace.mp
      (nativeSmoothOneForm_evaluation_contMDiff (BoundaryFullCore.regular (K := K) (n := n) (ell := ell) u).2 z)).2
  have hi : ContMDiffOn 𝓘(ℝ,E3) (𝓡 3) ∞
      (regularChart K p).symm (regularChart K p).target :=
    (regularChartPartial K p).contMDiffOn_invFun
  have ht := hi.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (regularChart K p).open_target.uniqueMDiffOn
  have hw : ContMDiff 𝓘(ℝ,E3) 𝓘(ℝ,E3).tangent ∞
      (fun x : E3 => (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ :
        TangentBundle 𝓘(ℝ,E3) E3)) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    change ContDiff ℝ ∞ (fun _ : E3 => w)
    exact contDiff_const
  have h : ContMDiffOn 𝓘(ℝ,E3) 𝓘(ℝ,HilbertSU2) ∞
      (fun x => (BoundaryFullCore.regular (K := K) (n := n) (ell := ell) u).2 ((regularChart K p).symm x)
        ((mfderivWithin 𝓘(ℝ,E3) (𝓡 3) (regularChart K p).symm
          (regularChart K p).target x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))) (regularChart K p).target :=
    he.comp_contMDiffOn (ht.comp (hw.contMDiffOn (s := (regularChart K p).target))
      (fun _ hx => hx))
  apply h.congr
  intro x hx
  rw [mfderivWithin_of_isOpen (regularChart K p).open_target hx]
  rfl

theorem regularCovector_contDiffOn {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (p : Complement K) :
    ContDiffOn ℝ ∞ (regularCovector (K := K) (n := n) (ell := ell) u p) (regularChart K p).target := by
  intro x hx
  have hc : ContMDiffAt 𝓘(ℝ,E3) 𝓘(ℝ,E3 →L[ℝ] HilbertSU2) ∞
      (regularCovector (K := K) (n := n) (ell := ell) u p) x :=
    contMDiffAt_clm_apply_iff.mpr (fun w =>
      (regularCovector_eval_contMDiffOn (K := K) (n := n) (ell := ell) u p w).contMDiffAt
        ((regularChart K p).open_target.mem_nhds hx))
  exact hc.contDiffAt.contDiffWithinAt

theorem regularCoefficients_contDiffOn {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (p : Complement K) :
    ContDiffOn ℝ ∞ (regularCoefficients (K := K) (n := n) (ell := ell) u p) (regularChart K p).target :=
  (regularScalar_contDiffOn (K := K) (n := n) (ell := ell) u p).prodMk (regularCovector_contDiffOn (K := K) (n := n) (ell := ell) u p)

/-- The outside value is canonical zero, as in the adopted I01 definition. -/
def regularFamily {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (p : Complement K) (x : E3) : Fiber := by
  classical
  exact if x ∈ (regularChart K p).target then regularCoefficients (K := K) (n := n) (ell := ell) u p x else 0

theorem regularFamily_eq {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (p : Complement K)
    {x : E3} (hx : x ∈ (regularChart K p).target) :
    regularFamily (K := K) (n := n) (ell := ell) u p x = regularCoefficients (K := K) (n := n) (ell := ell) u p x := by
  simp [regularFamily, hx]

theorem regularFamily_zeroOutside {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (p : Complement K)
    {x : E3} (hx : x ∉ (regularChart K p).target) : regularFamily (K := K) (n := n) (ell := ell) u p x = 0 := by
  simp [regularFamily, hx]

theorem regularFamily_contDiffOn {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (p : Complement K) :
    ContDiffOn ℝ ∞ (regularFamily (K := K) (n := n) (ell := ell) u p) (regularChart K p).target :=
  (regularCoefficients_contDiffOn (K := K) (n := n) (ell := ell) u p).congr (fun _ hx => regularFamily_eq (K := K) (n := n) (ell := ell) u p hx)

theorem regularArrow_points {K : Representative} {n : ℕ} (a : ActualArrow K n)
    (p q : Complement K) (hp : a.source = .inr p) (hq : a.target = .inr q)
    {x : E3} (hx : x ∈ a.domain) :
    (regularChart K q).symm (a.toFun x) = (regularChart K p).symm x := by
  apply Subtype.ext
  simpa only [hp, hq, chartProjection, regularProjection] using a.projection x hx

theorem coordinateTangentMap_arrow {K : Representative} {n : ℕ} (a : ActualArrow K n)
    {x : E3} (hx : x ∈ a.domain) (w : E3) :
    tangentMap 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun
      (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ : TangentBundle 𝓘(ℝ,E3) E3) =
    (⟨a.toFun x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) (a.toFun x)).symm
      (arrowDerivative a x w)⟩ : TangentBundle 𝓘(ℝ,E3) E3) := by
  refine Bundle.TotalSpace.ext (by rfl) ?_
  apply heq_of_eq
  change mfderiv 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w) = _
  rw [mfderiv_eq_fderiv]
  have hd := congrArg (fun L : E3 →L[ℝ] E3 => L w) (arrowDerivative_eq a x hx)
  rw [fderivWithin_of_isOpen a.domain_open hx] at hd
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using
    congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (a.toFun x)).symm hd.symm

/-- Equality in the actual tangent bundle keeps the native base-point casts. -/
theorem regularArrow_tangentMap {K : Representative} {n : ℕ} (a : ActualArrow K n)
    (p q : Complement K) (hp : a.source = .inr p) (hq : a.target = .inr q)
    {x : E3} (hx : x ∈ a.domain) (w : E3) :
    tangentMap 𝓘(ℝ,E3) (𝓡 3) (regularChart K q).symm
      (⟨a.toFun x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) (a.toFun x)).symm
        (arrowDerivative a x w)⟩ : TangentBundle 𝓘(ℝ,E3) E3) =
    tangentMap 𝓘(ℝ,E3) (𝓡 3) (regularChart K p).symm
      (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ : TangentBundle 𝓘(ℝ,E3) E3) := by
  have hxq : a.toFun x ∈ (regularChart K q).target := by
    simpa only [hq, chartDomain] using a.mapsTo hx
  have hqd : MDifferentiableAt 𝓘(ℝ,E3) (𝓡 3)
      (regularChart K q).symm (a.toFun x) :=
    ((regularChartPartial K q).contMDiffOn_invFun.contMDiffAt
      ((regularChart K q).open_target.mem_nhds hxq)).mdifferentiableAt (by simp)
  have had : MDifferentiableAt 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun x :=
    (a.localDiffeomorph x hx).mdifferentiableAt (by simp)
  let z : TangentBundle 𝓘(ℝ,E3) E3 :=
    ⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩
  have h := tangentMapWithin_congr (I := 𝓘(ℝ,E3)) (I' := (𝓡 3))
    (s := a.domain) (f := (regularChart K q).symm ∘ a.toFun)
    (f₁ := (regularChart K p).symm)
    (fun y hy => regularArrow_points a p q hp hq hy) z hx
  have ht : tangentMap 𝓘(ℝ,E3) (𝓡 3) ((regularChart K q).symm ∘ a.toFun) z =
      tangentMap 𝓘(ℝ,E3) (𝓡 3) (regularChart K p).symm z := by
    simpa only [tangentMapWithin, tangentMap, z,
      mfderivWithin_of_isOpen a.domain_open hx] using h
  rw [tangentMap_comp_at z hqd had] at ht
  change tangentMap 𝓘(ℝ,E3) (𝓡 3) (regularChart K q).symm
      (tangentMap 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun z) = _ at ht
  rw [show tangentMap 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun z = _ from
    coordinateTangentMap_arrow a hx w] at ht
  exact ht

/-- Pullback form of the genuine retained-to-retained cotangent transition. -/
theorem regularCovector_arrow_pullback {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (a : ActualArrow K n)
    (p q : Complement K) (hp : a.source = .inr p) (hq : a.target = .inr q)
    {x : E3} (hx : x ∈ a.domain) :
    (regularCovector (K := K) (n := n) (ell := ell) u q (a.toFun x)).comp (arrowDerivative a x).toContinuousLinearMap =
      regularCovector (K := K) (n := n) (ell := ell) u p x := by
  ext w
  exact congrArg (fun z : TangentBundle (𝓡 3) (Complement K) =>
    (BoundaryFullCore.regular (K := K) (n := n) (ell := ell) u).2 z.proj z.2)
      (regularArrow_tangentMap a p q hp hq hx w)

/-- Target values are source covectors precomposed with the actual inverse differential. -/
theorem regularCoefficients_arrow {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (a : ActualArrow K n)
    (p q : Complement K) (hp : a.source = .inr p) (hq : a.target = .inr q)
    {x : E3} (hx : x ∈ a.domain) :
    regularCoefficients (K := K) (n := n) (ell := ell) u q (a.toFun x) =
      ((regularCoefficients (K := K) (n := n) (ell := ell) u p x).1,
        (regularCoefficients (K := K) (n := n) (ell := ell) u p x).2.comp (arrowDerivative a x).symm.toContinuousLinearMap) := by
  apply Prod.ext
  · change regularScalar (K := K) (n := n) (ell := ell) u q (a.toFun x) = regularScalar (K := K) (n := n) (ell := ell) u p x
    exact congrArg (fun r : Complement K =>
      (BoundaryFullCore.regular (K := K) (n := n) (ell := ell) u).1 r)
        (regularArrow_points a p q hp hq hx)
  · change regularCovector (K := K) (n := n) (ell := ell) u q (a.toFun x) =
      (regularCovector (K := K) (n := n) (ell := ell) u p x).comp (arrowDerivative a x).symm.toContinuousLinearMap
    rw [← regularCovector_arrow_pullback (K := K) (n := n) (ell := ell) u a p q hp hq hx]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]

theorem regularFamily_arrow {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (a : ActualArrow K n)
    (p q : Complement K) (hp : a.source = .inr p) (hq : a.target = .inr q)
    {x : E3} (hx : x ∈ a.domain) :
    regularFamily (K := K) (n := n) (ell := ell) u q (a.toFun x) =
      ((regularFamily (K := K) (n := n) (ell := ell) u p x).1,
        (regularFamily (K := K) (n := n) (ell := ell) u p x).2.comp (arrowDerivative a x).symm.toContinuousLinearMap) := by
  have hxp : x ∈ (regularChart K p).target := by
    simpa only [hp, chartDomain] using a.domain_subset hx
  have hxq : a.toFun x ∈ (regularChart K q).target := by
    simpa only [hq, chartDomain] using a.mapsTo hx
  rw [regularFamily_eq (K := K) (n := n) (ell := ell) u p hxp, regularFamily_eq (K := K) (n := n) (ell := ell) u q hxq]
  exact regularCoefficients_arrow (K := K) (n := n) (ell := ell) u a p q hp hq hx

theorem regularCoefficients_add {K : Representative} {n ell : ℕ}
    (u v : BoundaryFullCore.Core K n ell) (p : Complement K) (x : E3) :
    regularCoefficients (K := K) (n := n) (ell := ell) (u+v) p x =
      regularCoefficients (K := K) (n := n) (ell := ell) u p x +
      regularCoefficients (K := K) (n := n) (ell := ell) v p x := by
  apply Prod.ext
  · rfl
  · ext w
    rfl

theorem regularCoefficients_smul {K : Representative} {n ell : ℕ}
    (r : ℝ) (u : BoundaryFullCore.Core K n ell) (p : Complement K) (x : E3) :
    regularCoefficients (K := K) (n := n) (ell := ell) (r • u) p x =
      r • regularCoefficients (K := K) (n := n) (ell := ell) u p x := by
  apply Prod.ext
  · rfl
  · ext w
    rfl

theorem regularFamily_add {K : Representative} {n ell : ℕ}
    (u v : BoundaryFullCore.Core K n ell) (p : Complement K) (x : E3) :
    regularFamily (K := K) (n := n) (ell := ell) (u+v) p x =
      regularFamily (K := K) (n := n) (ell := ell) u p x +
      regularFamily (K := K) (n := n) (ell := ell) v p x := by
  classical
  by_cases hx : x ∈ (regularChart K p).target
  · simp [regularFamily, hx, regularCoefficients_add]
  · simp [regularFamily, hx]

theorem regularFamily_smul {K : Representative} {n ell : ℕ}
    (r : ℝ) (u : BoundaryFullCore.Core K n ell) (p : Complement K) (x : E3) :
    regularFamily (K := K) (n := n) (ell := ell) (r • u) p x =
      r • regularFamily (K := K) (n := n) (ell := ell) u p x := by
  classical
  by_cases hx : x ∈ (regularChart K p).target
  · simp [regularFamily, hx, regularCoefficients_smul]
  · simp only [regularFamily, if_neg hx]
    exact (smul_zero (M := ℝ) (A := Fiber) r).symm

def regularFamilyMap (K : Representative) (n ell : ℕ) :
    BoundaryFullCore.Core K n ell →ₗ[ℝ] ((p : Complement K) → E3 → Fiber) where
  toFun u p x := regularFamily (K := K) (n := n) (ell := ell) u p x
  map_add' u v := funext fun p => funext fun x => regularFamily_add u v p x
  map_smul' r u := funext fun p => funext fun x => regularFamily_smul r u p x

end KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Regular
