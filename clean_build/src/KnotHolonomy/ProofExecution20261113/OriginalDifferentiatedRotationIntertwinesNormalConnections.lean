import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
import KnotHolonomy.SourceRevision20261111.SourceNormalConventionContractDefinitions

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open ASDNormalConventions

namespace KnotHolonomy.ProofExecution20261113.OriginalDifferentiatedRotationIntertwinesNormalConnections

-- Work in the ordered orthonormal basis used by the ASD convention.
-- The order of the factors comes from the star dot product on PiLp.
set_option maxHeartbeats 400000 in
private theorem planeInner (z w : Model 2) :
    inner ℝ z w = w 0 * z 0 + w 1 * z 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

set_option maxHeartbeats 400000 in
private theorem turnComponents (w : Model 2) :
    normalQuarterTurn w 0 = -w 1 ∧ normalQuarterTurn w 1 = w 0 := by
  simp [normalQuarterTurn, EuclideanSpace.basisFun_apply]

-- Both tests in PositiveOrthogonal concern the same operator. In the
-- determinant test the first column is (u,v) and the second is (-v,u).
set_option maxHeartbeats 700000 in
private theorem positiveFromColumns
    (g : Model 2 →L[ℝ] Model 2) (u v : ℝ)
    (hg : ∀ w : Model 2,
      g w 0 = u * w 0 - v * w 1 ∧ g w 1 = v * w 0 + u * w 1)
    (hunit : u ^ 2 + v ^ 2 = 1) :
    PositiveOrthogonal g := by
  constructor
  · intro z w
    calc
      inner ℝ (g z) (g w) =
          (u ^ 2 + v ^ 2) * (w 0 * z 0 + w 1 * z 1) := by
        rw [planeInner, (hg w).1, (hg w).2, (hg z).1, (hg z).2]
        ring
      _ = inner ℝ z w := by rw [hunit, one_mul, planeInner]
  · let e := EuclideanSpace.basisFun (Fin 2) ℝ
    have h₀ : g (e 0) 0 = u ∧ g (e 0) 1 = v := by
      rw [(hg (e 0)).1, (hg (e 0)).2]
      simp [e, EuclideanSpace.basisFun_apply]
    have h₁ : g (e 1) 0 = -v ∧ g (e 1) 1 = u := by
      rw [(hg (e 1)).1, (hg (e 1)).2]
      simp [e, EuclideanSpace.basisFun_apply]
    change g (e 0) 0 * g (e 1) 1 - g (e 0) 1 * g (e 1) 0 = 1
    calc
      _ = u ^ 2 + v ^ 2 := by
        rw [h₀.1, h₀.2, h₁.1, h₁.2]
        ring
      _ = 1 := hunit

-- Encode the prescribed quarter turn as a fixed continuous linear map.
-- This allows differentiation in the normed space of operators.
private def turn : Model 2 →L[ℝ] Model 2 :=
  (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

set_option maxHeartbeats 400000 in
private theorem turnApply (w : Model 2) :
    turn w = normalQuarterTurn w := by
  rfl

set_option maxHeartbeats 400000 in
private theorem turnSquared (w : Model 2) :
    turn (turn w) = -w := by
  rw [turnApply, turnApply]
  apply PiLp.ext
  intro i
  fin_cases i
  · exact (turnComponents (normalQuarterTurn w)).1.trans
      (congrArg Neg.neg (turnComponents w).2)
  · exact (turnComponents (normalQuarterTurn w)).2.trans
      (turnComponents w).1

-- No orthogonality assumption is needed to obtain the operator formula.
set_option maxHeartbeats 500000 in
private theorem operatorExpansion
    (g : Model 2 →L[ℝ] Model 2) (u v : ℝ)
    (hg : ∀ w : Model 2,
      g w 0 = u * w 0 - v * w 1 ∧ g w 1 = v * w 0 + u * w 1) :
    g = u • ContinuousLinearMap.id ℝ (Model 2) + v • turn := by
  apply ContinuousLinearMap.ext
  intro w
  change g w = u • w + v • turn w
  rw [turnApply]
  apply PiLp.ext
  intro i
  fin_cases i
  · change g w 0 = u * w 0 + v * normalQuarterTurn w 0
    rw [(hg w).1, (turnComponents w).1, mul_neg, sub_eq_add_neg]
  · change g w 1 = u * w 1 + v * normalQuarterTurn w 1
    rw [(hg w).2, (turnComponents w).2, add_comm]

-- The same expansion determines both possible positions of J. In
-- particular this identifies the source-side action on the vector w.
set_option maxHeartbeats 500000 in
private theorem turnOnEitherSide
    (g : Model 2 →L[ℝ] Model 2) (u v : ℝ)
    (he : g = u • ContinuousLinearMap.id ℝ (Model 2) + v • turn)
    (w : Model 2) :
    normalQuarterTurn (g w) = u • turn w - v • w ∧
      g (normalQuarterTurn w) = u • turn w - v • w := by
  have hap : ∀ z : Model 2, g z = u • z + v • turn z := by
    intro z
    exact congrArg (fun T : Model 2 →L[ℝ] Model 2 => T z) he
  constructor
  · rw [← turnApply, hap w, map_add, map_smul, map_smul, turnSquared,
      smul_neg, sub_eq_add_neg]
  · rw [← turnApply, hap (turn w), turnSquared, smul_neg, sub_eq_add_neg]

-- Differentiate a germ of linear combinations in the operator space.
-- Merely differentiating g(·) w for each w would still leave the issue
-- of differentiability of g itself in fderiv ℝ g x.
set_option maxHeartbeats 700000 in
private theorem operatorDerivative
    (x : Model 2) (g : Model 2 → Model 2 →L[ℝ] Model 2)
    (u v : Model 2 → ℝ)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (he : g =ᶠ[𝓝 x] fun y =>
      u y • ContinuousLinearMap.id ℝ (Model 2) + v y • turn) :
    ∀ Z w : Model 2,
      (fderiv ℝ g x Z) w =
        (fderiv ℝ u x Z) • w + (fderiv ℝ v x Z) • turn w := by
  let I := ContinuousLinearMap.id ℝ (Model 2)
  let U := (fderiv ℝ u x).smulRight I
  let V := (fderiv ℝ v x).smulRight turn
  have hU : HasFDerivAt (fun y => u y • I) U x :=
    hu.hasFDerivAt.smul_const I
  have hV : HasFDerivAt (fun y => v y • turn) V x :=
    hv.hasFDerivAt.smul_const turn
  have hsum : HasFDerivAt (fun y => u y • I + v y • turn) (U + V) x :=
    hU.add hV
  have hg : HasFDerivAt g (U + V) x := hsum.congr_of_eventuallyEq he
  intro Z w
  exact congrArg
    (fun T : Model 2 →L[ℝ] (Model 2 →L[ℝ] Model 2) => T Z w) hg.fderiv

-- The derivative has angular speed aS - aT. Write the identity in
-- the plane, retaining w and Jw as vectors throughout.
set_option maxHeartbeats 600000 in
private theorem angularVelocity
    (u v du dv aT aS : ℝ)
    (h₀ : du = (aT - aS) * v)
    (h₁ : dv = (aS - aT) * u)
    (w : Model 2) :
    du • w + dv • turn w = (aS - aT) • (u • turn w - v • w) := by
  calc
    du • w + dv • turn w =
        -((aS - aT) • (v • w)) + (aS - aT) • (u • turn w) := by
      rw [h₀, h₁, mul_smul, mul_smul, ← neg_smul, neg_sub]
    _ = (aS - aT) • (u • turn w - v • w) := by
      rw [smul_sub, sub_eq_add_neg ((aS - aT) • (u • turn w)), add_comm]

-- Combine the differential with the target action before commuting J
-- to the source. The two coefficients are evaluated on the same Z.
set_option maxHeartbeats 600000 in
private theorem connectionAtVector
    (g dg : Model 2 →L[ℝ] Model 2)
    (u v du dv aT aS : ℝ)
    (he : g = u • ContinuousLinearMap.id ℝ (Model 2) + v • turn)
    (hd : ∀ w : Model 2, dg w = du • w + dv • turn w)
    (h₀ : du = (aT - aS) * v)
    (h₁ : dv = (aS - aT) * u)
    (w : Model 2) :
    dg w + aT • normalQuarterTurn (g w) =
      aS • g (normalQuarterTurn w) := by
  obtain ⟨hl, hr⟩ := turnOnEitherSide g u v he w
  calc
    dg w + aT • normalQuarterTurn (g w) =
        (aS - aT) • (u • turn w - v • w) +
          aT • (u • turn w - v • w) := by
      rw [hd w, hl, angularVelocity u v du dv aT aS h₀ h₁ w]
    _ = aS • (u • turn w - v • w) := by
      rw [← add_smul, sub_add_cancel]
    _ = aS • g (normalQuarterTurn w) := by rw [hr]

/- A local rotation with the first-column derivative prescribed by
the two connection forms satisfies the exact positive-normal law.
Only the value of the column norm at the comparison point is used. -/
set_option maxHeartbeats 900000 in
theorem rotationConnectionLaw :
∀ (x : Model 2) (g : Model 2 → Model 2 →L[ℝ] Model 2)
    (u v aT aS : Model 2 → ℝ),
    (∀ᶠ y in 𝓝 x, ∀ w : Model 2, g y w 0 = u y * w 0 - v y * w 1 ∧
      g y w 1 = v y * w 0 + u y * w 1) →
    u x ^ 2 + v x ^ 2 = 1 →
    DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
    (∀ Z : Model 2, fderiv ℝ u x Z = (aT Z - aS Z) * v x ∧
      fderiv ℝ v x Z = (aS Z - aT Z) * u x) →
    PositiveOrthogonal (g x) ∧ ∀ Z w : Model 2,
      (fderiv ℝ g x Z) w + (aT Z) • normalQuarterTurn (g x w) =
        (aS Z) • g x (normalQuarterTurn w) := by
  intro x g u v aT aS hg hunit hu hv hspeed
  have he : g =ᶠ[𝓝 x] fun y =>
      u y • ContinuousLinearMap.id ℝ (Model 2) + v y • turn := by
    filter_upwards [hg] with y hy
    exact operatorExpansion (g y) (u y) (v y) hy
  have hx : g x = u x • ContinuousLinearMap.id ℝ (Model 2) + v x • turn :=
    he.eq_of_nhds
  have hxy : ∀ w : Model 2,
      g x w 0 = u x * w 0 - v x * w 1 ∧
      g x w 1 = v x * w 0 + u x * w 1 :=
    hg.self_of_nhds
  refine ⟨positiveFromColumns (g x) (u x) (v x) hxy hunit, ?_⟩
  have hd := operatorDerivative x g u v hu hv he
  intro Z w
  exact connectionAtVector (g x) (fderiv ℝ g x Z)
    (u x) (v x) (fderiv ℝ u x Z) (fderiv ℝ v x Z)
    (aT Z) (aS Z) hx (hd Z) (hspeed Z).1 (hspeed Z).2 w

private theorem checkedExpected :
  ∀ (x : Model 2) (g : Model 2 → Model 2 →L[ℝ] Model 2)
    (u v aT aS : Model 2 → ℝ),
    (∀ᶠ y in 𝓝 x, ∀ w : Model 2, g y w 0 = u y * w 0 - v y * w 1 ∧
      g y w 1 = v y * w 0 + u y * w 1) →
    u x ^ 2 + v x ^ 2 = 1 →
    DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
    (∀ Z : Model 2, fderiv ℝ u x Z = (aT Z - aS Z) * v x ∧
      fderiv ℝ v x Z = (aS Z - aT Z) * u x) →
    PositiveOrthogonal (g x) ∧ ∀ Z w : Model 2,
      (fderiv ℝ g x Z) w + (aT Z) • normalQuarterTurn (g x w) =
        (aS Z) • g x (normalQuarterTurn w) := rotationConnectionLaw

end KnotHolonomy.ProofExecution20261113.OriginalDifferentiatedRotationIntertwinesNormalConnections
