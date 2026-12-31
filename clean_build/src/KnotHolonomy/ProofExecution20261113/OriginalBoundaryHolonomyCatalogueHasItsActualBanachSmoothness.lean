import Mathlib.Analysis.Calculus.ContDiff.Bounds
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
import Mathlib.Analysis.Calculus.SmoothSeries
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Filter Set Function
open scoped Topology ContDiff
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness

universe uX uY

section UniformFrozenResolvent

variable {X : Type uX} {Y : Type uY} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

set_option maxHeartbeats 420000 in
/-- Every derivative is controlled at the very same algebra point, the identity,
rather than by a global smooth-inverse or a bounded Banach ball assertion. -/
theorem uniform_iterated_bound_of_actual_frozen_resolvent :
  ∀ (F : X → Y) (A : X → X →L[ℝ] (Y →L[ℝ] Y)) (b : ℝ),
    (∀ u : X, ‖A u‖ ≤ b) → (∀ u : X, ‖F u‖ ≤ 1) →
    (∀ u h : X, F (u+h) - F u = A u h (F (u+h))) →
    ∀ (d : ℕ) (u : X), ‖iteratedFDeriv ℝ d F u‖ ≤
      ‖iteratedFDeriv ℝ d (Ring.inverse : (Y →L[ℝ] Y) → (Y →L[ℝ] Y)) 1‖ * b^d := by
  intro F A b hA hF hEq d u
  let Z := Y →L[ℝ] Y
  let L : X →L[ℝ] Z := -A u
  let G : Z → Z := fun z => Ring.inverse (z+1)
  let V : Set Z := Metric.ball 0 1
  let U : Set X := L ⁻¹' V
  have hV : IsOpen V := Metric.isOpen_ball
  have hU : IsOpen U := hV.preimage L.continuous
  have hz : (0 : Z) ∈ V := Metric.mem_ball_self zero_lt_one
  have hLz : L 0 ∈ V := by simpa only [map_zero] using hz
  have hu : (0 : X) ∈ U := hLz
  have hGa (z : Z) (h : z ∈ V) : ContDiffAt ℝ ∞ G z := by
    have hn : ‖-z‖ < (1 : ℝ) := by
      simpa only [V, Metric.mem_ball, dist_zero_right, norm_neg] using h
    have hh : IsUnit (z+1) := by
      simpa only [sub_neg_eq_add, add_comm] using
        (isUnit_one_sub_of_norm_lt_one (x := -z) hn)
    obtain ⟨v,hv⟩ := hh
    have hI : ContDiffAt ℝ ∞ (Ring.inverse : Z → Z) (z+1) := by
      rw [← hv]
      exact contDiffAt_ringInverse (R := Z) ℝ v
    have hT : ContDiff ℝ ∞ (fun v : Z => v+1) := contDiff_id.add contDiff_const
    exact hI.comp z hT.contDiffAt
  have hGOn : ContDiffOn ℝ ∞ G V :=
    fun z hz => (hGa z hz).contDiffWithinAt
  have hd : (d : ℕ∞ω) ≤ ∞ := by simp
  have hJ : ContDiffAt ℝ ∞ (G ∘ L) 0 := (hGa (L 0) hLz).comp 0 L.contDiff.contDiffAt
  have hComp : iteratedFDeriv ℝ d (G ∘ L) 0 =
      (iteratedFDeriv ℝ d G 0).compContinuousLinearMap (fun _ => L) := by
    have he := L.iteratedFDerivWithin_comp_right hGOn hV.uniqueDiffOn hU.uniqueDiffOn hLz hd
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn (hJ.of_le hd) hu,
      iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
        ((hGa (L 0) hLz).of_le hd) hLz, map_zero] at he
    exact he
  have hGa1 : iteratedFDeriv ℝ d G 0 =
      iteratedFDeriv ℝ d (Ring.inverse : Z → Z) 1 := by
    simpa only [G,zero_add] using
      (iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := (Ring.inverse : Z → Z)) d 1 0)
  have hB : ‖iteratedFDeriv ℝ d (G ∘ L) 0‖ ≤
      ‖iteratedFDeriv ℝ d (Ring.inverse : Z → Z) 1‖ * b^d := by
    rw [hComp, ← hGa1]
    have hPow : (∏ _ : Fin d, ‖L‖) = ‖L‖^d := by simp
    refine ((iteratedFDeriv ℝ d G (0 : Z)).norm_compContinuousLinearMap_le
      (fun _ => L)).trans ?_
    rw [hPow]
    have hb : 0 ≤ b := (norm_nonneg (A u)).trans (hA u)
    have hLn : ‖L‖ ≤ b := by
      apply L.opNorm_le_bound hb
      intro h
      change ‖(-A u) h‖ ≤ b * ‖h‖
      rw [neg_apply, norm_neg]
      exact ((A u).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hA u) (norm_nonneg h))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg L) hLn d) (norm_nonneg _)
  let J : X → Y := fun h => (G ∘ L) h (F u)
  have hSame : (fun h : X => F (u+h)) =ᶠ[𝓝 (0 : X)] J := by
    filter_upwards [hU.mem_nhds hu] with h hh
    have hsmall : ‖A u h‖ < 1 := by
      change L h ∈ V at hh
      simpa only [V,Metric.mem_ball,dist_zero_right,L,
        ContinuousLinearMap.neg_apply,norm_neg] using hh
    have hInv := frozen_resolvent_apply (A u) h (F u) (F (u+h)) (hEq u h) hsmall
    change F (u+h) = Ring.inverse ((-A u) h+1) (F u)
    simpa only [sub_eq_add_neg,add_comm,ContinuousLinearMap.neg_apply] using hInv
  have hShift : iteratedFDeriv ℝ d (fun h : X => F (u+h)) 0 =
      iteratedFDeriv ℝ d F u := by
    simpa only [add_zero] using (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F) d u 0)
  have hBound : ‖iteratedFDeriv ℝ d J 0‖ ≤ ‖F u‖ * ‖iteratedFDeriv ℝ d (G ∘ L) 0‖ :=
    norm_iteratedFDeriv_clm_apply_const hJ hd
  rw [← hShift, (hSame.iteratedFDeriv ℝ d).self_of_nhds]
  exact hBound.trans ((mul_le_of_le_one_left (norm_nonneg _) (hF u)).trans hB)

#print axioms uniform_iterated_bound_of_actual_frozen_resolvent

set_option maxHeartbeats 200000 in
/-- Canonical inverse jet at the identity. Packaging this polymorphically
retains the exact Mathlib norm on the continuous-linear endomorphism while
avoiding fresh instance synthesis for each concrete nested carrier. -/
def fixedInverseAtIdentityBudget (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (d : ℕ) : ℝ :=
  ‖iteratedFDeriv ℝ d (Ring.inverse : (Y →L[ℝ] Y) → (Y →L[ℝ] Y)) 1‖

theorem fixedInverseAtIdentityBudget_nonneg (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (d : ℕ) :
    0 ≤ fixedInverseAtIdentityBudget Y d := norm_nonneg _

set_option maxHeartbeats 200000 in
theorem uniform_frozen_resolvent_derivatives_from_its_pointwise_operator_bound
    (F : X → Y) (A : X → X →L[ℝ] (Y →L[ℝ] Y)) (b : ℝ)
    (hb : 0 ≤ b) (hA : ∀ u h, ‖A u h‖ ≤ b * ‖h‖)
    (hF : ∀ u, ‖F u‖ ≤ 1)
    (hEq : ∀ u h, F (u+h) - F u = A u h (F (u+h))) (d : ℕ) (u : X) :
    ‖iteratedFDeriv ℝ d F u‖ ≤ fixedInverseAtIdentityBudget Y d * b^d :=
  uniform_iterated_bound_of_actual_frozen_resolvent F A b
    (fun v => (A v).opNorm_le_bound hb (hA v)) hF hEq d u

set_option maxHeartbeats 200000 in
/-- Same actual CLM pullback, by a pointwise bound on its action, rather
than by a new norm or repeated specialization of the operator norm. -/
theorem iterated_read_norm_le_from_pointwise_CLM
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : X → Y) (V : Y →L[ℝ] Z) (b : ℝ)
    (hb : 0 ≤ b) (hV : ∀ y, ‖V y‖ ≤ b * ‖y‖)
    (hG : ContDiff ℝ ∞ G) (d : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ d (V ∘ G) x‖ ≤ b * ‖iteratedFDeriv ℝ d G x‖ := by
  exact (V.norm_iteratedFDeriv_comp_left hG.contDiffAt (n := d) (by simp)).trans
    (mul_le_mul_of_nonneg_right (V.opNorm_le_bound hb hV) (norm_nonneg _))

set_option maxHeartbeats 200000 in
theorem fixedInverseAtIdentityBudget_exact (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (d : ℕ) :
    fixedInverseAtIdentityBudget Y d =
      ‖iteratedFDeriv ℝ d (Ring.inverse : (Y →L[ℝ] Y) → (Y →L[ℝ] Y)) 1‖ := rfl

set_option maxHeartbeats 200000 in
theorem fixedInverseAtIdentityBudget_zero (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] :
    fixedInverseAtIdentityBudget Y 0 = ‖(Ring.inverse : (Y →L[ℝ] Y) → (Y →L[ℝ] Y)) 1‖ := by
  rw [fixedInverseAtIdentityBudget_exact, norm_iteratedFDeriv_zero]

#print axioms fixedInverseAtIdentityBudget_zero

set_option maxHeartbeats 200000 in
example :
∀ (F : X → Y) (A : X → X →L[ℝ] (Y →L[ℝ] Y)) (b : ℝ),
  0 ≤ b → (∀ u h, ‖A u h‖ ≤ b * ‖h‖) →
  (∀ u, ‖F u‖ ≤ 1) →
  (∀ u h, F (u+h) - F u = A u h (F (u+h))) →
  ∀ (d : ℕ) (u : X),
    ‖iteratedFDeriv ℝ d F u‖ ≤ fixedInverseAtIdentityBudget Y d * b^d
:= @uniform_frozen_resolvent_derivatives_from_its_pointwise_operator_bound X Y _ _ _ _ _

#print axioms uniform_frozen_resolvent_derivatives_from_its_pointwise_operator_bound
#print axioms iterated_read_norm_le_from_pointwise_CLM

end UniformFrozenResolvent
end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness

universe uX uY

section FrozenInputs
variable {X : Type uX} {Y : Type uY}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Exactly the three genuine ingredients of the fixed-resolvent estimate. -/
structure FrozenTransportJetInputs where
  field : X → Y
  operator : X → X →L[ℝ] (Y →L[ℝ] Y)
  cap : ℝ
  cap_nonneg : 0 ≤ cap
  operator_bound : ∀ u h, ‖operator u h‖ ≤ cap * ‖h‖
  field_bound : ∀ u, ‖field u‖ ≤ 1
  frozen_diff : ∀ u h, field (u+h) - field u = operator u h (field (u+h))

def FrozenTransportJetInputs.derivativeBudget (p : FrozenTransportJetInputs (X := X) (Y := Y))
    (d : ℕ) (u : X) : Prop :=
  ‖iteratedFDeriv ℝ d p.field u‖ ≤ fixedInverseAtIdentityBudget Y d * p.cap^d

set_option maxHeartbeats 200000 in
theorem FrozenTransportJetInputs.derivativeBudget_holds [CompleteSpace Y]
    (p : FrozenTransportJetInputs (X := X) (Y := Y)) (d : ℕ) (u : X) :
    p.derivativeBudget d u :=
  uniform_frozen_resolvent_derivatives_from_its_pointwise_operator_bound p.field p.operator p.cap
    p.cap_nonneg p.operator_bound p.field_bound p.frozen_diff d u
#print axioms FrozenTransportJetInputs.derivativeBudget_holds
set_option maxHeartbeats 160000 in
theorem FrozenTransportJetInputs.derivativeBudget_of_exact_witness [CompleteSpace Y]
    {F : X → Y} {A : X → X →L[ℝ] (Y →L[ℝ] Y)} {b : ℝ}
    (hp : ∃ p : FrozenTransportJetInputs (X := X) (Y := Y),
      p.field = F ∧ p.operator = A ∧ p.cap = b)
    (d : ℕ) (u : X) :
    ‖iteratedFDeriv ℝ d F u‖ ≤ fixedInverseAtIdentityBudget Y d * b^d := by
  obtain ⟨p,hF,_,hb⟩ := hp
  have h : ‖iteratedFDeriv ℝ d p.field u‖ ≤ fixedInverseAtIdentityBudget Y d * p.cap^d :=
    p.derivativeBudget_holds d u
  simpa only [hF,hb] using h

#print axioms FrozenTransportJetInputs.derivativeBudget_of_exact_witness
end FrozenInputs

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness

-- Use the same typeclass-elaboration scope as the original B2869 native file.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise unitInterval Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private nativeCompletedTransportField_norm_le nativeClosedAtomDiskCompact nativeDiskEndomorphismHasItsActualOpNorm from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
attribute [local instance] nativeClosedAtomDiskCompact nativeDiskEndomorphismHasItsActualOpNorm


namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness

section GenuineNativeOperands

set_option maxHeartbeats 250000 in
theorem actualNativeFrozenJetHasItsRequiredInputs
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
    (k : ℕ) (g : IntrinsicGenerator K)
    (L : Fin g.arity → BanachConfiguration K n ell hn.ne' R k →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
    (hSu : ∀ (u : BanachConfiguration K n ell hn.ne' R k) j z t,
      actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
    (hBc : ∀ (u : BanachConfiguration K n ell hn.ne' R k) j,
      Continuous (actualCompletedDiskCoefficient n ell hn R k g L u j))
    (j : Fin g.arity) :
    let X := BanachConfiguration K n ell hn.ne' R k
    ∃ p : FrozenTransportJetInputs (X := X) (Y := NativeDiskTransportField),
      p.field = (fun u => nativeCompletedTransportField K n ell hn R k g L hSu hBc u j) ∧
      p.operator = (fun u => nativeCompletedFrozenOperator K n ell hn R k g L hSu hBc u j) ∧
      p.cap = 8 * ‖L j‖ := by
  intro X
  let F : X → NativeDiskTransportField :=
    fun u => nativeCompletedTransportField K n ell hn R k g L hSu hBc u j
  let A : X → X →L[ℝ] (NativeDiskTransportField →L[ℝ] NativeDiskTransportField) :=
    fun u => nativeCompletedFrozenOperator K n ell hn R k g L hSu hBc u j
  let b : ℝ := 8 * ‖L j‖
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (norm_nonneg (L j))
  have hO (u h : X) : ‖A u h‖ ≤ b * ‖h‖ :=
    nativeCompletedFrozenOperator_norm_apply_le K n ell hn R k g L hSu hBc u h j
  have hF (u : X) : ‖F u‖ ≤ 1 :=
    nativeCompletedTransportField_norm_le K n ell hn R k g L hSu hBc u j
  have hD (u h : X) : F (u+h) - F u = A u h (F (u+h)) :=
    nativeCompletedTransportField_frozen_equation K n ell hn R k g L hSu hBc u h j
  exact ⟨⟨F,A,b,hb,hO,hF,hD⟩,rfl,rfl,rfl⟩

#print axioms actualNativeFrozenJetHasItsRequiredInputs

end GenuineNativeOperands
end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness
set_option maxHeartbeats 200000 in
theorem the_original_joint_disk_transport_has_its_uniform_all_order_bound :
∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
    (k : ℕ) (g : IntrinsicGenerator K),
    let X := BanachConfiguration K n ell hn.ne' R k
    ∀ (L : Fin g.arity → X →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
      (hSu : ∀ (u : X) j z t, actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
      (hBc : ∀ (u : X) j, Continuous (actualCompletedDiskCoefficient n ell hn R k g L u j))
      (j : Fin g.arity) (d : ℕ) (u : X),
      ‖iteratedFDeriv ℝ d (fun v => nativeCompletedTransportField K n ell hn R k g L hSu hBc v j) u‖ ≤
        fixedInverseAtIdentityBudget NativeDiskTransportField d * (8 * ‖L j‖)^d := by
  intro K n ell hn R k g X L hSu hBc j d u
  exact FrozenTransportJetInputs.derivativeBudget_of_exact_witness
    (actualNativeFrozenJetHasItsRequiredInputs K n ell hn R k g L hSu hBc j) d u
#print axioms the_original_joint_disk_transport_has_its_uniform_all_order_bound
end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness
open scoped BigOperators
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth

section CompactSignedPostcomposition
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
variable {D X : Type*} {Z : Type} [TopologicalSpace D] [CompactSpace D]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

set_option maxHeartbeats 400000 in
/-- Derivative estimates from actual compact endpoint values and uniform
joint-endpoint jets. The signed reader is a continuous linear functional. -/
theorem actualCompactSignedFieldHasItsAllOrderBounds
    (E : X → C(D,Z)) (hE : ContDiff ℝ ∞ E)
    (B : ℕ → ℝ) (hB : ∀ r, 0 ≤ B r)
    (hEbd : ∀ r u, ‖iteratedFDeriv ℝ r E u‖ ≤ B r)
    (he : ∀ u z, ‖E u z‖ ≤ 1)
    (f : Z → ℝ) (hf : ContDiff ℝ ∞ f)
    (Q : C(D,ℝ) →L[ℝ] ℝ) (d : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧
      ∀ u : X,
      ‖iteratedFDeriv ℝ d (Q ∘ compactPostcomposeMap f hf.continuous ∘ E) u‖ ≤ b := by
  let ev (z : D) : C(D,Z) →L[ℝ] Z := ContinuousMap.evalCLM ℝ z
  have hev (z : D) (v : C(D,Z)) : ‖ev z v‖ ≤ (1 : ℝ) * ‖v‖ := by
    rw [one_mul]
    exact v.norm_coe_le_norm z
  have hEz (z : D) : ContDiff ℝ ∞ (fun u => E u z) :=
    (ev z).contDiff.comp hE
  have hEzbd (r : ℕ) (u : X) (z : D) :
      ‖iteratedFDeriv ℝ r (fun v => E v z) u‖ ≤ B r := by
    change ‖iteratedFDeriv ℝ r (ev z ∘ E) u‖ ≤ B r
    have he' := (ev z).norm_iteratedFDeriv_comp_left (x := u) hE.contDiffAt (n := r) (by simp)
    have hn : ‖ev z‖ ≤ 1 := (ev z).opNorm_le_bound zero_le_one (hev z)
    exact he'.trans ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans
      (by simpa only [one_mul] using hEbd r u))
  letI : ProperSpace Z := FiniteDimensional.proper ℝ Z
  let W : Set Z := Metric.closedBall 0 1
  have hW : IsCompact W := isCompact_closedBall _ _
  have hWne : W.Nonempty := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  have hUnit (u : X) (z : D) : E u z ∈ W := by
    simpa only [W, Metric.mem_closedBall, dist_zero_right] using he u z
  have hClass (r : ℕ) : ∃ a : ℝ, 0 ≤ a ∧ ∀ x ∈ W, ‖iteratedFDeriv ℝ r f x‖ ≤ a := by
    obtain ⟨p,hp,hmax⟩ := hW.exists_isMaxOn hWne
      (hf.continuous_iteratedFDeriv (m := r) (by simp)).norm.continuousOn
    exact ⟨‖iteratedFDeriv ℝ r f p‖,norm_nonneg _,fun x hx => hmax hx⟩
  choose c hc0 hc using hClass
  let C : ℝ := ∑ r ∈ Finset.range (d+1), c r
  let A : ℝ := 1 + ∑ r ∈ Finset.range (d+1), B r
  have hC : 0 ≤ C := Finset.sum_nonneg (fun r _ => hc0 r)
  have hA : 1 ≤ A := by
    have h := Finset.sum_nonneg (s := Finset.range (d+1)) (fun r _ => hB r)
    dsimp only [A]; linarith
  have hCbd (r : ℕ) (hr : r ≤ d) : c r ≤ C :=
    Finset.single_le_sum (fun j _ => hc0 j) (Finset.mem_range_succ_iff.mpr hr)
  have hAbd (r : ℕ) (hr : r ≤ d) : B r ≤ A := by
    have h : B r ≤ ∑ j ∈ Finset.range (d+1), B j :=
      Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range_succ_iff.mpr hr)
    dsimp only [A]; linarith
  let J : C(D,Z) → C(D,ℝ) := compactPostcomposeMap f hf.continuous
  let G : X → C(D,ℝ) := J ∘ E
  have hG : ContDiff ℝ ∞ G :=
    (the_actual_compact_field_postcomposition_is_banach_smooth (T := D) f hf).1.comp hE
  have hGbd (u : X) : ‖iteratedFDeriv ℝ d G u‖ ≤ (d.factorial : ℝ) * C * A^d := by
    let M := (d.factorial : ℝ) * C * A^d
    let L := iteratedFDeriv ℝ d G u
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    change ‖L‖ ≤ M
    refine ContinuousMultilinearMap.opNorm_le_bound hM fun w => ?_
    apply (ContinuousMap.norm_le (L w) (show 0 ≤ M * ∏ j, ‖w j‖ by positivity)).2
    intro z
    let e : C(D,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ z
    have hh := e.iteratedFDeriv_comp_left (x := u) hG.contDiffAt (i := d) (by simp)
    have hRead : (L w) z = iteratedFDeriv ℝ d (f ∘ fun v => E v z) u w := by
      have hT : e ∘ G = f ∘ fun v => E v z := rfl
      rw [hT] at hh
      exact (congrArg (fun O : X [×d]→L[ℝ] ℝ => O w) hh).symm
    have hb : ‖iteratedFDeriv ℝ d (f ∘ fun v => E v z) u‖ ≤ M := by
      apply norm_iteratedFDeriv_comp_le hf (hEz z) (by simp) u
      · exact fun j hj => (hc j (E u z) (hUnit u z)).trans (hCbd j hj)
      · intro j hj hd
        refine (hEzbd j u z).trans ((hAbd j hd).trans ?_)
        simpa only [pow_one] using pow_le_pow_right₀ hA hj
    rw [hRead]
    exact ((iteratedFDeriv ℝ d (f ∘ fun v => E v z) u).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  refine ⟨‖Q‖ * ((d.factorial : ℝ) * C * A^d), by positivity, ?_⟩
  intro u
  change ‖iteratedFDeriv ℝ d (Q ∘ G) u‖ ≤ _
  exact (Q.norm_iteratedFDeriv_comp_left (x := u) hG.contDiffAt (n := d) (by simp)).trans
    (mul_le_mul_of_nonneg_left (hGbd u) (norm_nonneg Q))
#print axioms actualCompactSignedFieldHasItsAllOrderBounds
end CompactSignedPostcomposition


section FiniteJointReads
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
variable {J X Y : Type*} [Fintype J]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 180000 in
private theorem iterated_finite_joint_read_norm_le
    (F : X → J → Y) (hF : ContDiff ℝ ∞ F) (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (d : ℕ) (u : X)
    (hN : ∀ j, ‖iteratedFDeriv ℝ d (fun v => F v j) u‖ ≤ C j) :
    ‖iteratedFDeriv ℝ d F u‖ ≤ ∑ j, C j := by
  classical
  let B := ∑ j, C j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hC j
  let U := iteratedFDeriv ℝ d F u
  change ‖U‖ ≤ B
  refine ContinuousMultilinearMap.opNorm_le_bound hB fun m => ?_
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ B * ∏ i, ‖m i‖ by positivity)).2
  intro j
  let P : (J → Y) →L[ℝ] Y := ContinuousLinearMap.proj j
  have hP := P.iteratedFDeriv_comp_left (x := u) hF.contDiffAt (i := d) (by simp)
  have he : (U m) j = iteratedFDeriv ℝ d (fun v => F v j) u m := by
    have hh := congrArg (fun O : X [×d]→L[ℝ] Y => O m) hP
    exact hh.symm
  rw [he]
  refine ((iteratedFDeriv ℝ d (fun v => F v j) u).le_opNorm m).trans ?_
  have hCap : C j ≤ B := Finset.single_le_sum (fun t _ => hC t) (Finset.mem_univ j)
  exact mul_le_mul_of_nonneg_right ((hN j).trans hCap) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
#print axioms iterated_finite_joint_read_norm_le
end FiniteJointReads

section ScalarDerivativeAgreement
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
set_option maxHeartbeats 80000 in
private theorem scalarDerivativeBound_of_exact_agreement
    {f g : Z → ℝ} (d : ℕ) (he : f = g)
    (h : ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Z, ‖iteratedFDeriv ℝ d g u‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Z, ‖iteratedFDeriv ℝ d f u‖ ≤ B := by
  simpa only [he] using h
#print axioms scalarDerivativeBound_of_exact_agreement
end ScalarDerivativeAgreement

section SignedCompactAssemblyProjection
variable {D X : Type*} {Z : Type} [TopologicalSpace D] [CompactSpace D]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

set_option maxHeartbeats 140000 in
private theorem scalarDerivativeBound_using_original_endpoint
    {E : X → C(D,Z)} {S : X → ℝ}
    {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) {Q : C(D,ℝ) →L[ℝ] ℝ}
    (hValue : S = Q ∘ compactPostcomposeMap f hf.continuous ∘ E)
    (hEndpoint : ∃ B : ℕ → ℝ, ContDiff ℝ ∞ E ∧ (∀ r, 0 ≤ B r) ∧
      (∀ r u, ‖iteratedFDeriv ℝ r E u‖ ≤ B r) ∧ ∀ u z, ‖E u z‖ ≤ 1)
    (d : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ u : X, ‖iteratedFDeriv ℝ d S u‖ ≤ b := by
  obtain ⟨B,hE,hB,hEbd,hUnit⟩ := hEndpoint
  exact scalarDerivativeBound_of_exact_agreement d hValue
    (actualCompactSignedFieldHasItsAllOrderBounds E hE B hB hEbd hUnit f hf Q d)
#print axioms scalarDerivativeBound_using_original_endpoint
end SignedCompactAssemblyProjection

section RealSignedAtom
open private actualAtomDiskSlice_continuous_after_fixed_path from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

open MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open private jointDiskEndpointLinear jointDiskEndpointLinear_norm_le from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

variable (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
  (k : ℕ) (g : IntrinsicGenerator K)
local notation "X" => (BanachConfiguration K n ell hn.ne' R k)
local notation "Y" => NativeDiskTransportField
local notation "Z" => (Fin g.arity → Matrix2)
local notation "D" => ClosedAtomDisk

set_option maxHeartbeats 250000 in
/-- Pointwise evaluation of an iterated derivative of the genuine simultaneous
path field is the derivative of the selected original loop. The finite loop
sup-norm does not require any bound uniform over different generators. -/
private theorem originalJointPathsAllOrders
    (L : Fin g.arity → X →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
    (hSu : ∀ (u : X) j z t, actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
    (hBc : ∀ (u : X) j, Continuous (actualCompletedDiskCoefficient n ell hn R k g L u j))
    (d : ℕ) :
    let F := nativeCompletedTransportField K n ell hn R k g L hSu hBc
    let B := ∑ j : Fin g.arity,
      fixedInverseAtIdentityBudget Y d * (8 * ‖L j‖)^d
    0 ≤ B ∧ ∀ u : X, ‖iteratedFDeriv ℝ d F u‖ ≤ B := by
  intro F B
  classical
  let C (j : Fin g.arity) :=
    fixedInverseAtIdentityBudget Y d * (8 * ‖L j‖)^d
  have hC (j : Fin g.arity) : 0 ≤ C j :=
    mul_nonneg (fixedInverseAtIdentityBudget_nonneg Y d) (by positivity)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => hC j)
  refine ⟨hB,?_⟩
  intro u
  have hF : ContDiff ℝ ∞ F := nativeCompletedTransportField_contDiff K n ell hn R k g L hSu hBc
  exact iterated_finite_joint_read_norm_le F hF C hC d u
    (fun j => the_original_joint_disk_transport_has_its_uniform_all_order_bound K n ell hn R k g L hSu hBc j d u)

set_option maxHeartbeats 290000 in
theorem actualNativeEndpointHasItsAllOrderBudget
    (L : Fin g.arity → X →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
    (hSu : ∀ (u : X) j z t, actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
    (hBc : ∀ (u : X) j, Continuous (actualCompletedDiskCoefficient n ell hn R k g L u j)) :
    let E := nativeCompletedEndpointField K n ell hn R k g L hSu hBc
    ∃ B : ℕ → ℝ, ContDiff ℝ ∞ E ∧ (∀ r, 0 ≤ B r) ∧
      (∀ r u, ‖iteratedFDeriv ℝ r E u‖ ≤ B r) ∧
      ∀ u z, ‖E u z‖ ≤ 1 := by
  intro E₀
  let U := nativeCompletedTransportField K n ell hn R k g L hSu hBc
  let E := nativeCompletedEndpointField K n ell hn R k g L hSu hBc
  let V : (Fin g.arity → Y) →L[ℝ] C(D,Z) := jointDiskEndpointCLM g.arity
  have hU : ContDiff ℝ ∞ U := nativeCompletedTransportField_contDiff K n ell hn R k g L hSu hBc
  have hE : ContDiff ℝ ∞ E := nativeCompletedEndpointField_contDiff K n ell hn R k g L hSu hBc
  have hV (v : Fin g.arity → Y) : ‖V v‖ ≤ (1 : ℝ) * ‖v‖ := by
    rw [one_mul]
    exact jointDiskEndpointLinear_norm_le g.arity v
  let B (r : ℕ) : ℝ := ∑ j : Fin g.arity,
    fixedInverseAtIdentityBudget Y r * (8 * ‖L j‖)^r
  have hB (r : ℕ) : 0 ≤ B r :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (fixedInverseAtIdentityBudget_nonneg Y r) (by positivity)
  have hUbd (r : ℕ) (u : X) : ‖iteratedFDeriv ℝ r U u‖ ≤ B r :=
    (originalJointPathsAllOrders K n ell hn R k g L hSu hBc r).2 u
  have hEbd (r : ℕ) (u : X) : ‖iteratedFDeriv ℝ r E u‖ ≤ B r := by
    change ‖iteratedFDeriv ℝ r (V ∘ U) u‖ ≤ B r
    have h := iterated_read_norm_le_from_pointwise_CLM U V 1 zero_le_one hV hU r u
    rw [one_mul] at h
    exact h.trans (hUbd r u)
  have hUnit (u : X) (z : D) : ‖E u z‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 1 from zero_le_one)).2
    intro j
    change ‖U u j z (1 : I)‖ ≤ 1
    exact (((U u j z).norm_coe_le_norm (1 : I)).trans ((U u j).norm_coe_le_norm z)).trans
      (nativeCompletedTransportField_norm_le K n ell hn R k g L hSu hBc u j)
  exact ⟨B,hE,hB,hEbd,hUnit⟩
#print axioms actualNativeEndpointHasItsAllOrderBudget

set_option maxHeartbeats 190000 in
theorem actualOriginalSignedAtomIsItsExactEndpointRead
    (H : ActualNativeBanachSmoothSignedAtom K n ell hn R k g)
    (hBc : ∀ (u : X) j, Continuous (actualCompletedDiskCoefficient n ell hn R k g H.L u j))
    (hRho : Continuous (fun a : D => g.disk_density.density a.val)) :
    H.value = originalSignedDiskIntegralCLM (fun a : D => g.disk_density.density a.val) hRho ∘
      compactPostcomposeMap H.ambient.scalar H.ambient.smooth.continuous ∘
      nativeCompletedEndpointField K n ell hn R k g H.L H.suPath hBc := by
  let E := nativeCompletedEndpointField K n ell hn R k g H.L H.suPath hBc
  let f : Z → ℝ := H.ambient.scalar
  let Q := originalSignedDiskIntegralCLM (fun a : D => g.disk_density.density a.val) hRho
  let J : C(D,Z) → C(D,ℝ) := compactPostcomposeMap f H.ambient.smooth.continuous
  funext u
  have hPoint (z : D) :
      E u z = fun j => (actualCompletedDiskHolonomy K n ell hn R k g H.L H.suPath u z j : Matrix2) :=
    funext fun j => nativeCompletedEndpointField_apply K n ell hn R k g H.L H.suPath hBc u z j
  have hrow : ((J (E u)) : D → ℝ) =
      fun z => f (fun j => (actualCompletedDiskHolonomy K n ell hn R k g H.L H.suPath u z j : Matrix2)) := by
    funext z
    change f (E u z) = _
    rw [hPoint z]
  change actualCompletedIntrinsicValue K n ell hn R k g H.L H.suPath H.ambient u = Q (J (E u))
  simp only [Q,originalSignedDiskIntegralCLM_apply,actualCompletedIntrinsicValue,hrow,f]
#print axioms actualOriginalSignedAtomIsItsExactEndpointRead

set_option maxHeartbeats 140000 in
theorem actualOriginalSignedAtomHasItsExactDiskData
    (H : ActualNativeBanachSmoothSignedAtom K n ell hn R k g) :
    (∀ (u : X) j, Continuous (actualCompletedDiskCoefficient n ell hn R k g H.L u j)) ∧
    Continuous (fun z : D => g.disk_density.density z.val) := by
  obtain ⟨hBase,hRho,_⟩ :=
    the_same_original_boundary_intrinsic_generator_has_its_actual_joint_coefficient_paths K g
  exact ⟨fun u j =>
    (hBase R j).add (actualAtomDiskSlice_continuous_after_fixed_path (H.L j u)),hRho⟩
#print axioms actualOriginalSignedAtomHasItsExactDiskData

set_option maxHeartbeats 200000 in
theorem the_original_signed_atom_has_its_uniform_all_order_budgets
    (H : ActualNativeBanachSmoothSignedAtom K n ell hn R k g) :
    ∀ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : X, ‖iteratedFDeriv ℝ d H.value u‖ ≤ B := by
  intro d
  let hDisk := actualOriginalSignedAtomHasItsExactDiskData K n ell hn R k g H
  exact scalarDerivativeBound_using_original_endpoint H.ambient.smooth
    (actualOriginalSignedAtomIsItsExactEndpointRead K n ell hn R k g H hDisk.1 hDisk.2)
    (actualNativeEndpointHasItsAllOrderBudget K n ell hn R k g H.L H.suPath hDisk.1)
    d

#print axioms originalJointPathsAllOrders

end RealSignedAtom

set_option maxHeartbeats 150000 in
example :
∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
    (k : ℕ) (g : IntrinsicGenerator K)
    (H : ActualNativeBanachSmoothSignedAtom K n ell hn R k g),
    ∀ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ u : BanachConfiguration K n ell hn.ne' R k, ‖iteratedFDeriv ℝ d H.value u‖ ≤ B := @the_original_signed_atom_has_its_uniform_all_order_budgets
#print axioms the_original_signed_atom_has_its_uniform_all_order_budgets
end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness

section CountableCatalogue

open scoped BigOperators ENNReal
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors
open private coefficient_divisorTransfer divisorTransferLinear divisorTransferLinear_bound from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors
open private actual_completion_extension_matches_original_banach_unique from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension

/-- A single diagonal weight for all orders. The first derivative is included
for every index, including zero; only higher order estimates have finite
exceptions. -/
private def actualAllOrderRefinement {K : Representative} (P : WeightedFamily K)
    (B : ℕ → ℕ → ℝ) (hB : ∀ i d, 0 ≤ B i d) : WeightedFamily K where
  generator := P.generator
  weight i := P.weight i + ∑ d ∈ Finset.range (i+2), B i d
  weight_pos i := add_pos_of_pos_of_nonneg (P.weight_pos i) <|
    Finset.sum_nonneg fun d _ => hB i d

private theorem actual_refinement_dominates_each_retained_order {K : Representative}
    (P : WeightedFamily K) (B : ℕ → ℕ → ℝ) (hB : ∀ i d, 0 ≤ B i d) :
    (∀ i, P.weight i ≤ (actualAllOrderRefinement P B hB).weight i) ∧
    ∀ i d, d ≤ i+1 → B i d ≤ (actualAllOrderRefinement P B hB).weight i := by
  constructor
  · intro i
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun d _ => hB i d)
  · intro i d hd
    have hi : d ∈ Finset.range (i+2) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun j _ => hB i j) hi).trans
      (le_add_of_nonneg_left (P.weight_pos i).le)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 300000 in
private theorem actualNormalizedAtomSeries
    {K : Representative} (Q : WeightedFamily K)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : ℕ → X → ℝ) (hs : ∀ i, ContDiff ℝ ∞ (h i))
    (B : ℕ → ℕ → ℝ) (hB : ∀ i d, 0 ≤ B i d)
    (hb : ∀ i d u, ‖iteratedFDeriv ℝ d (h i) u‖ ≤ B i d)
    (hW : ∀ i d, d ≤ i+1 → B i d ≤ Q.weight i) (q : Perturbation) :
    let F : X → ℝ := fun u => ∑' i, coefficient Q q i * h i u
    (∀ u, HasSum (fun i => coefficient Q q i * h i u) (F u)) ∧
    ContDiff ℝ ∞ F ∧
    (∀ (d : ℕ) u, HasSum (fun i => coefficient Q q i • iteratedFDeriv ℝ d (h i) u)
      (iteratedFDeriv ℝ d F u)) ∧
    LipschitzWith ⟨‖q‖,norm_nonneg q⟩ F := by
  intro F
  classical
  let f (i : ℕ) (u : X) := coefficient Q q i • h i u
  let v (d i : ℕ) : ℝ :=
    if d ≤ i+1 then ‖q i‖ else ‖coefficient Q q i‖ * B i d
  have hq : HasSum (fun i : ℕ => ‖q i‖) ‖q‖ := by
    simpa only [ENNReal.toReal_one,Real.rpow_one] using lp.hasSum_norm (p := (1 : ENNReal)) (by simp) q
  have hfv (i : ℕ) : ContDiff ℝ ∞ (f i) := (hs i).const_smul (coefficient Q q i)
  have hfD (d i : ℕ) (u : X) : iteratedFDeriv ℝ d (f i) u =
      coefficient Q q i • iteratedFDeriv ℝ d (h i) u :=
    iteratedFDeriv_const_smul_apply' ((hs i).contDiffAt.of_le (by simp))
  have hDel (i d : ℕ) (u : X) (hd : d ≤ i+1) :
      ‖iteratedFDeriv ℝ d (f i) u‖ ≤ ‖q i‖ := by
    rw [hfD,norm_smul]
    calc
      _ ≤ ‖coefficient Q q i‖ * Q.weight i :=
        mul_le_mul_of_nonneg_left ((hb i d u).trans (hW i d hd)) (norm_nonneg _)
      _ = ‖q i‖ := by
        simp only [coefficient,Real.norm_eq_abs,abs_div,abs_of_pos (Q.weight_pos i)]
        exact div_mul_cancel₀ _ (Q.weight_pos i).ne'
  have hv (d : ℕ) : Summable (v d) := by
    apply hq.summable.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop d] with i hi
    simp only [v,if_pos (show d ≤ i+1 by omega)]
  have hvs (d i : ℕ) (u : X) : ‖iteratedFDeriv ℝ d (f i) u‖ ≤ v d i := by
    by_cases hdi : d ≤ i+1
    · simpa only [v,if_pos hdi] using hDel i d u hdi
    · simp only [v,if_neg hdi,hfD,norm_smul]
      exact mul_le_mul_of_nonneg_left (hb i d u) (norm_nonneg _)
  have hEq : F = fun u => ∑' i, f i u := rfl
  have hF0 (u : X) : HasSum (fun i => coefficient Q q i * h i u) (F u) := by
    have b (i : ℕ) : ‖f i u‖ ≤ ‖q i‖ := by
      calc
        ‖f i u‖ = ‖iteratedFDeriv ℝ 0 (f i) u‖ := norm_iteratedFDeriv_zero.symm
        _ ≤ ‖q i‖ := hDel i 0 u (Nat.zero_le _)
    exact (Summable.of_norm_bounded hq.summable b).hasSum
  have hFC : ContDiff ℝ ∞ F := by
    rw [hEq]
    exact contDiff_tsum hfv (fun r _ => hv r) (fun r i u _ => hvs r i u)
  have hFD (d : ℕ) (u : X) : HasSum (fun i => iteratedFDeriv ℝ d (f i) u)
      (iteratedFDeriv ℝ d F u) := by
    rw [hEq, iteratedFDeriv_tsum_apply hfv (fun r _ => hv r) (fun r i u _ => hvs r i u) (by simp) u]
    exact (Summable.of_norm_bounded (hv d) fun i => hvs d i u).hasSum
  refine ⟨hF0,hFC,fun d u => ?_,?_⟩
  · simpa only [hfD] using hFD d u
  · apply lipschitzWith_of_nnnorm_fderiv_le (hFC.differentiable (by simp))
    intro u
    change ‖fderiv ℝ F u‖ ≤ ‖q‖
    rw [← norm_iteratedFDeriv_one F]
    exact (hFD 1 u).norm_le_of_bounded hq (fun i => hDel i 1 u (by omega))

set_option maxHeartbeats 250000 in
private theorem actualCountableSignedCatalogueHasItsOriginalAtomsAndDivisors
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (hk : 3 ≤ k) (P : WeightedFamily K) :
    let X := BanachConfiguration K n ell hn.ne' R k
    ∃ (Q : WeightedFamily K)
      (H : ∀ i : ℕ, ActualNativeBanachSmoothSignedAtom K n ell hn R k (P.generator i))
      (B : ℕ → ℕ → ℝ) (T : Perturbation →L[ℝ] Perturbation),
      Q.generator = P.generator ∧
      (∀ i, P.weight i ≤ Q.weight i) ∧
      (∀ (i d : ℕ) (u : X), 0 ≤ B i d ∧
        ‖iteratedFDeriv ℝ d (H i).value u‖ ≤ B i d ∧ (d ≤ i+1 → B i d ≤ Q.weight i)) ∧
      ∀ q : Perturbation, ‖T q‖ ≤ ‖q‖ ∧
        ∀ i, coefficient P (T q) i = coefficient Q q i := by
  intro X
  classical
  let H (i : ℕ) := Classical.choice
    (the_same_original_signed_disk_atom_has_its_actual_Banach_smooth_scalar K n ell hn R k hk
      (P.generator i))
  have hAtom (i d : ℕ) : ∃ b : ℝ, 0 ≤ b ∧ ∀ u : X,
      ‖iteratedFDeriv ℝ d (H i).value u‖ ≤ b :=
    the_original_signed_atom_has_its_uniform_all_order_budgets K n ell hn R k (P.generator i) (H i) d
  choose B hB hU using hAtom
  let Q := actualAllOrderRefinement P B hB
  have hGen : Q.generator = P.generator := rfl
  obtain ⟨hP,hW⟩ := actual_refinement_dominates_each_retained_order P B hB
  let T := divisorTransfer P Q hP
  have hT (q : Perturbation) (i : ℕ) : coefficient P (T q) i = coefficient Q q i :=
    coefficient_divisorTransfer P Q hP q i
  have hTnorm (q : Perturbation) : ‖T q‖ ≤ ‖q‖ :=
    calc
      ‖T q‖ = ‖divisorTransferLinear P Q hP q‖ := rfl
      _ ≤ ‖q‖ := by simpa only [one_mul] using divisorTransferLinear_bound P Q hP q
  exact ⟨Q,H,B,T,hGen,hP,fun i d u => ⟨hB i d,hU i d u,hW i d⟩,
    fun q => ⟨hTnorm q,hT q⟩⟩
#print axioms actualCountableSignedCatalogueHasItsOriginalAtomsAndDivisors

set_option maxHeartbeats 140000 in
private theorem actualCountableSignedSeriesReadsItsOriginalCore
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (P Q : WeightedFamily K)
    (H : ∀ i : ℕ, ActualNativeBanachSmoothSignedAtom K n ell hn R k (P.generator i))
    (hGen : Q.generator = P.generator)
    (q : Perturbation) (a : Core K n ell hn.ne' R k) :
    (∑' i, coefficient Q q i * (H i).value (coreToBanach K n ell hn.ne' R k a)) =
      coreValue K n ell hn.ne' R k Q q a := by
  change (∑' i, coefficient Q q i * (H i).value (coreToBanach K n ell hn.ne' R k a)) =
    ∑' i, seriesTerm Q q (coreConnection R a.val) i
  exact tsum_congr fun i =>
    calc
      coefficient Q q i * (H i).value (coreToBanach K n ell hn.ne' R k a) =
          coefficient Q q i * intrinsicValue (P.generator i) (coreConnection R a.val) :=
        congrArg (fun x : ℝ => coefficient Q q i * x) ((H i).core_read a)
      _ = seriesTerm Q q (coreConnection R a.val) i := by simp only [seriesTerm,hGen]

#print axioms actualCountableSignedSeriesReadsItsOriginalCore

set_option maxHeartbeats 230000 in
private theorem actualCountableSignedSeriesHasItsTwoExactNativeExtensions
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (Q : WeightedFamily K)
    (F : Perturbation → BanachConfiguration K n ell hn.ne' R k → ℝ)
    (hF : ∀ q, UniformContinuous (F q))
    (hCore : ∀ q a, F q (coreToBanach K n ell hn.ne' R k a) =
      coreValue K n ell hn.ne' R k Q q a) :
    ∃ (hS : SobolevExtensionGoal K n ell hn.ne' R k Q)
      (hB₀ : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q),
      (∀ q, banachPerturbationValue K n ell hn.ne' R k Q hB₀ q = F q) ∧
      ∀ (q : Perturbation) (a : Configuration K n ell hn.ne' R k),
        banachPerturbationValue K n ell hn.ne' R k Q hB₀ q
            (completionToBanach K n ell hn.ne' R k a) =
          realizedValue K n ell hn.ne' R k Q hS q a := by
  have hS : SobolevExtensionGoal K n ell hn.ne' R k Q := by
    intro q
    have hSame : F q ∘ coreToBanach K n ell hn.ne' R k =
        coreValue K n ell hn.ne' R k Q q := funext (hCore q)
    exact (congrArg (fun g : Core K n ell hn.ne' R k → ℝ => UniformContinuous g) hSame).mp
      ((hF q).comp (coreToBanach_isometry K n ell hn.ne' R k).uniformContinuous)
  have hM : BanachModelComparisonGoal K n ell hn.ne' R k :=
    the_original_boundary_sobolev_completion_is_its_actual_banach_model K n ell hn.ne' R k
  obtain ⟨hB₀,hMatch⟩ :=
    actual_completion_extension_matches_original_banach_unique K n ell hn.ne' R k hM Q hS
  refine ⟨hS,hB₀,?_,hMatch⟩
  intro q
  let coreSpec (f : BanachConfiguration K n ell hn.ne' R k → ℝ) :=
    Continuous f ∧ ∀ a : Core K n ell hn.ne' R k,
      f (coreToBanach K n ell hn.ne' R k a) = coreValue K n ell hn.ne' R k Q q a
  have hUnique : ∃! f, coreSpec f := hB₀ q
  have hp₁ : coreSpec (banachPerturbationValue K n ell hn.ne' R k Q hB₀ q) :=
    Classical.choose_spec (hB₀ q).exists
  have hp₂ : coreSpec (F q) := ⟨(hF q).continuous,hCore q⟩
  exact hUnique.unique hp₁ hp₂

#print axioms actualCountableSignedSeriesHasItsTwoExactNativeExtensions

set_option maxHeartbeats 90000 in
private theorem actualAnalyticReadingsAreStableUnderFunctionEquality
    {K : Representative} (Q : WeightedFamily K)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : ℕ → X → ℝ) (q : Perturbation) {F f : X → ℝ} (he : f = F)
    (hF : (∀ u, HasSum (fun i => coefficient Q q i * h i u) (F u)) ∧
      ContDiff ℝ ∞ F ∧
      (∀ (d : ℕ) u, HasSum (fun i => coefficient Q q i • iteratedFDeriv ℝ d (h i) u)
        (iteratedFDeriv ℝ d F u)) ∧ LipschitzWith ⟨‖q‖,norm_nonneg q⟩ F) :
    (∀ u, HasSum (fun i => coefficient Q q i * h i u) (f u)) ∧
      ContDiff ℝ ∞ f ∧
      (∀ (d : ℕ) u, HasSum (fun i => coefficient Q q i • iteratedFDeriv ℝ d (h i) u)
        (iteratedFDeriv ℝ d f u)) := by
  subst f
  exact ⟨hF.1,hF.2.1,hF.2.2.1⟩

#print axioms actualAnalyticReadingsAreStableUnderFunctionEquality

set_option maxHeartbeats 90000 in
private theorem actualCountableSignedSeriesExactPhysicalWeightChange
    {K : Representative} (P Q : WeightedFamily K)
    (T : Perturbation →L[ℝ] Perturbation)
    (hGen : Q.generator = P.generator)
    (hT : ∀ q : Perturbation, ∀ i : ℕ, coefficient P (T q) i = coefficient Q q i)
    (q : Perturbation) (A : SmoothConnection K) :
    seriesValue Q q A = seriesValue P (T q) A := by
  change (∑' i, seriesTerm Q q A i) = ∑' i, seriesTerm P (T q) A i
  exact tsum_congr fun i =>
    calc
      seriesTerm Q q A i = coefficient Q q i * intrinsicValue (P.generator i) A :=
        congrArg (fun g : IntrinsicGenerator K => coefficient Q q i * intrinsicValue g A)
          (congrFun hGen i)
      _ = seriesTerm P (T q) A i :=
        congrArg (fun c : ℝ => c * intrinsicValue (P.generator i) A) (hT q i).symm

#print axioms actualCountableSignedSeriesExactPhysicalWeightChange

-- Narrow diagnostic only. Stop before the original whole assembly; the frozen
-- public type is retained below as a proposition, not represented as a proof.
section ConcreteNormalizedNative
variable (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
  (R : SmoothConnection K) (k : ℕ) (P Q : WeightedFamily K)
local notation "XB" => BanachConfiguration K n ell hn.ne' R k
variable (H : ∀ i : ℕ, ActualNativeBanachSmoothSignedAtom K n ell hn R k (P.generator i))

private abbrev scopedActualNormalizedNativeValue (q : Perturbation) (u : XB) : ℝ :=
  ∑' i, coefficient Q q i * (H i).value u

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 140000 in
private theorem scopedActualNormalizedNativeUniform
  (B : ℕ → ℕ → ℝ) (hB : ∀ i d, 0 ≤ B i d)
  (hU : ∀ (i d : ℕ) (u : XB), ‖iteratedFDeriv ℝ d (H i).value u‖ ≤ B i d)
  (hW : ∀ i d, d ≤ i+1 → B i d ≤ Q.weight i)
  (q : Perturbation) :
    UniformContinuous (scopedActualNormalizedNativeValue K n ell hn R k P Q H q) :=
  (actualNormalizedAtomSeries Q (X := XB) (fun i => (H i).value)
    (fun i => (H i).smooth) B hB hU hW q).2.2.2.uniformContinuous

#print axioms scopedActualNormalizedNativeUniform

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 155000 in
private theorem scopedActualNativeNormalizedAnalyticTransport
  (B : ℕ → ℕ → ℝ) (hB : ∀ i d, 0 ≤ B i d)
  (hU : ∀ (i d : ℕ) (u : XB), ‖iteratedFDeriv ℝ d (H i).value u‖ ≤ B i d)
  (hW : ∀ i d, d ≤ i+1 → B i d ≤ Q.weight i)
  (q : Perturbation)
    (f : XB → ℝ)
    (he : f = scopedActualNormalizedNativeValue K n ell hn R k P Q H q) :
    (∀ u, HasSum (fun i => coefficient Q q i * (H i).value u) (f u)) ∧
    ContDiff ℝ ∞ f ∧
    (∀ (d : ℕ) (u : XB), HasSum
      (fun i => coefficient Q q i • iteratedFDeriv ℝ d (H i).value u)
      (iteratedFDeriv ℝ d f u)) :=
  actualAnalyticReadingsAreStableUnderFunctionEquality Q (X := XB) (fun i => (H i).value)
    q he (actualNormalizedAtomSeries Q (X := XB) (fun i => (H i).value)
      (fun i => (H i).smooth) B hB hU hW q)

#print axioms scopedActualNativeNormalizedAnalyticTransport

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 135000 in
private theorem scopedActualNativePhysicalAttachment
    (q : Perturbation) (T : Perturbation →L[ℝ] Perturbation)
    (hGen : Q.generator = P.generator)
    (hT : ∀ q i, coefficient P (T q) i = coefficient Q q i)
    (f : XB → ℝ) (he : f = scopedActualNormalizedNativeValue K n ell hn R k P Q H q)
    (a : Core K n ell hn.ne' R k) :
    f (coreToBanach K n ell hn.ne' R k a) =
      seriesValue P (T q) (coreConnection R a.val) := by
  have hap :
      f (coreToBanach K n ell hn.ne' R k a) =
        scopedActualNormalizedNativeValue K n ell hn R k P Q H q
          (coreToBanach K n ell hn.ne' R k a) :=
    congrFun he (coreToBanach K n ell hn.ne' R k a)
  have hr :
      scopedActualNormalizedNativeValue K n ell hn R k P Q H q
          (coreToBanach K n ell hn.ne' R k a) =
        seriesValue Q q (coreConnection R a.val) :=
    actualCountableSignedSeriesReadsItsOriginalCore K n ell hn R k P Q H hGen q a
  exact hap.trans (hr.trans
    (actualCountableSignedSeriesExactPhysicalWeightChange P Q T hGen hT q (coreConnection R a.val)))

#print axioms scopedActualNativePhysicalAttachment

end ConcreteNormalizedNative

-- Stage-only: the paired original extension applied to the exact normalized
-- native function, separated from the terminal existential and conjunction pack.
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 195000 in
private theorem scopedOriginalNativeExtensionsForItsNormalizedFunction
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (P Q : WeightedFamily K)
    (H : ∀ i : ℕ, ActualNativeBanachSmoothSignedAtom K n ell hn R k (P.generator i))
    (B : ℕ → ℕ → ℝ)
    (hGen : Q.generator = P.generator) (hB : ∀ i d, 0 ≤ B i d)
    (hU : ∀ (i d : ℕ) (u : BanachConfiguration K n ell hn.ne' R k),
      ‖iteratedFDeriv ℝ d (H i).value u‖ ≤ B i d)
    (hW : ∀ i d, d ≤ i+1 → B i d ≤ Q.weight i) :
    ∃ (hS : SobolevExtensionGoal K n ell hn.ne' R k Q)
      (hB₀ : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q),
      (∀ q, banachPerturbationValue K n ell hn.ne' R k Q hB₀ q =
        scopedActualNormalizedNativeValue K n ell hn R k P Q H q) ∧
      ∀ (q : Perturbation) (a : Configuration K n ell hn.ne' R k),
        banachPerturbationValue K n ell hn.ne' R k Q hB₀ q
            (completionToBanach K n ell hn.ne' R k a) =
          realizedValue K n ell hn.ne' R k Q hS q a :=
  @actualCountableSignedSeriesHasItsTwoExactNativeExtensions K n ell hn R k Q
    (scopedActualNormalizedNativeValue K n ell hn R k P Q H)
    (@scopedActualNormalizedNativeUniform K n ell hn R k P Q H B hB hU hW)
    (@actualCountableSignedSeriesReadsItsOriginalCore K n ell hn R k P Q H hGen)

#print axioms scopedOriginalNativeExtensionsForItsNormalizedFunction

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 155000 in
private theorem scopedOriginalNativeNormalizedPerCoefficientRead
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (P Q : WeightedFamily K)
    (H : ∀ i : ℕ, ActualNativeBanachSmoothSignedAtom K n ell hn R k (P.generator i))
    (B : ℕ → ℕ → ℝ) (T : Perturbation →L[ℝ] Perturbation)
    (hGen : Q.generator = P.generator) (hB : ∀ i d, 0 ≤ B i d)
    (hU : ∀ (i d : ℕ) (u : BanachConfiguration K n ell hn.ne' R k),
      ‖iteratedFDeriv ℝ d (H i).value u‖ ≤ B i d)
    (hW : ∀ i d, d ≤ i+1 → B i d ≤ Q.weight i)
    (hT : ∀ q i, coefficient P (T q) i = coefficient Q q i)
    (hS : SobolevExtensionGoal K n ell hn.ne' R k Q)
    (hB₀ : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q)
    (q : Perturbation)
    (he : banachPerturbationValue K n ell hn.ne' R k Q hB₀ q =
      scopedActualNormalizedNativeValue K n ell hn R k P Q H q)
    (hMatch : ∀ a : Configuration K n ell hn.ne' R k,
      banachPerturbationValue K n ell hn.ne' R k Q hB₀ q
          (completionToBanach K n ell hn.ne' R k a) =
        realizedValue K n ell hn.ne' R k Q hS q a) :
    let X := BanachConfiguration K n ell hn.ne' R k
    let f : X → ℝ := banachPerturbationValue K n ell hn.ne' R k Q hB₀ q
    (∀ u : X, HasSum (fun i => coefficient Q q i * (H i).value u) (f u)) ∧
    ContDiff ℝ ∞ f ∧
    (∀ (d : ℕ) (u : X),
      HasSum (fun i => coefficient Q q i • iteratedFDeriv ℝ d (H i).value u)
        (iteratedFDeriv ℝ d f u)) ∧
    (∀ a : Core K n ell hn.ne' R k,
      f (coreToBanach K n ell hn.ne' R k a) = seriesValue P (T q) (coreConnection R a.val)) ∧
    (∀ a : Configuration K n ell hn.ne' R k,
      f (completionToBanach K n ell hn.ne' R k a) = realizedValue K n ell hn.ne' R k Q hS q a) := by
  let ff := banachPerturbationValue K n ell hn.ne' R k Q hB₀ q
  let analytic := @scopedActualNativeNormalizedAnalyticTransport K n ell hn R k P Q H B hB hU hW q ff he
  let physical := @scopedActualNativePhysicalAttachment K n ell hn R k P Q H q T hGen hT ff he
  exact ⟨analytic.1,analytic.2.1,analytic.2.2,physical,hMatch⟩

#print axioms scopedOriginalNativeNormalizedPerCoefficientRead

-- The proof-only pack is abstract in every physical predicate.  No native
-- typeclass search or large concrete dependent case motive occurs here.
private theorem originalAbstractPairWitnessPack
    {S V : Prop} {A : Type*}
    (R₁ : V → A → Prop) (R₂ : S → V → A → Prop) (Out : S → V → A → Prop)
    (hs : ∃ (s : S) (v : V), (∀ a, R₁ v a) ∧ ∀ a, R₂ s v a)
    (read : ∀ (s : S) (v : V) (a : A), R₁ v a → R₂ s v a → Out s v a) :
    ∃ (s : S) (v : V), ∀ a, Out s v a :=
  hs.imp fun s h => h.imp fun v both a => read s v a (both.1 a) (both.2 a)

private theorem originalAbstractCatalogueWitnessPack
    {W H C T : Type*} (S E : W → Prop)
    (R₁ R₂ : W → Prop) (R₃ : W → H → C → Prop) (R₄ : W → T → Prop)
    (Out : (w : W) → H → T → S w → E w → Prop)
    (data : ∃ (w : W) (h : H) (c : C) (t : T),
      R₁ w ∧ R₂ w ∧ R₃ w h c ∧ R₄ w t)
    (read : ∀ w h c t, R₁ w → R₂ w → R₃ w h c → R₄ w t →
      ∃ (s : S w) (e : E w), Out w h t s e) :
    ∃ (w : W) (h : H) (c : C) (t : T) (s : S w) (e : E w),
      R₁ w ∧ R₂ w ∧ R₃ w h c ∧ R₄ w t ∧ Out w h t s e :=
  data.imp fun w hw =>
    hw.imp fun h hh =>
      hh.imp fun c hc =>
        hc.imp fun t facts =>
          (read w h c t facts.1 facts.2.1 facts.2.2.1 facts.2.2.2).imp fun s hs =>
            hs.imp fun e ho => ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2,ho⟩

private def originalNativeOneCoefficientOutput
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (P Q : WeightedFamily K)
    (H : ∀ i : ℕ, ActualNativeBanachSmoothSignedAtom K n ell hn R k (P.generator i))
    (T : Perturbation →L[ℝ] Perturbation)
    (hS : SobolevExtensionGoal K n ell hn.ne' R k Q)
    (hB₀ : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q)
    (q : Perturbation) : Prop :=
    let X := BanachConfiguration K n ell hn.ne' R k
    let f : X → ℝ := banachPerturbationValue K n ell hn.ne' R k Q hB₀ q
    (∀ u : X, HasSum (fun i => coefficient Q q i * (H i).value u) (f u)) ∧
    ContDiff ℝ ∞ f ∧
    (∀ (d : ℕ) (u : X),
      HasSum (fun i => coefficient Q q i • iteratedFDeriv ℝ d (H i).value u)
        (iteratedFDeriv ℝ d f u)) ∧
    (∀ a : Core K n ell hn.ne' R k,
      f (coreToBanach K n ell hn.ne' R k a) = seriesValue P (T q) (coreConnection R a.val)) ∧
    (∀ a : Configuration K n ell hn.ne' R k,
      f (completionToBanach K n ell hn.ne' R k a) = realizedValue K n ell hn.ne' R k Q hS q a)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 220000 in
private theorem actualCountableSignedSeriesHasItsNativeCompletionAgreement
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (P Q : WeightedFamily K)
    (H : ∀ i : ℕ, ActualNativeBanachSmoothSignedAtom K n ell hn R k (P.generator i))
    (B : ℕ → ℕ → ℝ) (T : Perturbation →L[ℝ] Perturbation)
    (hGen : Q.generator = P.generator) (hB : ∀ i d, 0 ≤ B i d)
    (hU : ∀ (i d : ℕ) (u : BanachConfiguration K n ell hn.ne' R k),
      ‖iteratedFDeriv ℝ d (H i).value u‖ ≤ B i d)
    (hW : ∀ i d, d ≤ i+1 → B i d ≤ Q.weight i)
    (hT : ∀ q : Perturbation, ∀ i : ℕ, coefficient P (T q) i = coefficient Q q i) :
    ∃ (hS : SobolevExtensionGoal K n ell hn.ne' R k Q)
      (hB₀ : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q),
      ∀ q, originalNativeOneCoefficientOutput K n ell hn R k P Q H T hS hB₀ q :=
  @originalAbstractPairWitnessPack
    (SobolevExtensionGoal K n ell hn.ne' R k Q)
    (BanachPerturbationExtensionGoal K n ell hn.ne' R k Q) Perturbation
    (fun h q => banachPerturbationValue K n ell hn.ne' R k Q h q =
      scopedActualNormalizedNativeValue K n ell hn R k P Q H q)
    (fun s h q => ∀ a : Configuration K n ell hn.ne' R k,
      banachPerturbationValue K n ell hn.ne' R k Q h q
          (completionToBanach K n ell hn.ne' R k a) =
        realizedValue K n ell hn.ne' R k Q s q a)
    (originalNativeOneCoefficientOutput K n ell hn R k P Q H T)
    (@scopedOriginalNativeExtensionsForItsNormalizedFunction K n ell hn R k P Q H B hGen hB hU hW)
    (@scopedOriginalNativeNormalizedPerCoefficientRead K n ell hn R k P Q H B T hGen hB hU hW hT)

#print axioms actualCountableSignedSeriesHasItsNativeCompletionAgreement

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 250000 in
private theorem actualWholeCatalogueWithNamedNativePayload :
∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ), 3 ≤ k →
    ∀ P : WeightedFamily K,
    let X := BanachConfiguration K n ell hn.ne' R k
    ∃ (Q : WeightedFamily K)
      (H : ∀ i : ℕ, ActualNativeBanachSmoothSignedAtom K n ell hn R k (P.generator i))
      (B : ℕ → ℕ → ℝ)
      (T : Perturbation →L[ℝ] Perturbation)
      (hS : SobolevExtensionGoal K n ell hn.ne' R k Q)
      (hB : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q),
      Q.generator = P.generator ∧
      (∀ i : ℕ, P.weight i ≤ Q.weight i) ∧
      (∀ (i d : ℕ) (u : X), 0 ≤ B i d ∧
        ‖iteratedFDeriv ℝ d (H i).value u‖ ≤ B i d ∧ (d ≤ i+1 → B i d ≤ Q.weight i)) ∧
      (∀ q : Perturbation, ‖T q‖ ≤ ‖q‖ ∧
        ∀ i : ℕ, coefficient P (T q) i = coefficient Q q i) ∧
      ∀ q : Perturbation,
        originalNativeOneCoefficientOutput K n ell hn R k P Q H T hS hB q := by
  intro K n ell hn R k hk P X
  refine @originalAbstractCatalogueWitnessPack
    (WeightedFamily K)
    (∀ i : ℕ, ActualNativeBanachSmoothSignedAtom K n ell hn R k (P.generator i))
    (ℕ → ℕ → ℝ) (Perturbation →L[ℝ] Perturbation)
    (fun Q => SobolevExtensionGoal K n ell hn.ne' R k Q)
    (fun Q => BanachPerturbationExtensionGoal K n ell hn.ne' R k Q)
    (fun Q => Q.generator = P.generator)
    (fun Q => ∀ i : ℕ, P.weight i ≤ Q.weight i)
    (fun Q H B => ∀ (i d : ℕ) (u : X), 0 ≤ B i d ∧
      ‖iteratedFDeriv ℝ d (H i).value u‖ ≤ B i d ∧ (d ≤ i+1 → B i d ≤ Q.weight i))
    (fun Q T => ∀ q : Perturbation, ‖T q‖ ≤ ‖q‖ ∧
      ∀ i : ℕ, coefficient P (T q) i = coefficient Q q i)
    (fun Q H T hS hB => ∀ q, originalNativeOneCoefficientOutput K n ell hn R k P Q H T hS hB q)
    (actualCountableSignedCatalogueHasItsOriginalAtomsAndDivisors K n ell hn R k hk P) ?_
  intro Q H B T hGen _ hBounds hT
  exact actualCountableSignedSeriesHasItsNativeCompletionAgreement K n ell hn R k P Q H B T hGen
    (fun i d => (hBounds i d (0 : X)).1)
    (fun i d u => (hBounds i d u).2.1)
    (fun i d hd => (hBounds i d (0 : X)).2.2 hd)
    (fun q => (hT q).2)

#print axioms actualWholeCatalogueWithNamedNativePayload

set_option maxHeartbeats 210000 in
theorem the_same_original_countable_catalogue_has_its_all_order_Banach_realization :
∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ), 3 ≤ k →
    ∀ P : WeightedFamily K,
    let X := BanachConfiguration K n ell hn.ne' R k
    ∃ (Q : WeightedFamily K)
      (H : ∀ i : ℕ, ActualNativeBanachSmoothSignedAtom K n ell hn R k (P.generator i))
      (B : ℕ → ℕ → ℝ)
      (T : Perturbation →L[ℝ] Perturbation)
      (hS : SobolevExtensionGoal K n ell hn.ne' R k Q)
      (hB : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q),
      Q.generator = P.generator ∧
      (∀ i : ℕ, P.weight i ≤ Q.weight i) ∧
      (∀ (i d : ℕ) (u : X), 0 ≤ B i d ∧
        ‖iteratedFDeriv ℝ d (H i).value u‖ ≤ B i d ∧ (d ≤ i+1 → B i d ≤ Q.weight i)) ∧
      (∀ q : Perturbation, ‖T q‖ ≤ ‖q‖ ∧
        ∀ i : ℕ, coefficient P (T q) i = coefficient Q q i) ∧
      ∀ q : Perturbation,
        let f : X → ℝ := banachPerturbationValue K n ell hn.ne' R k Q hB q
        (∀ u : X, HasSum (fun i => coefficient Q q i * (H i).value u) (f u)) ∧
        ContDiff ℝ ∞ f ∧
        (∀ (d : ℕ) (u : X),
          HasSum (fun i => coefficient Q q i • iteratedFDeriv ℝ d (H i).value u)
            (iteratedFDeriv ℝ d f u)) ∧
        (∀ a : Core K n ell hn.ne' R k,
          f (coreToBanach K n ell hn.ne' R k a) = seriesValue P (T q) (coreConnection R a.val)) ∧
        (∀ a : Configuration K n ell hn.ne' R k,
          f (completionToBanach K n ell hn.ne' R k a) = realizedValue K n ell hn.ne' R k Q hS q a) :=
  @actualWholeCatalogueWithNamedNativePayload

#print axioms actualNormalizedAtomSeries
#print axioms the_same_original_countable_catalogue_has_its_all_order_Banach_realization
end CountableCatalogue

open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth in
set_option maxHeartbeats 180000 in
example :
∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ), 3 ≤ k →
    ∀ P : WeightedFamily K,
    let X := BanachConfiguration K n ell hn.ne' R k
    ∃ (Q : WeightedFamily K)
      (H : ∀ i : ℕ, ActualNativeBanachSmoothSignedAtom K n ell hn R k (P.generator i))
      (B : ℕ → ℕ → ℝ)
      (T : Perturbation →L[ℝ] Perturbation)
      (hS : SobolevExtensionGoal K n ell hn.ne' R k Q)
      (hB : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q),
      Q.generator = P.generator ∧
      (∀ i : ℕ, P.weight i ≤ Q.weight i) ∧
      (∀ (i d : ℕ) (u : X), 0 ≤ B i d ∧
        ‖iteratedFDeriv ℝ d (H i).value u‖ ≤ B i d ∧ (d ≤ i+1 → B i d ≤ Q.weight i)) ∧
      (∀ q : Perturbation, ‖T q‖ ≤ ‖q‖ ∧
        ∀ i : ℕ, coefficient P (T q) i = coefficient Q q i) ∧
      ∀ q : Perturbation,
        let f : X → ℝ := banachPerturbationValue K n ell hn.ne' R k Q hB q
        (∀ u : X, HasSum (fun i => coefficient Q q i * (H i).value u) (f u)) ∧
        ContDiff ℝ ∞ f ∧
        (∀ (d : ℕ) (u : X),
          HasSum (fun i => coefficient Q q i • iteratedFDeriv ℝ d (H i).value u)
            (iteratedFDeriv ℝ d f u)) ∧
        (∀ a : Core K n ell hn.ne' R k,
          f (coreToBanach K n ell hn.ne' R k a) = seriesValue P (T q) (coreConnection R a.val)) ∧
        (∀ a : Configuration K n ell hn.ne' R k,
          f (completionToBanach K n ell hn.ne' R k a) = realizedValue K n ell hn.ne' R k Q hS q a) := @the_same_original_countable_catalogue_has_its_all_order_Banach_realization
end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness
