import KnotHolonomy.ProofExecution20261113.OriginalTargetHasItsUnconditionalNativeChernSimons
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Function MeasureTheory Filter
open scoped Topology ContDiff
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open FloerPerturbations FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetPerturbedFunctionalHasItsActualBanachSmoothness

universe u

private theorem orderOneNativeSumToFrechet
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (V : ℕ → X → ℝ) (D : ℕ → X → X →L[ℝ] ℝ) (w : ℕ → ℝ)
    (U : X → ℝ) (x : X)
    (hD : ∀ i, HasFDerivAt (V i) (D i x) x)
    (hs : HasSum (fun i => w i • iteratedFDeriv ℝ 1 (V i) x)
      (iteratedFDeriv ℝ 1 U x)) :
    HasSum (fun i => w i • D i x) (fderiv ℝ U x) := by
  let e := continuousMultilinearCurryFin1 ℝ X ℝ
  let E := e.toContinuousLinearEquiv.toContinuousLinearMap
  have he (g : X → ℝ) : E (iteratedFDeriv ℝ 1 g x) = fderiv ℝ g x := by
    ext v
    change e (iteratedFDeriv ℝ 1 g x) v = fderiv ℝ g x v
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply] <;> rfl
  have hv (i : ℕ) : E (w i • iteratedFDeriv ℝ 1 (V i) x) = w i • D i x := by
    rw [map_smul, he, (hD i).fderiv]
  have h := E.hasSum hs
  rw [he] at h
  exact (funext hv) ▸ h

private theorem readFrechetSeriesOnActualDirection
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : ℕ → X →L[ℝ] ℝ) (w : ℕ → ℝ) (F : X →L[ℝ] ℝ) (v : X)
    (hs : HasSum (fun i => w i • D i) F) :
    HasSum (fun i => w i * D i v) (F v) := by
  simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    using (ContinuousLinearMap.apply ℝ ℝ v).hasSum hs

private theorem exactTwiceScalarFrechet
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {cs U : X → ℝ} {x : X} {DC DP : X →L[ℝ] ℝ}
    (hcs : HasFDerivAt cs DC x) (hU : HasFDerivAt U DP x) :
    HasFDerivAt (fun a => cs a + 2 * U a) (DC + (2 : ℝ) • DP) x := by
  change HasFDerivAt (cs + (fun a : X => (2 : ℝ) * U a))
    (DC + (2 : ℝ) • DP) x
  exact hcs.add (hU.const_mul (2 : ℝ))


private theorem actualScalarHasSumCongruence (f g : ℕ → ℝ) (r : ℝ)
    (h : ∀ i : ℕ, f i = g i) (hs : HasSum f r) : HasSum g r :=
  (funext h) ▸ hs

set_option maxHeartbeats 250000 in
private theorem nativeSignedDiskSeriesFromItsActualOperatorSum
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K) (k : ℕ)
    (P Q : WeightedFamily K)
    (H : ∀ i : ℕ, ActualNativeBanachSmoothSignedAtom K n ell hn R k (P.generator i))
    (q : Perturbation) (U : BanachConfiguration K n ell hn.ne' R k → ℝ)
    (x v : BanachConfiguration K n ell hn.ne' R k)
    (h : HasSum (fun i => coefficient Q q i • (H i).derivative x) (fderiv ℝ U x)) :
    HasSum (fun i => coefficient Q q i * (∫ z : ℂ,
      actualSignedDiskRow (fun a => (P.generator i).disk_density.density a.val)
        (fun a => actualCompletedIntrinsicDerivativeRow K n ell hn R k (P.generator i)
          (H i).L (H i).suPath (H i).ambient x a v) z)) (fderiv ℝ U x v) := by
  let f : ℕ → ℝ := fun i => coefficient Q q i * (H i).derivative x v
  let g : ℕ → ℝ := fun i => coefficient Q q i * (∫ z : ℂ,
      actualSignedDiskRow (fun a => (P.generator i).disk_density.density a.val)
        (fun a => actualCompletedIntrinsicDerivativeRow K n ell hn R k (P.generator i)
          (H i).L (H i).suPath (H i).ambient x a v) z)
  have hSum : HasSum f (fderiv ℝ U x v) :=
    readFrechetSeriesOnActualDirection (fun i => (H i).derivative x)
      (coefficient Q q) (fderiv ℝ U x) v h
  have hSame (i : ℕ) : f i = g i :=
    congrArg (fun y : ℝ => coefficient Q q i * y) ((H i).derivative_signed_read x v)
  exact actualScalarHasSumCongruence f g (fderiv ℝ U x v) hSame hSum

set_option maxHeartbeats 480000 in
theorem the_same_original_target_perturbed_functional_has_its_actual_banach_smoothness :
  ∀ (s : TargetSetup) (P : WeightedFamily s.x.representative),
    let X := s.BanachSpace
    let K := s.x.representative
    let R := targetReference s.x
    let hpos : 0 < (s.degree : ℝ) := by exact_mod_cast s.degree_pos
    let j := coreToBanach K s.degree s.exponent s.degree_ne_zero R s.order
    let jB := completionToBanach K s.degree s.exponent s.degree_ne_zero R s.order
    ∃ (Q : WeightedFamily K)
      (H : ∀ i : ℕ, ActualNativeBanachSmoothSignedAtom K s.degree s.exponent hpos R s.order (P.generator i))
      (T : Perturbation →L[ℝ] Perturbation)
      (hS : SobolevExtensionGoal K s.degree s.exponent s.degree_ne_zero R s.order Q)
      (hB : BanachPerturbationExtensionGoal K s.degree s.exponent s.degree_ne_zero R s.order Q)
      (M : X →L[ℝ] X →L[ℝ] ℝ) (C : CubicForm X)
      (hcs : ChernSimonsRealizationGoal K s.degree s.exponent s.degree_ne_zero R s.order),
      let cs : X → ℝ := chernSimonsValue K s.degree s.exponent s.degree_ne_zero R s.order hcs
      Q.generator = P.generator ∧
      (∀ i : ℕ, P.weight i ≤ Q.weight i) ∧
      (∀ q : Perturbation, ‖T q‖ ≤ ‖q‖ ∧
        ∀ i : ℕ, coefficient P (T q) i = coefficient Q q i) ∧
      (∀ x : X, cs x = -(1 / (4 * Real.pi ^ 2)) *
        (M x x + (2 / 3 : ℝ) * C ![x,x,x])) ∧
      FunctionalSmoothnessGoal K s.degree s.exponent s.degree_ne_zero R s.order Q hB hcs ∧
      ∀ q : Perturbation,
        let U : X → ℝ := banachPerturbationValue K s.degree s.exponent s.degree_ne_zero R s.order Q hB q
        let F : X → ℝ := perturbedFunctional K s.degree s.exponent s.degree_ne_zero R s.order Q hB hcs q
        (∀ a : Core K s.degree s.exponent s.degree_ne_zero R s.order, F (j a) =
          coreChernSimons K s.degree s.exponent s.degree_ne_zero R s.order a + 2 * seriesValue P (T q) (coreConnection R a.val)) ∧
        (∀ a : Configuration K s.degree s.exponent s.degree_ne_zero R s.order, F (jB a) =
          cs (jB a) + 2 * realizedValue K s.degree s.exponent s.degree_ne_zero R s.order Q hS q a) ∧
        (∀ x : X, HasFDerivAt F (fderiv ℝ cs x + (2 : ℝ) • fderiv ℝ U x) x) ∧
        (∀ x : X, IsCritical K s.degree s.exponent s.degree_ne_zero R s.order Q hB hcs q x ↔
          fderiv ℝ cs x + (2 : ℝ) • fderiv ℝ U x = 0) ∧
        (∀ x : X, HasSum (fun i => coefficient Q q i • (H i).derivative x) (fderiv ℝ U x)) ∧
        ∀ x v : X,
          HasSum (fun i => coefficient Q q i * (∫ z : ℂ,
              actualSignedDiskRow (fun a => (P.generator i).disk_density.density a.val)
                (fun a => actualCompletedIntrinsicDerivativeRow K s.degree s.exponent hpos R s.order (P.generator i)
                  (H i).L (H i).suPath (H i).ambient x a v) z))
            (fderiv ℝ U x v) := by
  classical
  intro s P X K R hpos j jB
  have hCS := @KnotHolonomy.ProofExecution20261113.OriginalTargetHasItsUnconditionalNativeChernSimons.the_same_original_target_has_its_unconditional_native_chern_simons_realization s
  rcases hCS with ⟨A₄,M,C,hcs,_,_,_,_,hCSpoly,_,_,hCSsmooth,hCSderiv⟩
  have hSeries := @KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness.the_same_original_countable_catalogue_has_its_all_order_Banach_realization
    K s.degree s.exponent hpos R s.order s.order_large P
  rcases hSeries with ⟨Q,H,B,T,hS,hB,hGen,hW,_,hTransfer,hSeries⟩
  let cs : X → ℝ := chernSimonsValue K s.degree s.exponent s.degree_ne_zero R s.order hcs
  have hCsCore (a : Core K s.degree s.exponent s.degree_ne_zero R s.order) : cs (j a) =
      coreChernSimons K s.degree s.exponent s.degree_ne_zero R s.order a := (Classical.choose_spec hcs.2.exists).2 a
  refine ⟨Q,H,T,hS,hB,M,C,hcs,hGen,hW,hTransfer,hCSpoly,?_,?_⟩
  · intro q
    let U : X → ℝ := banachPerturbationValue K s.degree s.exponent s.degree_ne_zero R s.order Q hB q
    have hP : ContDiff ℝ ∞ U := (hSeries q).2.1
    change ContDiff ℝ ∞ (fun x : X => cs x + 2 * U x)
    exact hCSsmooth.add (contDiff_const.mul hP)
  · intro q
    let U : X → ℝ := banachPerturbationValue K s.degree s.exponent s.degree_ne_zero R s.order Q hB q
    let F : X → ℝ := perturbedFunctional K s.degree s.exponent s.degree_ne_zero R s.order Q hB hcs q
    have hP : ContDiff ℝ ∞ U := (hSeries q).2.1
    have hJoint (x : X) :
        HasFDerivAt F (fderiv ℝ cs x + (2 : ℝ) • fderiv ℝ U x) x := by
      have hU : HasFDerivAt U (fderiv ℝ U x) x :=
        ((hP.differentiable (by simp)) x).hasFDerivAt
      change HasFDerivAt (fun a : X => cs a + 2 * U a)
        (fderiv ℝ cs x + (2 : ℝ) • fderiv ℝ U x) x
      exact exactTwiceScalarFrechet (hCSderiv x) hU
    have hDer (x : X) :
        HasSum (fun i => coefficient Q q i • (H i).derivative x) (fderiv ℝ U x) :=
      orderOneNativeSumToFrechet (fun i => (H i).value) (fun i => (H i).derivative)
        (coefficient Q q) U x (fun i => (H i).derivative_realizes x)
        ((hSeries q).2.2.1 1 x)
    refine ⟨?_,?_,hJoint,?_,hDer,?_⟩
    · intro a
      have ha : U (j a) = seriesValue P (T q) (coreConnection R a.val) := (hSeries q).2.2.2.1 a
      change cs (j a) + 2 * U (j a) = _
      rw [hCsCore a,ha]
    · intro a
      have ha : U (jB a) = realizedValue K s.degree s.exponent s.degree_ne_zero R s.order Q hS q a := (hSeries q).2.2.2.2 a
      change cs (jB a) + 2 * U (jB a) = _
      rw [ha]
    · intro x
      change HasFDerivAt F 0 x ↔ _
      exact ⟨fun h => (hJoint x).unique h,fun h => h ▸ hJoint x⟩
    · intro x v
      exact @nativeSignedDiskSeriesFromItsActualOperatorSum K s.degree s.exponent hpos R s.order
        P Q H q U x v (hDer x)

#print axioms the_same_original_target_perturbed_functional_has_its_actual_banach_smoothness

end KnotHolonomy.ProofExecution20261113.OriginalTargetPerturbedFunctionalHasItsActualBanachSmoothness
