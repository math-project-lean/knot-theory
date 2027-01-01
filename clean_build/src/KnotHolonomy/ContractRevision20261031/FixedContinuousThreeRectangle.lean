import KnotHolonomy.ContractRevision20261031.FixedWeakAbelianCurlUntwist
import KnotHolonomy.ContractRevision20261029.ContinuousWeakCurlSlice
import KnotHolonomy.ContractRevision20261029.ActualAxisRectangleStokes
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
Only the fixed three-dimensional coordinate adapter for the existing C0
weak-slice and rectangle Stokes theorems. The cyclic split preserves the
original Euclidean measure exactly. Every fixed plane is used only after
the coefficients are continuous; no curve value of an L2 representative
is assigned here. SOURCE_ONLY until native and recursive-axiom checks.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261031.FixedContinuousThreeRectangle
open KnotHolonomy.ContractRevision20261029.ContinuousWeakSlice
open KnotHolonomy.ContractRevision20261029.ContinuousWeakCurlSlice
open KnotHolonomy.ContractRevision20261029.ContinuousWeakRectangleLocal
open KnotHolonomy.ContractRevision20261029.ActualAxisRectangleStokes
open FixedWeakAbelianCurlUntwist (ordinaryCurlTest)

def threeTangentialIndex (k : Fin 3) (i : Fin 2) : Fin 3 :=
  (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3) (Sum.inr i) + k

def threeFirstSplitIsometry (k : Fin 3) :
    Coordinates 3 ≃ₗᵢ[ℝ] WithLp 2 (Coordinates 1 × Coordinates 2) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (((finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3).trans (finCycle k)).symm)).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 1 ⊕ Fin 2 => ℝ))

def threeFirstSplit (k : Fin 3) : Coordinates 3 ≃L[ℝ] Coordinates 1 × Coordinates 2 :=
  (threeFirstSplitIsometry k).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Coordinates 1) (Coordinates 2))

theorem threeFirstSplit_apply (k : Fin 3) (x : Coordinates 3) :
    threeFirstSplit k x =
      (WithLp.toLp 2 (fun _ : Fin 1 => x k),
       WithLp.toLp 2 (fun i : Fin 2 => x (threeTangentialIndex k i))) := by
  ext i <;> fin_cases k <;> fin_cases i <;>
    simp [threeFirstSplit,threeFirstSplitIsometry,threeTangentialIndex,
      LinearIsometryEquiv.piLpCongrLeft,PiLp.sumPiLpEquivProdLpPiLp,finCycle] <;> rfl

theorem threeFirstSplit_measurePreserving (k : Fin 3) :
    MeasurePreserving (threeFirstSplit k) (volume : Measure (Coordinates 3)) volume := by
  exact (WithLp.volume_preserving_ofLp (Coordinates 1) (Coordinates 2)).comp
    (threeFirstSplitIsometry k).measurePreserving

theorem threeFirstSplit_tangent_basis (k : Fin 3) (i : Fin 2) :
    threeFirstSplit k (EuclideanSpace.basisFun (Fin 3) ℝ (threeTangentialIndex k i)) =
      (0,EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  rw [threeFirstSplit_apply]
  ext j <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [threeTangentialIndex,EuclideanSpace.basisFun_apply] <;> decide

private theorem threeFirstSplit_test_fderiv
    (k : Fin 3) (phi : Coordinates 1 × Coordinates 2 → ℝ)
    (hphi : ContDiff ℝ ∞ phi) (x : Coordinates 3) (i : Fin 2) :
    fderiv ℝ (fun x => phi (threeFirstSplit k x)) x
      (EuclideanSpace.basisFun (Fin 3) ℝ (threeTangentialIndex k i)) =
      fderiv ℝ phi (threeFirstSplit k x) (0,EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  have h := ((hphi.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
    (threeFirstSplit k).toContinuousLinearMap.hasFDerivAt).fderiv
  have hv := congrArg
    (fun L => L (EuclideanSpace.basisFun (Fin 3) ℝ (threeTangentialIndex k i))) h
  change fderiv ℝ (fun x => phi (threeFirstSplit k x)) x
      (EuclideanSpace.basisFun (Fin 3) ℝ (threeTangentialIndex k i)) =
    fderiv ℝ phi (threeFirstSplit k x)
      (threeFirstSplit k (EuclideanSpace.basisFun (Fin 3) ℝ (threeTangentialIndex k i))) at hv
  rw [threeFirstSplit_tangent_basis] at hv
  exact hv

theorem threeWeakCurl_slice
    (U : Set (Coordinates 3)) (hU : IsOpen U) (u : Fin 3 → Coordinates 3 → ℝ)
    (hu : ∀ i, ContinuousOn (u i) U) (k : Fin 3)
    (hweak : ∀ phi : Coordinates 3 → ℝ, ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ U →
      (∫ x, ordinaryCurlTest u (threeTangentialIndex k 0) (threeTangentialIndex k 1) phi x) = 0)
    (t : Coordinates 1) (phi : Coordinates 2 → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi)
    (hsub : ∀ x ∈ tsupport phi, (threeFirstSplit k).symm (t,x) ∈ U) :
    (∫ x : Coordinates 2,
      u (threeTangentialIndex k 1) ((threeFirstSplit k).symm (t,x)) *
        fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 2) ℝ 0) -
      u (threeTangentialIndex k 0) ((threeFirstSplit k).symm (t,x)) *
        fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = 0 := by
  let V := (threeFirstSplit k).symm ⁻¹' U
  let A (i : Fin 2) : Coordinates 1 × Coordinates 2 → ℝ := fun p =>
    u (threeTangentialIndex k i) ((threeFirstSplit k).symm p)
  have hV : IsOpen V := hU.preimage (threeFirstSplit k).symm.continuous
  have hA (i : Fin 2) : ContinuousOn (A i) V :=
    (hu _).comp (threeFirstSplit k).symm.continuous.continuousOn (fun _ hx => hx)
  have hw : ∀ eta : Coordinates 1 × Coordinates 2 → ℝ,
      ContDiff ℝ ∞ eta → HasCompactSupport eta → tsupport eta ⊆ V →
      (∫ p : Coordinates 1 × Coordinates 2,
        (0 : ℝ)*eta p + A 1 p*fderiv ℝ eta p (0,EuclideanSpace.basisFun (Fin 2) ℝ 0) -
          A 0 p*fderiv ℝ eta p (0,EuclideanSpace.basisFun (Fin 2) ℝ 1)) = 0 := by
    intro eta heta hec hes
    let test : Coordinates 3 → ℝ := fun x => eta (threeFirstSplit k x)
    have ht : ContDiff ℝ ∞ test := heta.comp (threeFirstSplit k).contDiff
    have htc : HasCompactSupport test := hec.comp_homeomorph (threeFirstSplit k).toHomeomorph
    have hts : tsupport test ⊆ U := by
      intro x hx
      have hh := hes (tsupport_comp_subset_preimage eta (threeFirstSplit k).continuous hx)
      simpa only [V,mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hh
    have ho := hweak test ht htc hts
    calc
      _ = ∫ x : Coordinates 3,
          -(ordinaryCurlTest u (threeTangentialIndex k 0) (threeTangentialIndex k 1) test x) := by
        rw [← (threeFirstSplit_measurePreserving k).integral_comp
          (threeFirstSplit k).toHomeomorph.toMeasurableEquiv.measurableEmbedding]
        apply integral_congr_ae
        filter_upwards with x
        dsimp only [A,ordinaryCurlTest,FixedWeakAbelianCurlUntwist.direction,test]
        simp only [ContinuousLinearEquiv.symm_apply_apply]
        rw [threeFirstSplit_test_fderiv k eta heta x 0,
          threeFirstSplit_test_fderiv k eta heta x 1]
        ring
      _ = -(∫ x : Coordinates 3,
          ordinaryCurlTest u (threeTangentialIndex k 0) (threeTangentialIndex k 1) test x) :=
        integral_neg _
      _ = 0 := by rw [ho]; simp
  have h := tangential_weak_curl_restrict_open V hV (A 0) (A 1) (fun _ => 0)
    (hA 0) (hA 1) continuousOn_const
    (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    hw phi hphi hc t hsub
  simpa only [zero_mul,zero_add,A] using h

def threeRectanglePoint (k : Fin 3) (t : Coordinates 1) (p : ℝ × ℝ) : Coordinates 3 :=
  (threeFirstSplit k).symm (t,axisPairSplit.symm p)

private theorem pair_test_fderiv
    (phi : ℝ × ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (x v : Coordinates 2) :
    fderiv ℝ (fun x => phi (axisPairSplit x)) x v =
      fderiv ℝ phi (axisPairSplit x) (axisPairSplit v) := by
  have h := ((hphi.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
    axisPairSplit.toContinuousLinearMap.hasFDerivAt).fderiv
  exact congrArg (fun L => L v) h

/-- The rectangle boundary identity for the same continuous three-vector,
with no individual first derivative of the unknown required. -/
theorem threeWeakCurl_rectangle
    (U : Set (Coordinates 3)) (hU : IsOpen U) (u : Fin 3 → Coordinates 3 → ℝ)
    (hu : ∀ i, ContinuousOn (u i) U) (k : Fin 3)
    (hweak : ∀ phi : Coordinates 3 → ℝ, ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ U →
      (∫ x, ordinaryCurlTest u (threeTangentialIndex k 0) (threeTangentialIndex k 1) phi x) = 0)
    (t : Coordinates 1) (x0 x1 y0 y1 : ℝ)
    (hrect : ∀ p ∈ uIcc x0 x1 ×ˢ uIcc y0 y1, threeRectanglePoint k t p ∈ U) :
    (∫ y in y0..y1, u (threeTangentialIndex k 1) (threeRectanglePoint k t (x1,y)) -
      u (threeTangentialIndex k 1) (threeRectanglePoint k t (x0,y))) =
    (∫ x in x0..x1, u (threeTangentialIndex k 0) (threeRectanglePoint k t (x,y1)) -
      u (threeTangentialIndex k 0) (threeRectanglePoint k t (x,y0))) := by
  let V := threeRectanglePoint k t ⁻¹' U
  let A (i : Fin 2) : ℝ × ℝ → ℝ := fun p =>
    u (threeTangentialIndex k i) (threeRectanglePoint k t p)
  have hp : Continuous (threeRectanglePoint k t) :=
    (threeFirstSplit k).symm.continuous.comp
      (continuous_const.prodMk axisPairSplit.symm.continuous)
  have hV : IsOpen V := hU.preimage hp
  have hA (i : Fin 2) : ContinuousOn (A i) V :=
    (hu _).comp hp.continuousOn (fun _ hx => hx)
  have hw : ∀ phi : ℝ × ℝ → ℝ, ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ V →
      (∫ p : ℝ × ℝ, (0 : ℝ)*phi p + A 1 p*fderiv ℝ phi p (1,0) -
        A 0 p*fderiv ℝ phi p (0,1)) = 0 := by
    intro phi hphi hc hs
    let psi : Coordinates 2 → ℝ := fun x => phi (axisPairSplit x)
    have hpsi : ContDiff ℝ ∞ psi := hphi.comp axisPairSplit.contDiff
    have hpc : HasCompactSupport psi := hc.comp_homeomorph axisPairSplit.toHomeomorph
    have hps : ∀ x ∈ tsupport psi, (threeFirstSplit k).symm (t,x) ∈ U := by
      intro x hx
      have hh := hs (tsupport_comp_subset_preimage phi axisPairSplit.continuous hx)
      simpa only [V,mem_preimage,threeRectanglePoint,ContinuousLinearEquiv.symm_apply_apply] using hh
    have h := threeWeakCurl_slice U hU u hu k hweak t psi hpsi hpc hps
    rw [← axisPairSplit_measurePreserving.integral_comp
      axisPairSplit.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    convert h using 1
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [A,threeRectanglePoint,psi]
    simp only [ContinuousLinearEquiv.symm_apply_apply,zero_mul,zero_add]
    rw [pair_test_fderiv phi hphi x (EuclideanSpace.basisFun (Fin 2) ℝ 0),
      pair_test_fderiv phi hphi x (EuclideanSpace.basisFun (Fin 2) ℝ 1),
      axisPairSplit_basis_zero,axisPairSplit_basis_one]
  have h := rectangle_stokes_of_local_continuous_weak_curl V hV (A 0) (A 1)
    (fun _ => 0) (hA 0) (hA 1) continuousOn_const hw x0 x1 y0 y1 hrect
  have hh : (∫ y in y0..y1, A 1 (x1,y)-A 1 (x0,y)) -
      (∫ x in x0..x1, A 0 (x,y1)-A 0 (x,y0)) = 0 := by
    simpa only [intervalIntegral.integral_zero] using h.symm
  exact sub_eq_zero.mp hh

#print axioms threeFirstSplit_apply
#print axioms threeFirstSplit_measurePreserving
#print axioms threeFirstSplit_tangent_basis
#print axioms threeFirstSplit_test_fderiv
#print axioms threeWeakCurl_slice
#print axioms pair_test_fderiv
#print axioms threeWeakCurl_rectangle
end KnotHolonomy.ContractRevision20261031.FixedContinuousThreeRectangle
end
