import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open Set Function
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedFlatConjugation

open private signedPrincipal_row from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open private principalCoefficient principal_identity_component principal_identity_adjoint
  flatSymbol timeSign rowFlip_eq_if from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

/-- The fixed scalar/spatial fiber involution; actual cover coordinates and
its normal deck action are untouched. -/
def spatialFiberFlip : C →L[ℝ] C :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun r : I => if r.2 = 0 then u.ofLp r else -u.ofLp r)
      map_add' := by
        intro u v
        apply WithLp.ofLp_injective 2
        funext r
        by_cases h : r.2 = 0 <;> simp [h,add_comm]
      map_smul' := by
        intro a u
        apply WithLp.ofLp_injective 2
        funext r
        by_cases h : r.2 = 0 <;> simp [h] }

theorem same_spatial_fiber_flip_has_its_literal_values (u : C) (r : I) :
    (spatialFiberFlip u).ofLp r = if r.2 = 0 then u.ofLp r else -u.ofLp r := rfl

theorem same_spatial_fiber_flip_is_an_involution (u : C) :
    spatialFiberFlip (spatialFiberFlip u) = u := by
  apply WithLp.ofLp_injective 2
  funext r
  by_cases h : r.2 = 0 <;> simp [spatialFiberFlip,h]

theorem same_spatial_fiber_flip_preserves_the_exact_norm (u : C) :
    ‖spatialFiberFlip u‖ = ‖u‖ := by
  have hSquare : ‖spatialFiberFlip u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : r.2 = 0 <;> simp [spatialFiberFlip,h]
  nlinarith [norm_nonneg (spatialFiberFlip u),norm_nonneg u]

private theorem signedRaw_negative (g : G4) (q : Fin 3) (j i : Fin 4) :
    signedRaw g (-1) q.succ j i =
      2 * ((if j = ASDGeometry.pairFirst (pair3 q) ∧ i = ASDGeometry.pairSecond (pair3 q)
        then (1 : ℝ) else 0) -
        (if j = ASDGeometry.pairSecond (pair3 q) ∧ i = ASDGeometry.pairFirst (pair3 q)
        then (1 : ℝ) else 0)) - signedRaw g 1 q.succ j i := by
  classical
  let D := fun k : Fin 6 =>
    (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
    (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then (1 : ℝ) else 0)
  let H := fun k : Fin 6 => FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (pair3 q) k
  change (∑ k : Fin 6, ((if k = pair3 q then 1 else 0) + (-1) * H k) * D k) =
    2 * D (pair3 q) - ∑ k : Fin 6, ((if k = pair3 q then 1 else 0) + 1 * H k) * D k
  calc
    _ = 2 * (∑ k : Fin 6, (if k = pair3 q then (1 : ℝ) else 0) * D k) -
        ∑ k : Fin 6, ((if k = pair3 q then 1 else 0) + 1 * H k) * D k := by
      simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by simp

private theorem positive_flat_is_original (j : Fin 4) :
    signedPrincipal (1 : G4) 1 j = principalCoefficient (1 : G4) j := by
  rw [same_positive_signed_principal_is_the_original_ordinary_principal]
  rfl

private theorem negative_flat_row (j : Fin 4) (u : C) (c : Fin 3) (q : Fin 3) :
    (signedPrincipal (1 : G4) (-1) j u).ofLp (c,q.succ) =
      2 * ((if j = 0 then u.ofLp (c,q.succ) else 0) -
        (if j = q.succ then u.ofLp (c,0) else 0)) -
        (principalCoefficient (1 : G4) j u).ofLp (c,q.succ) := by
  classical
  rw [signedPrincipal_row]
  simp_rw [signedRaw_negative,sub_mul,Finset.sum_sub_distrib]
  rw [← signedPrincipal_row,positive_flat_is_original]
  congr 1
  fin_cases q <;> fin_cases j <;>
    norm_num [pair3,ASDGeometry.pairFirst,ASDGeometry.pairSecond,Fin.sum_univ_succ]

/-- The negative actual orientation has the exact flat adjoint symbol after
this fixed fiber involution. There is no assumed positive cover orientation
and no reflection of the original cover source. This algebraic identity is
separate from the subsequent periodic coercivity and higher-order gain. -/
theorem same_negative_orientation_flat_symbol_is_the_original_adjoint_symbol
    (j : Fin 4) (u : C) :
    signedPrincipal (1 : G4) (-1) j u =
      spatialFiberFlip ((principalCoefficient (1 : G4) j).adjoint (spatialFiberFlip u)) := by
  classical
  rw [principal_identity_adjoint]
  apply WithLp.ofLp_injective 2
  funext r
  obtain ⟨c,r⟩ := r
  refine Fin.cases ?_ (fun q => ?_) r
  · rw [signedPrincipal_row]
    simp only [signedRaw,Fin.cases_zero,inv_one]
    simp only [same_spatial_fiber_flip_has_its_literal_values,smul_apply,PiLp.smul_apply,
      principal_identity_component]
    fin_cases j <;> norm_num [timeSign,rowFlip_eq_if,flatSymbol,Fin.sum_univ_succ,
      Pi.single_apply,Matrix.of_apply,Matrix.one_apply,
      same_spatial_fiber_flip_has_its_literal_values] <;> ring
  · rw [negative_flat_row,principal_identity_component]
    simp only [same_spatial_fiber_flip_has_its_literal_values,smul_apply,PiLp.smul_apply,
      principal_identity_component]
    fin_cases q <;> fin_cases j <;> norm_num [timeSign,rowFlip_eq_if,flatSymbol,Fin.sum_univ_succ,
      Pi.single_apply,Matrix.of_apply,
      same_spatial_fiber_flip_has_its_literal_values] <;> ring

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedFlatConjugation
