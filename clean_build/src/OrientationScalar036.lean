import AxialDet036

noncomputable section

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open private planeFirst_apply from AxialDet036

theorem framed_orientation (b : Module.Basis (Fin 2) ℝ Axis2) (Ω : Axis2 [⋀^Fin 2]→L[ℝ] ℝ)
    (P : Axis2 →L[ℝ] Plane) (t : ℝ)
    (h₀ : P (b 0) = (if t < 0 then (-1 : ℝ) else 1) • unit 0)
    (h₁ : P (b 1) = unit 1)
    (hb : 0 < (if t < 0 then (-1 : ℝ) else 1) * Ω b)
    (D : Axis2 →L[ℝ] Axis2) :
    |(planeFirst.comp (P.comp D)).det| =
      (if 0 < Ω (fun i => D ((EuclideanSpace.basisFun (Fin 2) ℝ) i)) then (1 : ℝ) else -1) *
        (planeFirst.comp (P.comp D)).det := by
  let ε : ℝ := if t < 0 then -1 else 1
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let Q : Axis2 →L[ℝ] Axis2 := planeFirst.comp P
  let v : Fin 2 → Axis2 := fun i => D (e i)
  let j : ℝ := (planeFirst.comp (P.comp D)).det
  let f := e.det.compLinearMap Q.toLinearMap
  have hε : ε * ε = 1 := by dsimp only [ε]; split <;> norm_num
  have hQ₀ : Q (b 0) = ε • e 0 := by
    apply PiLp.ext
    intro i
    change planeFirst (P (b 0)) i = (ε • e 0) i
    rw [h₀, map_smul, PiLp.smul_apply, PiLp.smul_apply, planeFirst_apply]
    fin_cases i <;>
      norm_num [ε, e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, unit,
        EuclideanSpace.single_apply]
  have hQ₁ : Q (b 1) = e 1 := by
    apply PiLp.ext
    intro i
    change planeFirst (P (b 1)) i = (e 1) i
    rw [h₁, planeFirst_apply]
    fin_cases i <;>
      norm_num [e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, unit,
        EuclideanSpace.single_apply]
  have hReplace : (fun i : Fin 2 => Q (b i)) = Function.update (⇑e) 0 (ε • e 0) := by
    funext i
    fin_cases i
    · change Q (b 0) = Function.update (⇑e) 0 (ε • e 0) 0
      simpa only [Function.update_self] using hQ₀
    · change Q (b 1) = Function.update (⇑e) 0 (ε • e 0) 1
      simpa only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] using hQ₁
  have hBase : f b = ε := by
    change e.det (fun i => Q (b i)) = ε
    rw [hReplace]
    have hScale := e.det.map_update_smul (⇑e) 0 ε (e 0)
    have hSame : Function.update (⇑e) 0 (e 0) = ⇑e := by
      funext i
      by_cases hi : i = 0
      · subst i
        exact Function.update_self _ _ _
      · exact Function.update_of_ne hi _ _
    rw [hSame, Module.Basis.det_self, smul_eq_mul, mul_one] at hScale
    exact hScale
  have hOmega : Ω v = Ω b * b.det v := by
    have h := AlternatingMap.eq_smul_basis_det b Ω.toAlternatingMap
    have hEval := congrArg (fun F : Axis2 [⋀^Fin 2]→ₗ[ℝ] ℝ => F v) h
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at hEval
    exact hEval
  have hRead : j = f v := by
    have h := Module.Basis.det_comp e (planeFirst.comp (P.comp D)).toLinearMap (⇑e)
    rw [Module.Basis.det_self, mul_one] at h
    exact h.symm
  have hJac : j = ε * b.det v := by
    have h := AlternatingMap.eq_smul_basis_det b f
    have hEval := congrArg (fun F : Axis2 [⋀^Fin 2]→ₗ[ℝ] ℝ => F v) h
    exact hRead.trans (by simpa only [AlternatingMap.smul_apply, smul_eq_mul, hBase] using hEval)
  have hRel : Ω v = (ε * Ω b) * j := by
    calc
      _ = Ω b * b.det v := hOmega
      _ = (ε * ε) * (Ω b * b.det v) := by rw [hε, one_mul]
      _ = _ := by rw [hJac]; ring
  have hp : 0 < ε * Ω b := hb
  change |j| = (if 0 < Ω v then (1 : ℝ) else -1) * j
  by_cases hj : 0 < j
  · have hv : 0 < Ω v := hRel.symm ▸ mul_pos hp hj
    rw [abs_of_pos hj, if_pos hv, one_mul]
  · have hv : ¬0 < Ω v := by
      rw [hRel]
      exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hj))
    rw [abs_of_nonpos (le_of_not_gt hj), if_neg hv, neg_one_mul]

#print axioms framed_orientation

end Knot036.Chart

end

