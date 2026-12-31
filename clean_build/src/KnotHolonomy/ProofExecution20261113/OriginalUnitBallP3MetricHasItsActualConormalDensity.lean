import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
open Set Function Matrix
open scoped InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricHasItsActualConormalDensity

theorem the_same_unit_ball_p3_metric_has_its_actual_conormal_density :
let E4 := S4StereographicMetric.E4
  let S := ↥(Metric.sphere (0 : E4) 1)
  (∀ (g q : Matrix (Fin 4) (Fin 4) ℝ),
    g.PosDef → q.transpose * q = 1 →
    let θ := fun i : Fin 4 => q i (Fin.last 3)
    let gT := (q.transpose * g * q).submatrix (fun i : Fin 3 => i.castSucc) (fun i : Fin 3 => i.castSucc)
    let ρ := Real.sqrt g.det
    let β := Real.sqrt gT.det
    let b := Real.sqrt (dotProduct θ ((g⁻¹).mulVec θ))
    let n := b⁻¹ • (g⁻¹).mulVec θ
    let G := ρ • g⁻¹
    0 < ρ ∧ 0 < β ∧ 0 < b ∧ β = ρ * b ∧
    dotProduct n (g.mulVec n) = 1 ∧ 0 < dotProduct θ n ∧
    (∀ j : Fin 3, dotProduct (fun i : Fin 4 => q i j.castSucc) (g.mulVec n) = 0) ∧
    β • n = G.mulVec θ ∧
    ∀ v : Fin 4 → ℝ, β * dotProduct v n = dotProduct v (G.mulVec θ)) ∧
  ∀ x : S, ∃ (i : Fin 4) (s : Bool) (q : Matrix (Fin 4) (Fin 4) ℝ),
    1 / 2 ≤ (if s then (1 : ℝ) else -1) * (x : E4) i ∧
    q.transpose * q = 1 ∧ (∀ j : Fin 4, q j (Fin.last 3) = (x : E4) j) := by
  intro E4 S
  constructor
  · intro g q hg hq θ gT ρ β b n G
    let H := q.transpose * g * q
    let last := Fin.last 3
    have hqInj : Function.Injective q.mulVec := by
      intro x y h
      have he := congrArg (fun v => q.transpose.mulVec v) h
      simpa only [Matrix.mulVec_mulVec, hq, Matrix.one_mulVec] using he
    have hH : H.PosDef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hg.conjTranspose_mul_mul_same hqInj
    have hT : gT.PosDef := hH.submatrix (Fin.castSucc_injective 3)
    have hgDet : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
    have hqDet : q.det * q.det = 1 := by
      simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hq
    have hHdet : H.det = g.det := by
      change (q.transpose * g * q).det = g.det
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      calc
        _ = g.det * (q.det * q.det) := by ring
        _ = _ := by rw [hqDet, mul_one]
    have hqRight : q * q.transpose = 1 := mul_eq_one_comm.mp hq
    have hHinv : H⁻¹ = q.transpose * g⁻¹ * q := by
      apply Matrix.inv_eq_left_inv
      change (q.transpose * g⁻¹ * q) * (q.transpose * g * q) = 1
      calc
        _ = q.transpose * (g⁻¹ * (q * q.transpose) * g) * q := by noncomm_ring
        _ = 1 := by rw [hqRight, mul_one, g.nonsing_inv_mul hgDet, mul_one, hq]
    have hDiag : H⁻¹ last last = dotProduct θ ((g⁻¹).mulVec θ) := by
      rw [hHinv, Matrix.mul_mul_apply]
      rfl
    have hAdjEntry : H.adjugate last last = gT.det := by
      change H.adjugate (Fin.last 3) (Fin.last 3) = _
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
      norm_num [gT, H]
    have hAdj : H.det • H⁻¹ = H.adjugate := by
      rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hH.det_pos.ne', one_smul]
    have hMinor : gT.det = g.det * dotProduct θ ((g⁻¹).mulVec θ) := by
      calc
        _ = H.adjugate last last := hAdjEntry.symm
        _ = H.det * H⁻¹ last last := by rw [← hAdj]; rfl
        _ = _ := by rw [hHdet, hDiag]
    have hUnitθ : dotProduct θ θ = 1 := by
      have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M last last) hq
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true, θ, last,
        dotProduct] using he
    have hθ : θ ≠ 0 := by
      intro h
      rw [h, zero_dotProduct] at hUnitθ
      exact zero_ne_one hUnitθ
    have hInvPos : 0 < dotProduct θ ((g⁻¹).mulVec θ) := by
      simpa only [star_trivial] using hg.inv.dotProduct_mulVec_pos hθ
    have hρ : 0 < ρ := Real.sqrt_pos.2 hg.det_pos
    have hβ : 0 < β := Real.sqrt_pos.2 hT.det_pos
    have hb : 0 < b := Real.sqrt_pos.2 hInvPos
    have hBeta : β = ρ * b := by
      change Real.sqrt gT.det = Real.sqrt g.det * Real.sqrt (dotProduct θ ((g⁻¹).mulVec θ))
      rw [hMinor, Real.sqrt_mul hg.det_pos.le]
    have hbSq : b ^ 2 = dotProduct θ ((g⁻¹).mulVec θ) := Real.sq_sqrt hInvPos.le
    have hn : g.mulVec n = b⁻¹ • θ := by
      change g.mulVec (b⁻¹ • (g⁻¹).mulVec θ) = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, g.mul_nonsing_inv hgDet, Matrix.one_mulVec]
    have hOut : dotProduct θ n = b⁻¹ * dotProduct θ ((g⁻¹).mulVec θ) := by
      change dotProduct θ (b⁻¹ • (g⁻¹).mulVec θ) = _
      rw [dotProduct_smul, smul_eq_mul]
    have hMetric : dotProduct n (g.mulVec n) = 1 := by
      rw [hn, dotProduct_smul, smul_eq_mul, dotProduct_comm n θ, hOut, ← hbSq]
      field_simp [hb.ne']
    have hTangential (j : Fin 3) : dotProduct (fun i : Fin 4 => q i j.castSucc) (g.mulVec n) = 0 := by
      have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M j.castSucc last) hq
      have hDot : dotProduct (fun i : Fin 4 => q i j.castSucc) θ = 0 := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.castSucc_ne_last,
          ite_false, θ, last, dotProduct] using he
      rw [hn, dotProduct_smul, hDot, smul_zero]
    have hDensity : β • n = G.mulVec θ := by
      rw [hBeta]
      change (ρ * b) • (b⁻¹ • (g⁻¹).mulVec θ) = (ρ • g⁻¹).mulVec θ
      rw [Matrix.smul_mulVec, smul_smul, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
    refine ⟨hρ, hβ, hb, hBeta, hMetric, ?_, hTangential, hDensity, ?_⟩
    · rw [hOut]
      exact mul_pos (inv_pos.mpr hb) hInvPos
    · intro v
      calc
        β * dotProduct v n = dotProduct v (β • n) := (dotProduct_smul β v n).symm
        _ = _ := congrArg (dotProduct v) hDensity
  · intro x
    have hNorm : ‖(x : E4)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using x.property
    have hInner : inner ℝ (x : E4) (x : E4) = 1 := by
      rw [real_inner_self_eq_norm_sq, hNorm, one_pow]
    have hNear : Real.arccos (inner ℝ (x : E4) (x : E4)) < 1 / 4 := by
      rw [hInner, Real.arccos_one]
      norm_num
    obtain ⟨i, s, hSigned, _, _⟩ :=
      OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps.the_same_unit_ball_p3_sphere_has_its_actual_finite_coordinate_caps.2.2.2.2.2 x x hNear
    let last := Fin.last 3
    let T : Set (Fin 4) := {last}
    let f : Fin 4 → E4 := fun _ => (x : E4)
    have hOrthonormal : Orthonormal ℝ (T.domRestrict f) := by
      rw [orthonormal_iff_ite]
      intro j k
      have hj : (j : Fin 4) = last := j.property
      have hk : (k : Fin 4) = last := k.property
      rw [ite_eq_left (Subtype.ext (hj.trans hk.symm))]
      exact hInner
    have hCard : Module.finrank ℝ E4 = Fintype.card (Fin 4) := finrank_euclideanSpace
    obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hCard hOrthonormal
    let a := EuclideanSpace.basisFun (Fin 4) ℝ
    let q : Matrix (Fin 4) (Fin 4) ℝ := a.toBasis.toMatrix B
    have hq : q.transpose * q = 1 := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        a.toMatrix_orthonormalBasis_conjTranspose_mul_self B
    refine ⟨i, s, q, hSigned, hq, ?_⟩
    intro j
    have hLast : B last = (x : E4) := hB last (Set.mem_singleton last)
    change a.toBasis.toMatrix B j last = (x : E4) j
    rw [Module.Basis.toMatrix_apply]
    change (B last) j = (x : E4) j
    exact congrArg (fun z : E4 => z j) hLast

#print axioms the_same_unit_ball_p3_metric_has_its_actual_conormal_density

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricHasItsActualConormalDensity
