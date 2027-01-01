import Phase036

noncomputable section

open Filter Topology

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

def planeTurn : Axis2 →L[ℝ] Axis2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin 2 =>
      if i = 0 then -(EuclideanSpace.proj 1 : Axis2 →L[ℝ] ℝ) else EuclideanSpace.proj 0))

theorem planeTurn_coord (u : Axis2) : planeTurn u 0 = -u 1 ∧ planeTurn u 1 = u 0 := by
  constructor
  · change (if (0 : Fin 2) = 0 then -(EuclideanSpace.proj 1 : Axis2 →L[ℝ] ℝ)
      else EuclideanSpace.proj 0) u = -u 1
    rw [if_pos rfl] <;> rfl
  · change (if (1 : Fin 2) = 0 then -(EuclideanSpace.proj 1 : Axis2 →L[ℝ] ℝ)
      else EuclideanSpace.proj 0) u = u 0
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] <;> rfl

private theorem acw_planeTurn (u : Axis2) : acw u (planeTurn u) = normTwo u := by
  obtain ⟨h₀, h₁⟩ := planeTurn_coord u
  rw [acw, normTwo, h₀, h₁]
  ring

private theorem acw_add_smul (u v w : Axis2) (a : ℝ) :
    acw u (v + a • w) = acw u v + a * acw u w := by
  simp only [acw, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem phase_gauge (t a b : ℝ) (u v w : Axis2) (Q : Axis2 →L[ℝ] Axis2)
    (hn : normTwo (Q u) = normTwo u)
    (h : w + b • planeTurn (Q u) = Q (v + a • planeTurn u)) :
    attenuation t (Q u) * b + regularPhase t (Q u) w =
      Q.det * (attenuation t u * a + regularPhase t u v) := by
  have ha := (congrArg (acw (Q u)) h).trans (acw_det_apply Q u (v + a • planeTurn u))
  rw [acw_add_smul, acw_add_smul, acw_planeTurn, acw_planeTurn, hn] at ha
  let d := t ^ 2 + normTwo u
  have hd : normTwo u / d * b + acw (Q u) w / d =
      Q.det * (normTwo u / d * a + acw u v / d) := by
    calc
      _ = (acw (Q u) w + b * normTwo u) / d := by
        simp only [div_eq_mul_inv] <;> ring
      _ = (Q.det * (acw u v + a * normTwo u)) / d := congrArg (fun y : ℝ => y / d) ha
      _ = _ := by simp only [div_eq_mul_inv] <;> ring
  simpa only [attenuation, regularPhase, hn, d] using hd

theorem phase_change (t : ℝ) (f g : Axis2 → Axis2) (P : Axis2 → Axis2)
    (Q : Axis2 → Axis2 →L[ℝ] Axis2) (x : Axis2) (hg : DifferentiableAt ℝ g (P x))
    (hf : DifferentiableAt ℝ f x) (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x)
    (he : ∀ᶠ y in 𝓝 x, g (P y) = Q y (f y))
    (hn : normTwo (Q x (f x)) = normTwo (f x)) (a b : ℝ) (v : Axis2)
    (hc : ∀ z, fderiv ℝ Q x v z + b • planeTurn (Q x z) = Q x (a • planeTurn z)) :
    attenuation t (g (P x)) * b + phaseSlot g t (fderiv ℝ P x v) (P x) =
      (Q x).det * (attenuation t (f x) * a + phaseSlot f t v x) := by
  have hGerm : (fun y => g (P y)) =ᶠ[𝓝 x] (fun y => Q y (f y)) := he
  have hLeft : HasFDerivAt (fun y => g (P y))
      ((fderiv ℝ g (P x)).comp (fderiv ℝ P x)) x :=
    hg.hasFDerivAt.comp x hP.hasFDerivAt
  have hRight : HasFDerivAt (fun y => Q y (f y))
      ((Q x).comp (fderiv ℝ f x) + (fderiv ℝ Q x).flip (f x)) x :=
    hQ.hasFDerivAt.clm_apply hf.hasFDerivAt
  have hDeriv :=
    hLeft.fderiv.symm.trans ((hGerm.fderiv_eq (𝕜 := ℝ)).trans hRight.fderiv)
  have hVector : fderiv ℝ g (P x) (fderiv ℝ P x v) =
      Q x (fderiv ℝ f x v) + fderiv ℝ Q x v (f x) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.flip_apply] using
      congrArg (fun L : Axis2 →L[ℝ] Axis2 => L v) hDeriv
  have hSum : fderiv ℝ g (P x) (fderiv ℝ P x v) + b • planeTurn (Q x (f x)) =
      Q x (fderiv ℝ f x v + a • planeTurn (f x)) := by
    rw [hVector, add_assoc, hc (f x), map_add]
  have hValue : g (P x) = Q x (f x) := hGerm.self_of_nhds
  rw [phaseSlot, phaseSlot, hValue]
  exact phase_gauge t a b (f x) (fderiv ℝ f x v) (fderiv ℝ g (P x) (fderiv ℝ P x v))
    (Q x) hn hSum

#print axioms planeTurn
#print axioms planeTurn_coord
#print axioms phase_gauge
#print axioms phase_change

end Knot036.Chart

end

