import SurfaceSplit036

noncomputable section

open Set
open Topology
open scoped ContDiff

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

noncomputable def sheetSlot (B : Connection Plane) (i j : Fin 4) (v : Plane) (x : Axis2) : ℝ :=
  B (axisBase x) v (unit j) i

noncomputable def inclAxis : Axis2 →L[ℝ] Plane where
  toFun := axisBase
  map_add' x y := by
    apply PiLp.ext
    intro i
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
    · intro j
      change join2 (x + y) 0 (Fin.castAdd 2 j) =
        (join2 x 0 + join2 y 0) (Fin.castAdd 2 j)
      simp only [PiLp.add_apply, join2_left]
    · intro j
      change join2 (x + y) 0 (Fin.natAdd 2 j) =
        (join2 x 0 + join2 y 0) (Fin.natAdd 2 j)
      simp only [PiLp.add_apply, join2_right, PiLp.zero_apply, add_zero]
  map_smul' a x := by
    apply PiLp.ext
    intro i
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
    · intro j
      change join2 (a • x) 0 (Fin.castAdd 2 j) = (a • join2 x 0) (Fin.castAdd 2 j)
      simp only [PiLp.smul_apply, join2_left]
    · intro j
      change join2 (a • x) 0 (Fin.natAdd 2 j) = (a • join2 x 0) (Fin.natAdd 2 j)
      simp only [PiLp.smul_apply, join2_right, PiLp.zero_apply, smul_zero]
  cont := axisBase_continuous

theorem inclAxis_apply (x : Axis2) : inclAxis x = axisBase x := rfl

theorem inclAxis_unit (k : Fin 2) :
    inclAxis ((EuclideanSpace.basisFun (Fin 2) ℝ) k) = unit (Fin.castAdd 2 k) := by
  rw [inclAxis_apply]
  apply PiLp.ext
  intro i
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
  · intro j
    change join2 ((EuclideanSpace.basisFun (Fin 2) ℝ) k) 0 (Fin.castAdd 2 j) =
      unit (Fin.castAdd 2 k) (Fin.castAdd 2 j)
    rw [join2_left, EuclideanSpace.basisFun_apply]
    change EuclideanSpace.single k (1 : ℝ) j =
      EuclideanSpace.single (Fin.castAdd 2 k) (1 : ℝ) (Fin.castAdd 2 j)
    rw [EuclideanSpace.single_apply k (1 : ℝ) j,
      EuclideanSpace.single_apply (Fin.castAdd 2 k) (1 : ℝ) (Fin.castAdd 2 j)]
    by_cases hj : j = k
    · subst j
      rw [ite_eq_left (rfl : k = k), ite_eq_left (rfl : Fin.castAdd 2 k = Fin.castAdd 2 k)]
    · have hn : Fin.castAdd 2 j ≠ Fin.castAdd 2 k := by
        intro h
        have hval : j.val = k.val := congrArg (fun z : Fin 4 => z.val) h
        exact hj (Fin.ext hval)
      rw [ite_eq_right hj, ite_eq_right hn]
  · intro j
    change join2 ((EuclideanSpace.basisFun (Fin 2) ℝ) k) 0 (Fin.natAdd 2 j) =
      unit (Fin.castAdd 2 k) (Fin.natAdd 2 j)
    have hn : Fin.natAdd 2 j ≠ Fin.castAdd 2 k := by
      intro h
      have he : 2 + j.val = k.val := congrArg (fun z : Fin 4 => z.val) h
      omega
    rw [join2_right, PiLp.zero_apply]
    change (0 : ℝ) = EuclideanSpace.single (Fin.castAdd 2 k) (1 : ℝ) (Fin.natAdd 2 j)
    rw [EuclideanSpace.single_apply (Fin.castAdd 2 k) (1 : ℝ) (Fin.natAdd 2 j), ite_eq_right hn]

private noncomputable def sheetEval (i j : Fin 4) (v : Plane) :
    (Plane →L[ℝ] Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp
    ((ContinuousLinearMap.apply ℝ Plane (unit j)).comp
      (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) v))

theorem sheetSlot_smooth {U : Set Plane} {B : Connection Plane} (hB : ContDiffOn ℝ ∞ B U)
    (i j : Fin 4) (v : Plane) : ContDiffOn ℝ ∞ (sheetSlot B i j v) (axisBase ⁻¹' U) := by
  have hMap : MapsTo inclAxis (axisBase ⁻¹' U) U := fun _ hx => hx
  exact (sheetEval i j v).contDiff.comp_contDiffOn
    (hB.comp inclAxis.contDiff.contDiffOn hMap)

private theorem eval_axis_fderiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : Plane → Y) (t : Axis2 →L[ℝ] Plane) (x : Axis2)
    (h : DifferentiableAt ℝ B (t x)) (L : Y →L[ℝ] ℝ) (w : Axis2) :
    fderiv ℝ (L ∘ B ∘ ⇑t) x w = L (fderiv ℝ B (t x) (t w)) := by
  have h1 := h.comp x t.differentiableAt
  rw [fderiv_comp x L.differentiableAt h1, fderiv_comp x h t.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  rfl

theorem sheetSlot_derivative {U : Set Plane} {B : Connection Plane} (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (i j : Fin 4) (v : Plane) (x : Axis2)
    (hx : axisBase x ∈ U) (w : Axis2) :
    fderiv ℝ (sheetSlot B i j v) x w = fderiv ℝ B (axisBase x) (axisBase w) v (unit j) i := by
  have hd : DifferentiableAt ℝ B (inclAxis x) :=
    (hB.contDiffAt (hU.mem_nhds (show inclAxis x ∈ U from hx))).differentiableAt (by simp)
  exact eval_axis_fderiv B inclAxis x hd (sheetEval i j v) w

theorem sheet_weight_good {U : Set Plane} {b : Plane → ℝ} (hb : ContDiff ℝ ∞ b)
    (hk : HasCompactSupport b) (hK : tsupport b ⊆ U) :
    let f := fun x : Axis2 => b (axisBase x) ^ 2
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ axisBase ⁻¹' U := by
  let f : Axis2 → ℝ := fun x => b (axisBase x) ^ 2
  have hs : tsupport f ⊆ inclAxis ⁻¹' tsupport b := by
    apply closure_minimal _ ((isClosed_tsupport b).preimage inclAxis.continuous)
    intro x hx
    by_contra hout
    have hb₀ : b (axisBase x) = 0 := image_eq_zero_of_notMem_tsupport (show axisBase x ∉ tsupport b from hout)
    exact hx (by simp [f, hb₀])
  have hAnti : AntilipschitzWith 1 inclAxis :=
    inclAxis.antilipschitz_of_bound (by
      intro x
      change ‖x‖ ≤ (1 : ℝ) * ‖axisBase x‖
      rw [one_mul, axisBase_norm])
  have hComp : IsCompact (inclAxis ⁻¹' tsupport b) :=
    (hAnti.isClosedEmbedding inclAxis.uniformContinuous).isCompact_preimage hk
  exact ⟨(hb.comp inclAxis.contDiff).pow 2,
    hComp.of_isClosed_subset (isClosed_tsupport f) hs, fun _ hx => hK (hs hx)⟩

#print axioms Knot036.Chart.sheetSlot
#print axioms Knot036.Chart.inclAxis
#print axioms Knot036.Chart.inclAxis_apply
#print axioms Knot036.Chart.inclAxis_unit
#print axioms Knot036.Chart.sheetSlot_smooth
#print axioms Knot036.Chart.sheetSlot_derivative
#print axioms Knot036.Chart.sheet_weight_good

end Knot036.Chart
