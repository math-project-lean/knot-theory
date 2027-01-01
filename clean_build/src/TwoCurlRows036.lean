import AreaCurl036
import TargetRealize
import RawDensity036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open Real

variable {U : Set Plane} {B : Connection Plane} {b : Plane → ℝ}
    {Γ : TangentConn} {R : Plane → Frame4} {h : Plane → ℝ}

def sheetCommuting (U : Set Plane) (B : Connection Plane) :=
  ∀ x : Axis2, axisBase x ∈ U →
    B (axisBase x) (unit 0) * B (axisBase x) (unit 1) =
      B (axisBase x) (unit 1) * B (axisBase x) (unit 0)

private theorem cancel_density (b J t n : ℝ) (hJ : 0 < J) :
    b^2 / J * (J * t / (-2 * π)) = b^2 * t / (-2 * π) ∧
    b^2 / J * (n * (J * t / (-2 * π))) = n * (b^2 * t / (-2 * π)) := by
  constructor <;> field_simp <;> ring

theorem two_curl_integrals (n : ℕ) (d : FrameFacts U R Γ h)
    (ha : ∀ x, axisBase x ∈ U → ∃ a, axisFrame (R (axisBase x)) a)
    (hj : ∀ x, axisBase x ∈ U → 0 < axisDet (R (axisBase x)))
    (hc : sheetCommuting U (frameConn Γ R))
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hK : tsupport b ⊆ U) :
    let M := axisR R Γ
    let J := fun x => axisDet (R x)
    (∫ u, rowEuler (M (axisBase u)) (b (axisBase u)) (J (axisBase u))) =
      (∫ u, boundaryRow b (frameConn Γ R) 1 0 u) ∧
    (∫ u, rowNormal n (M (axisBase u)) (b (axisBase u)) (J (axisBase u))) =
      n * (∫ u, boundaryRow b (frameConn Γ R) 3 2 u) := by
  let B := frameConn Γ R
  let t := fun (i j : Fin 4) => planarCurl (axialSlot B i j 0) (axialSlot B i j 1)
  constructor
  · rw [← axial_boundary_integral d.domain d.smooth hb hk hK 1 0]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : axisBase x ∈ U
    · obtain ⟨a,hr⟩ := ha x hx
      have hM : axisR R Γ (axisBase x) 0 0 =
          axisDet (R (axisBase x)) * t 1 0 x :=
        field_on_basis d.domain d.smooth 1 0 x hx _ a hr (hc x hx)
      unfold rowEuler tangentValue
      rw [hM]
      exact (cancel_density _ _ _ n (hj x hx)).1
    · have hz := image_eq_zero_of_notMem_tsupport (fun h => hx (hK h))
      simp only [rowEuler,axialWeight,hz,zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul]
  · rw [← axial_boundary_integral d.domain d.smooth hb hk hK 3 2,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : axisBase x ∈ U
    · obtain ⟨a,hr⟩ := ha x hx
      have hM : axisR R Γ (axisBase x) 0 3 =
          axisDet (R (axisBase x)) * t 3 2 x :=
        field_on_basis d.domain d.smooth 3 2 x hx _ a hr (hc x hx)
      unfold rowNormal normalValue
      rw [hM]
      exact (cancel_density _ _ _ n (hj x hx)).2
    · have hz := image_eq_zero_of_notMem_tsupport (fun h => hx (hK h))
      simp only [rowNormal,axialWeight,hz,zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul,mul_zero]

#print axioms sheetCommuting
#print axioms two_curl_integrals
end Knot036.Chart
end
