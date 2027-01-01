import DeckTensor036
import RawDensity036


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2660000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Clear
open Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open Real
set_option maxRecDepth 12300

theorem no_pull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T₀ : E ≃ₗᵢ[ℝ] RGB) :
    colourMatrix (colourPull T₀ (ContinuousLinearEquiv.refl ℝ E)) = 1 := by
  have h : colourPull T₀ (ContinuousLinearEquiv.refl ℝ E) = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    change T₀ (T₀.symm v) = v
    rw [T₀.apply_symm_apply]
  rw [h, colourMatrix_one]

theorem no_field (R : Frame4) (y : Plane) :
    colourSix036 (0 : Connection RGB) R y = 0 := by
  funext p
  have h (v w : Plane) : connectionField (0 : Connection RGB) y v w = 0 := by
    simp [connectionField, show (0 : Connection RGB) = (fun _ => 0) by rfl]
  exact (congrArg colourMatrix (h _ _)).trans colourMatrix_zero

theorem spin_even (M : CurvatureArray) (θ : ℝ) :
    spinAverage (-θ) M 0 1 = spinAverage θ M 0 1 := by
  unfold spinAverage
  apply integral_congr_ae
  filter_upwards with z
  simp [normalTerm,axisX,axisY,Real.cos_neg,Real.sin_neg]
  <;> ring_nf <;> simp

theorem clear_sum (m : ℕ) [NeZero m] (b : Plane → ℝ) (R : Plane → Frame4)
    (Γ : TangentConn) (L : ZMod m → Hue) (h : ∀ k, L k = 1) (u : Axis2) :
    (m:ℝ)⁻¹ * (∑ k ∈ Finset.univ.erase (0:ZMod m),
      sheetRow b R Γ 0 (-turnAngle m k) (L k) u) =
    rowBase m (axisR R Γ (axisBase u)) (b (axisBase u)) (axisDet (R (axisBase u))) := by
  simp only [sheetRow,sheetWeight,h,no_field,spin_even,rowBase,clearAverage]
  rw [← Finset.mul_sum, mul_left_comm]

theorem clear_fold (m : ℕ) [NeZero m] (s : ZMod m → Axis2 → ℝ)
    (o : ZMod m → ℝ) (t : Axis2 → ℝ)
    (hs : ∀ k, k ≠ 0 → Integrable (s k) volume ∧ o k = ∫ u, s k u)
    (he : ∀ u, (m : ℝ)⁻¹ * (∑ k ∈ Finset.univ.erase (0 : ZMod m), s k u) = t u) :
    (m : ℝ)⁻¹ * (∑ k ∈ Finset.univ.erase (0 : ZMod m), o k) = ∫ u, t u := by
  let K := Finset.univ.erase (0 : ZMod m)
  have hRow (k : ZMod m) (hk : k ∈ K) := hs k (Finset.mem_erase.mp hk).1
  calc
    _ = (m : ℝ)⁻¹ * (∑ k ∈ K, ∫ u, s k u) :=
      congrArg (fun v : ℝ => (m : ℝ)⁻¹ * v) (Finset.sum_congr rfl (fun k hk => (hRow k hk).2))
    _ = ∫ u, (m : ℝ)⁻¹ * (∑ k ∈ K, s k u) := by
      rw [integral_const_mul, integral_finsetSum K (fun k hk => (hRow k hk).1)]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall he)

#print axioms no_pull
#print axioms no_field
#print axioms spin_even
#print axioms clear_sum
#print axioms clear_fold
end Knot036.Clear
end
