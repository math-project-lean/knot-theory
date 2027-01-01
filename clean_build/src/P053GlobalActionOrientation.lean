import P037GlobalCoordinateCalibration
import P037GlobalSignedCore

/-! Actual global calibrated orientation from a proved linear conjugacy.
Every Jacobian below is the derivative of the genuine global action in
two real atlas charts; no orientation conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053GlobalCalibration
open P037NativeAtlas P037OriginalFlat P037GlobalCalibration
universe u
variable {m n : ℕ} {M ι : Type u} {EM HM : Type*} [TopologicalSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [ChartedSpace HM M] (I : ModelWithCorners ℝ EM HM)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (F : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (base : ZMod n → Diffeomorph I I M M ∞)
  (R : ZMod n → (NativeE m) ≃L[ℝ] (NativeE m))
  (conjugate : ∀ k p, F (base k p) = R k (F p))

include conjugate in
theorem jacobian_global_action (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z ∈ (globalDeckChange I C base k i j).source) :
    jacobian I C F j (globalDeckChange I C base k i j z) *
      (fderiv ℝ (globalDeckChange I C base k i j) z).det =
      (R k).toLinearMap.det * jacobian I C F i z := by
  let G := globalDeckChange I C base k i j
  have he : (chartGlobal I C F j ∘ G) =ᶠ[𝓝 z] (R k ∘ chartGlobal I C F i) := by
    filter_upwards [G.open_source.mem_nhds hz] with w hw
    change F ((C j).symm (C j (base k ((C i).symm w)))) = R k (F ((C i).symm w))
    have hmem : base k ((C i).symm w) ∈ (C j).source := hw.2
    exact (congrArg F ((C j).left_inv hmem)).trans (conjugate k _)
  have hG : DifferentiableAt ℝ G z :=
    (G.contMDiffOn_toFun.contDiffOn.contDiffAt (G.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hi := (chartGlobal_smoothAt I C F i z hz.1.1).differentiableAt (by simp)
  have hj := (chartGlobal_smoothAt I C F j (G z) ((C j).map_source hz.2)).differentiableAt (by simp)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hj hG] at hd
  change _ = fderiv ℝ ((R k).toContinuousLinearMap ∘ chartGlobal I C F i) z at hd
  rw [fderiv_comp z (R k).toContinuousLinearMap.differentiableAt hi,
    (R k).toContinuousLinearMap.fderiv] at hd
  have h := congrArg (fun D : NativeE m →L[ℝ] NativeE m => D.det) hd
  change ((fderiv ℝ (chartGlobal I C F j) (G z)).toLinearMap.comp
    (fderiv ℝ G z).toLinearMap).det =
    ((R k).toLinearMap.comp (fderiv ℝ (chartGlobal I C F i) z).toLinearMap).det at h
  rw [LinearMap.det_comp,LinearMap.det_comp] at h
  exact h

include conjugate in
theorem coordinateSign_global_action (positive : ∀ k, 0 < (R k).toLinearMap.det)
    (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z ∈ (globalDeckChange I C base k i j).source) :
    0 < coordinateSign I C F j (globalDeckChange I C base k i j z) *
      (fderiv ℝ (globalDeckChange I C base k i j) z).det * coordinateSign I C F i z := by
  let G := globalDeckChange I C base k i j
  have hi := coordinateSign_jacobian_pos I C F i z hz.1.1
  have hj := coordinateSign_jacobian_pos I C F j (G z) ((C j).map_source hz.2)
  have hd := jacobian_global_action I C F base R conjugate k i j z hz
  have hp := mul_pos (mul_pos hj hi) (positive k)
  have he : (coordinateSign I C F j (G z) * jacobian I C F j (G z)) *
      (coordinateSign I C F i z * jacobian I C F i z) * (R k).toLinearMap.det =
      (coordinateSign I C F j (G z) * (fderiv ℝ G z).det * coordinateSign I C F i z) *
        (jacobian I C F j (G z))^2 := by
    calc
      _ = (coordinateSign I C F j (G z) * coordinateSign I C F i z * jacobian I C F j (G z)) *
        ((R k).toLinearMap.det * jacobian I C F i z) := by ring
      _ = _ := by rw [←hd];ring
  rw [he] at hp
  exact pos_of_mul_pos_left hp (sq_nonneg _)

/-- The actual linear iterate with its exact function iterate and determinant. -/
def linearIterate (R : (NativeE m) ≃L[ℝ] (NativeE m)) : ℕ → (NativeE m) ≃L[ℝ] (NativeE m)
  := Nat.rec (ContinuousLinearEquiv.refl ℝ _) (fun _ prev => prev.trans R)

theorem linearIterate_value (R : (NativeE m) ≃L[ℝ] (NativeE m)) (j : ℕ) (p : NativeE m) :
    linearIterate R j p = R^[j] p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change R (linearIterate R j p) = _
    rw [ih,Function.iterate_succ_apply']

theorem linearIterate_positive (R : (NativeE m) ≃L[ℝ] (NativeE m))
    (hR : 0 < R.toLinearMap.det) (j : ℕ) : 0 < (linearIterate R j).toLinearMap.det := by
  induction j with
  | zero =>
    change 0 < (LinearMap.id : NativeE m →ₗ[ℝ] NativeE m).det
    simp
  | succ j ih =>
    change 0 < (R.toLinearMap.comp (linearIterate R j).toLinearMap).det
    rw [LinearMap.det_comp]
    exact mul_pos hR ih

#print axioms coordinateSign_global_action
#print axioms linearIterate_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053GlobalCalibration
