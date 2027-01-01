import P037OrientedChartRefinement

/-! A genuine global coordinate diffeomorphism supplies calibrated signs for
any actual partial-diffeomorphic cover. Every sign is the determinant sign
of the actual inverse chart followed by the global coordinates; smoothness,
nonzero Jacobian and all overlap laws are consequences of those maps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037GlobalCalibration
open P037NativeAtlas
universe u
variable {m : ℕ} {M ι : Type u} {EM HM : Type*} [TopologicalSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [ChartedSpace HM M] (I : ModelWithCorners ℝ EM HM)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (F : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)

def chartGlobal (i : ι) :
    PartialDiffeomorph 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (NativeE m) (NativeE m) ∞ :=
  (C i).symm.trans F.toPartialDiffeomorph

theorem chartGlobal_source (i : ι) : (chartGlobal I C F i).source = (C i).target := by
  change (C i).target ∩ (C i).symm ⁻¹' univ = (C i).target
  simp

theorem chartGlobal_smoothAt (i : ι) (z : NativeE m) (hz : z ∈ (C i).target) :
    ContDiffAt ℝ ∞ (chartGlobal I C F i) z :=
  (contMDiffOn_iff_contDiffOn.mp (chartGlobal I C F i).contMDiffOn_toFun).contDiffAt
    ((chartGlobal I C F i).open_source.mem_nhds ((chartGlobal_source I C F i).symm ▸ hz))

def jacobian (i : ι) (z : NativeE m) : ℝ := (fderiv ℝ (chartGlobal I C F i) z).det

theorem jacobian_ne_zero (i : ι) (z : NativeE m) (hz : z ∈ (C i).target) :
    jacobian I C F i z ≠ 0 := by
  have hz' : z ∈ (chartGlobal I C F i).source := (chartGlobal_source I C F i).symm ▸ hz
  let D := ((chartGlobal I C F i).isLocalDiffeomorphAt 𝓘(ℝ,NativeE m)
    𝓘(ℝ,NativeE m) ∞ hz').mfderivToContinuousLinearEquiv (by simp)
  have hD : D.toContinuousLinearMap = fderiv ℝ (chartGlobal I C F i) z := by
    rw [IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe,mfderiv_eq_fderiv]
    rfl
  unfold jacobian
  rw [←hD]
  change D.toLinearEquiv.toLinearMap.det ≠ 0
  intro h
  have he := D.toLinearEquiv.det_mul_det_symm
  rw [h,zero_mul] at he
  exact zero_ne_one he

theorem jacobian_continuousAt (i : ι) (z : NativeE m) (hz : z ∈ (C i).target) :
    ContinuousAt (jacobian I C F i) z :=
  ContinuousLinearMap.continuous_det.continuousAt.comp
    ((chartGlobal_smoothAt I C F i z hz).continuousAt_fderiv (by simp))

theorem jacobian_transition (i j : ι) (z : NativeE m)
    (hz : z ∈ (overlap I C i j).source) :
    jacobian I C F i z = jacobian I C F j (overlap I C i j z) *
      (fderiv ℝ (overlap I C i j) z).det := by
  have he : (chartGlobal I C F j ∘ overlap I C i j) =ᶠ[𝓝 z] chartGlobal I C F i := by
    filter_upwards [(overlap I C i j).open_source.mem_nhds hz] with w hw
    change F ((C j).symm (C j ((C i).symm w))) = F ((C i).symm w)
    exact congrArg F ((C j).left_inv hw.2)
  have hR : DifferentiableAt ℝ (overlap I C i j) z :=
    ((contMDiffOn_iff_contDiffOn.mp (overlap I C i j).contMDiffOn_toFun).contDiffAt
      ((overlap I C i j).open_source.mem_nhds hz)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (chartGlobal I C F j) (overlap I C i j z) :=
    (chartGlobal_smoothAt I C F j _ ((C j).map_source hz.2)).differentiableAt (by simp)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hG hR] at hd
  have hdet := congrArg (fun D : NativeE m →L[ℝ] NativeE m => D.det) hd
  change ((fderiv ℝ (chartGlobal I C F j) (overlap I C i j z)).toLinearMap.comp
    (fderiv ℝ (overlap I C i j) z).toLinearMap).det = _ at hdet
  rw [LinearMap.det_comp] at hdet
  exact hdet.symm

def coordinateSign (i : ι) (z : NativeE m) : ℝ :=
  if 0 < jacobian I C F i z then 1 else -1

theorem coordinateSign_square (i : ι) (z : NativeE m) : (coordinateSign I C F i z)^2 = 1 := by
  unfold coordinateSign
  split_ifs <;> norm_num

theorem coordinateSign_jacobian_pos (i : ι) (z : NativeE m) (hz : z ∈ (C i).target) :
    0 < coordinateSign I C F i z * jacobian I C F i z := by
  unfold coordinateSign
  split_ifs with h
  · simpa using h
  · have hn : jacobian I C F i z < 0 :=
      lt_of_le_of_ne (le_of_not_gt h) (jacobian_ne_zero I C F i z hz)
    simpa using neg_pos.mpr hn

theorem coordinateSign_locallyConstant (i : ι) (z : NativeE m) (hz : z ∈ (C i).target) :
    ∀ᶠ w in 𝓝 z, coordinateSign I C F i w = coordinateSign I C F i z := by
  have hc := jacobian_continuousAt I C F i z hz
  by_cases h : 0 < jacobian I C F i z
  · filter_upwards [continuousAt_const.eventually_lt hc h] with w hw
    simp only [coordinateSign,if_pos h,if_pos hw]
  · have hn : jacobian I C F i z < 0 :=
      lt_of_le_of_ne (le_of_not_gt h) (jacobian_ne_zero I C F i z hz)
    filter_upwards [hc.eventually_lt continuousAt_const hn] with w hw
    simp only [coordinateSign,if_neg h,if_neg (not_lt_of_gt hw)]

theorem coordinateSign_calibrated (i j : ι) (z : NativeE m)
    (hz : z ∈ (overlap I C i j).source) :
    0 < coordinateSign I C F i z * coordinateSign I C F j (overlap I C i j z) *
      (fderiv ℝ (overlap I C i j) z).det := by
  have hi := coordinateSign_jacobian_pos I C F i z hz.1
  have hj := coordinateSign_jacobian_pos I C F j (overlap I C i j z) ((C j).map_source hz.2)
  have hp := mul_pos hi hj
  have he : (coordinateSign I C F i z * jacobian I C F i z) *
      (coordinateSign I C F j (overlap I C i j z) * jacobian I C F j (overlap I C i j z)) =
      (coordinateSign I C F i z * coordinateSign I C F j (overlap I C i j z) *
        (fderiv ℝ (overlap I C i j) z).det) * (jacobian I C F j (overlap I C i j z))^2 := by
    rw [jacobian_transition I C F i j z hz]
    ring
  rw [he] at hp
  exact pos_of_mul_pos_left hp (sq_nonneg _)

def sourceSign (i : ι) (p : (C i).source) : ℝ := coordinateSign I C F i (C i p.val)

theorem sourceSign_square (i : ι) (p : (C i).source) : (sourceSign I C F i p)^2=1 :=
  coordinateSign_square I C F i (C i p.val)

theorem sourceSign_locallyConstant (i : ι) : IsLocallyConstant (sourceSign I C F i) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  have hc : ContinuousAt (fun q : (C i).source => C i q.val) p :=
    ((C i).toOpenPartialHomeomorph.continuousAt p.property).comp continuous_subtype_val.continuousAt
  exact hc.eventually (coordinateSign_locallyConstant I C F i (C i p.val) ((C i).map_source p.property))

theorem sourceSign_calibrated (i j : ι) (p : M)
    (hi : p ∈ (C i).source) (hj : p ∈ (C j).source) :
    0 < sourceSign I C F i ⟨p,hi⟩ * sourceSign I C F j ⟨p,hj⟩ *
      (fderiv ℝ (overlap I C i j) (C i p)).det := by
  have hz : C i p ∈ (overlap I C i j).source := by
    refine ⟨(C i).map_source hi,?_⟩
    change (C i).symm (C i p) ∈ (C j).source
    exact ((C i).toPartialEquiv.left_inv hi).symm ▸ hj
  have h := coordinateSign_calibrated I C F i j (C i p) hz
  have he : overlap I C i j (C i p)=C j p := congrArg (C j) ((C i).left_inv hi)
  rw [he] at h
  exact h

#print axioms jacobian_transition
#print axioms sourceSign_locallyConstant
#print axioms sourceSign_calibrated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037GlobalCalibration
