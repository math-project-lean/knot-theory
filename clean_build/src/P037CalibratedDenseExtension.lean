import P037CalibratedActionCharts

/-! Strict calibrated positivity extends from an actual dense subset because
the true partial-diffeomorphism Jacobian cannot vanish. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Calibration
open P037NativeAtlas

variable {m : ℕ}
  (e : PartialDiffeomorph 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (NativeE m) (NativeE m) ∞)

theorem partial_det_ne_zero (z : NativeE m) (hz : z ∈ e.source) :
    (fderiv ℝ e z).det ≠ 0 := by
  let D := (e.isLocalDiffeomorphAt 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) ∞ hz).mfderivToContinuousLinearEquiv (by simp)
  have hD : D.toContinuousLinearMap = fderiv ℝ e z := by
    rw [IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe,mfderiv_eq_fderiv]
    rfl
  rw [←hD]
  change D.toLinearEquiv.toLinearMap.det ≠ 0
  intro h
  have he := D.toLinearEquiv.det_mul_det_symm
  rw [h,zero_mul] at he
  exact zero_ne_one he

theorem partial_det_continuousAt (z : NativeE m) (hz : z ∈ e.source) :
    ContinuousAt (fun a => (fderiv ℝ e a).det) z :=
  ContinuousLinearMap.continuous_det.continuousAt.comp
    ((e.contMDiffOn_toFun.contDiffOn.contDiffAt (e.open_source.mem_nhds hz)).continuousAt_fderiv (by simp))

theorem positive_of_dense_signed
    (ε δ : NativeE m → ℝ)
    (hε : ∀ z ∈ e.source, (ε z)^2=1)
    (hδ : ∀ z ∈ e.target, (δ z)^2=1)
    (cε : ∀ z ∈ e.source, ∀ᶠ a in 𝓝 z, ε a=ε z)
    (cδ : ∀ z ∈ e.target, ∀ᶠ a in 𝓝 z, δ a=δ z)
    (D : Set e.source) (hD : Dense D)
    (hp : ∀ z ∈ D, 0 < δ (e z.val) * (fderiv ℝ e z.val).det * ε z.val)
    (z : NativeE m) (hz : z ∈ e.source) :
    0 < δ (e z) * (fderiv ℝ e z).det * ε z := by
  let f := fun a => δ (e a) * (fderiv ℝ e a).det * ε a
  have hf : ContinuousOn f e.source := by
    intro a ha
    have hcδ : ContinuousAt δ (e a) := Filter.EventuallyEq.continuousAt (cδ (e a) (e.map_source ha))
    have hcε : ContinuousAt ε a := Filter.EventuallyEq.continuousAt (cε a ha)
    exact ((hcδ.comp
      ((e.contMDiffOn_toFun.contDiffOn.contDiffAt (e.open_source.mem_nhds ha)).continuousAt)).mul
        (partial_det_continuousAt e a ha) |>.mul hcε).continuousWithinAt
  have hn : ∀ a ∈ e.source, f a ≠ 0 := by
    intro a ha
    have he : ε a ≠ 0 := by
      intro h
      have H := hε a ha
      rw [h,zero_pow (by decide)] at H
      exact zero_ne_one H
    have hd : δ (e a) ≠ 0 := by
      intro h
      have H := hδ (e a) (e.map_source ha)
      rw [h,zero_pow (by decide)] at H
      exact zero_ne_one H
    exact mul_ne_zero (mul_ne_zero hd (partial_det_ne_zero e a ha)) he
  exact GC01.positive_on_chart_domain_of_dense_nonzero e.source f hf D hD hp hn z hz

/-- Pull back an actual dense native set through an inverse chart on any
open subdomain of that chart target. -/
theorem dense_inverse_chart {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (C : OpenPartialHomeomorph X E) (V : Set E) (hV : IsOpen V)
    (hVC : V ⊆ C.target) (D : Set X) (hD : Dense D) :
    Dense {z : V | C.symm z.val ∈ D} := by
  have hinc : IsOpenMap (Set.inclusion hVC) := hV.isOpenMap_inclusion hVC
  have hmap : IsOpenMap (fun z : V => C.symm z.val) :=
    C.symm.isOpenEmbedding_restrict.isOpenMap.comp hinc
  exact hD.preimage hmap

#print axioms partial_det_ne_zero
#print axioms positive_of_dense_signed
#print axioms dense_inverse_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Calibration
