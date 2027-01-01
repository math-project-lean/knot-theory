import KnotHolonomy.P002I02.OriginalNativeAdjointDeck

/-! Actual inverse and composite arrows on the unchanged original atlas.
Every equation is about the original maps and fibre readouts. The raw arrow
record retains total extensions outside its open domain; these constructions
do not assert literal record involutivity outside that domain. In particular
this module does not construct the full NativeAtlasLaws port. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem originalNativeFiber_transport_inverse
    {q r : ASDGeometry.Complement S.completion} (h : q = r)
    (T : ASDAdjoint.Fiber S.bundle q) : (h.symm ▸ (h ▸ T)) = T := by
  cases h
  rfl

theorem originalNativeFiber_transport_trans
    {q r t : ASDGeometry.Complement S.completion} (h : q = r) (k : r = t)
    (T : ASDAdjoint.Fiber S.bundle q) : (k ▸ (h ▸ T)) = (h.trans k ▸ T) := by
  cases h
  cases k
  rfl

theorem originalNativeOffAxis_transport_val {i j : OriginalNativeChart S} (h : i = j)
    (z : OriginalNativeOffAxis S i) : (h ▸ z : OriginalNativeOffAxis S j).val = z.val := by
  cases h
  rfl

theorem originalNativeOffAxis_transport_point {i j : OriginalNativeChart S} (h : i = j)
    (z : OriginalNativeOffAxis S i) :
    originalNativePoint S j (h ▸ z) = originalNativePoint S i z := by
  cases h
  rfl

theorem originalNativeFrame_chartTransport {i j : OriginalNativeChart S} (h : i = j)
    (z : OriginalNativeOffAxis S i) (T : ASDAdjoint.Fiber S.bundle (originalNativePoint S i z)) :
    originalNativeFrame S j (h ▸ z) ((originalNativeOffAxis_transport_point S h z).symm ▸ T) =
      originalNativeFrame S i z T := by
  cases h
  rfl

def originalNativeInverseArrow (F : OriginalNativeArrow S) : OriginalNativeArrow S where
  sourceChart := F.targetChart
  targetChart := F.sourceChart
  change := F.change.symm
  source_subset := F.target_subset
  target_subset := F.source_subset
  smooth := F.smooth_inverse
  smooth_inverse := F.smooth
  base_agreement := by
    intro x hx
    have h := F.base_agreement (F.change.symm x) (F.change.map_target hx)
    rw [F.change.right_inv hx] at h
    exact h.symm
  linear := fun x => (F.linear (F.change.symm x)).symm
  linear_smooth := F.linear_inverse_smooth.comp F.smooth_inverse (fun _ hx => F.change.map_target hx)
  linear_inverse_smooth := by
    change ContDiffOn ℝ ∞
      ((fun x => (F.linear x).toContinuousLinearEquiv.toContinuousLinearMap) ∘ F.change.symm)
      F.change.target
    exact F.linear_smooth.comp F.smooth_inverse (fun _ hx => F.change.map_target hx)
  actual_transition := by
    intro z w hz hw hbase T
    have hws : w.val ∈ F.change.source := by
      rw [hw]
      exact F.change.map_target hz
    have hzw : z.val = F.change w.val := by
      rw [hw, F.change.right_inv hz]
    have h := F.actual_transition w z hws hzw hbase.symm (hbase.symm ▸ T)
    have hc : (hbase.symm.symm ▸ (hbase.symm ▸ T)) = T :=
      originalNativeFiber_transport_inverse S hbase.symm T
    rw [hc] at h
    change (F.linear (F.change.symm z.val)).symm (originalNativeFrame S F.targetChart z T) = _
    rw [← hw]
    apply (F.linear w.val).injective
    rw [(F.linear w.val).apply_symm_apply]
    exact h.symm

theorem originalNativeInverseArrow_source (F : OriginalNativeArrow S) :
    (originalNativeInverseArrow S F).sourceChart = F.targetChart := rfl

theorem originalNativeInverseArrow_target (F : OriginalNativeArrow S) :
    (originalNativeInverseArrow S F).targetChart = F.sourceChart := rfl

theorem originalNativeInverseArrow_mem (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ F.change.source) :
    F.change x ∈ (originalNativeInverseArrow S F).change.source :=
  F.change.map_source hx

theorem originalNativeInverseArrow_apply (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ F.change.source) :
    (originalNativeInverseArrow S F).change (F.change x) = x :=
  F.change.left_inv hx

/-- The double inverse retains the actual colour map on its original source.
No equality of arbitrary off-domain total extensions is asserted. -/
theorem originalNativeInverseArrow_double_linear (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ F.change.source) :
    (originalNativeInverseArrow S (originalNativeInverseArrow S F)).linear x = F.linear x := by
  change ((F.linear (F.change.symm (F.change x))).symm).symm = F.linear x
  rw [F.change.left_inv hx, LinearIsometryEquiv.symm_symm]

def originalNativeComposeArrow (F G : OriginalNativeArrow S)
    (hFG : F.targetChart = G.sourceChart) : OriginalNativeArrow S where
  sourceChart := F.sourceChart
  targetChart := G.targetChart
  change := F.change.trans G.change
  source_subset := fun _ hx => F.source_subset hx.1
  target_subset := fun _ hx => G.target_subset hx.1
  smooth := G.smooth.comp (F.smooth.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
  smooth_inverse := F.smooth_inverse.comp (G.smooth_inverse.mono (fun _ hx => hx.1))
    (fun _ hx => hx.2)
  base_agreement := by
    intro x hx
    change originalNativeProjection S G.targetChart (G.change (F.change x)) = _
    rw [G.base_agreement (F.change x) hx.2, ← hFG, F.base_agreement x hx.1]
  linear := fun x => (F.linear x).trans (G.linear (F.change x))
  linear_smooth := by
    exact (G.linear_smooth.comp (F.smooth.mono (fun _ hx => hx.1))
      (fun _ hx => hx.2)).clm_comp (F.linear_smooth.mono (fun _ hx => hx.1))
  linear_inverse_smooth := by
    exact (F.linear_inverse_smooth.mono (fun _ hx => hx.1)).clm_comp
      (G.linear_inverse_smooth.comp (F.smooth.mono (fun _ hx => hx.1))
        (fun _ hx => hx.2))
  actual_transition := by
    intro z w hz hw hbase T
    let y := originalNativeArrowPoint S F z hz.1
    let hyG : OriginalNativeOffAxis S G.sourceChart := hFG ▸ y
    have hyGval : hyG.val = F.change z.val := originalNativeOffAxis_transport_val S hFG y
    have hbF := originalNativeArrowPoint_base S F z hz.1
    have hbY : originalNativePoint S G.sourceChart hyG = originalNativePoint S F.targetChart y :=
      originalNativeOffAxis_transport_point S hFG y
    have hbG : originalNativePoint S G.targetChart w = originalNativePoint S G.sourceChart hyG :=
      hbase.trans (hbY.trans hbF).symm
    have h1 := F.actual_transition z y hz.1 rfl hbF T
    have h2 := G.actual_transition hyG w (by rw [hyGval]; exact hz.2)
      (by rw [hyGval]; exact hw) hbG ((hbY.trans hbF).symm ▸ T)
    have hcast : hbG.symm ▸ ((hbY.trans hbF).symm ▸ T) = hbase.symm ▸ T :=
      originalNativeFiber_transport_trans S (hbY.trans hbF).symm hbG.symm T
    have hframe : originalNativeFrame S G.sourceChart hyG ((hbY.trans hbF).symm ▸ T) =
        originalNativeFrame S F.targetChart y (hbF.symm ▸ T) := by
      have hc := originalNativeFiber_transport_trans S hbF.symm hbY.symm T
      rw [← hc]
      exact originalNativeFrame_chartTransport S hFG y (hbF.symm ▸ T)
    rw [hcast, hframe, hyGval, ← h1] at h2
    exact h2

theorem originalNativeComposeArrow_source (F G : OriginalNativeArrow S)
    (hFG : F.targetChart = G.sourceChart) :
    (originalNativeComposeArrow S F G hFG).sourceChart = F.sourceChart := rfl

theorem originalNativeComposeArrow_target (F G : OriginalNativeArrow S)
    (hFG : F.targetChart = G.sourceChart) :
    (originalNativeComposeArrow S F G hFG).targetChart = G.targetChart := rfl

theorem originalNativeComposeArrow_mem (F G : OriginalNativeArrow S)
    (hFG : F.targetChart = G.sourceChart) (x : Model 4)
    (hx : x ∈ F.change.source) (hy : F.change x ∈ G.change.source) :
    x ∈ (originalNativeComposeArrow S F G hFG).change.source := ⟨hx, hy⟩

theorem originalNativeComposeArrow_apply (F G : OriginalNativeArrow S)
    (hFG : F.targetChart = G.sourceChart) (x : Model 4) :
    (originalNativeComposeArrow S F G hFG).change x = G.change (F.change x) := rfl

#print axioms originalNativeInverseArrow
#print axioms originalNativeComposeArrow

end KnotHolonomy.P002I02
