import P053OriginalNativeFrameIsometry
import KnotHolonomy.P002I02.OriginalUnifiedConnectionCoefficients
import KnotHolonomy.P002I02.OriginalCoefficientArrows

/-! Smooth actual colour transport is constructed over any already proved
same-physical-point off-axis coordinate change. The final lift construction
supplies that coordinate change from the original local inverse charts.
No fibre-transition smoothness or isometry is assumed here. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

structure OriginalNativeLocalChange (i j : OriginalNativeChart S) where
  change : OpenPartialHomeomorph (Model 4) (Model 4)
  source_subset : change.source ⊆ originalNativeOffAxisSet S i
  target_subset : change.target ⊆ originalNativeOffAxisSet S j
  smooth : ContDiffOn ℝ ∞ change change.source
  smooth_inverse : ContDiffOn ℝ ∞ change.symm change.target
  base_agreement : ∀ x ∈ change.source,
    originalNativeProjection S j (change x) = originalNativeProjection S i x

def originalAdjointFibreCast {p q : ASDGeometry.Complement S.completion} (h : p = q) :
    ASDAdjoint.Fiber S.bundle p ≃ₗᵢ[ℝ] ASDAdjoint.Fiber S.bundle q := by
  cases h
  exact LinearIsometryEquiv.refl ℝ _

theorem originalAdjointFibreCast_apply {p q : ASDGeometry.Complement S.completion} (h : p = q)
    (T : ASDAdjoint.Fiber S.bundle p) : originalAdjointFibreCast S h T = h ▸ T := by
  cases h
  rfl

variable {i j : OriginalNativeChart S} (F : OriginalNativeLocalChange S i j)

def originalLocalChangeSourcePoint (x : Model 4) (hx : x ∈ F.change.source) :
    OriginalNativeOffAxis S i := ⟨x, F.source_subset hx⟩

def originalLocalChangeTargetPoint (x : Model 4) (hx : x ∈ F.change.source) :
    OriginalNativeOffAxis S j := ⟨F.change x, F.target_subset (F.change.map_source hx)⟩

theorem originalLocalChangePoint_base (x : Model 4) (hx : x ∈ F.change.source) :
    originalNativePoint S j (originalLocalChangeTargetPoint S F x hx) =
      originalNativePoint S i (originalLocalChangeSourcePoint S F x hx) :=
  Subtype.ext (F.base_agreement x hx)

def originalLocalChangeLinear (x : Model 4) :
    ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel := by
  classical
  exact if hx : x ∈ F.change.source then
    ((originalNativeFrameIsometry S i (originalLocalChangeSourcePoint S F x hx)).symm.trans
      (originalAdjointFibreCast S (originalLocalChangePoint_base S F x hx).symm)).trans
        (originalNativeFrameIsometry S j (originalLocalChangeTargetPoint S F x hx))
  else LinearIsometryEquiv.refl ℝ _

theorem originalLocalChangeLinear_actual
    (z : OriginalNativeOffAxis S i) (w : OriginalNativeOffAxis S j)
    (hz : z.val ∈ F.change.source) (hw : w.val = F.change z.val)
    (hbase : originalNativePoint S j w = originalNativePoint S i z)
    (T : ASDAdjoint.Fiber S.bundle (originalNativePoint S i z)) :
    originalLocalChangeLinear S F z.val (originalNativeFrame S i z T) =
      originalNativeFrame S j w (hbase.symm ▸ T) := by
  have hw' : w = originalLocalChangeTargetPoint S F z.val hz := Subtype.ext hw
  subst w
  simp only [originalLocalChangeLinear, dite_eq_left hz, LinearIsometryEquiv.trans_apply]
  change originalNativeFrame S j (originalLocalChangeTargetPoint S F z.val hz)
    (originalAdjointFibreCast S (originalLocalChangePoint_base S F z.val hz).symm
      ((originalNativeFrameIsometry S i z).symm (originalNativeFrameIsometry S i z T))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, originalAdjointFibreCast_apply]

theorem originalLocalChangeLinear_readout (T : ASDAdjoint.Section S.bundle)
    (x : Model 4) (hx : x ∈ F.change.source) :
    originalLocalChangeLinear S F x (originalUnifiedReadout S i T x) =
      originalUnifiedReadout S j T (F.change x) := by
  let z := originalLocalChangeSourcePoint S F x hx
  let w := originalLocalChangeTargetPoint S F x hx
  change originalLocalChangeLinear S F z.val (originalUnifiedReadout S i T z.val) =
    originalUnifiedReadout S j T w.val
  rw [originalUnifiedReadout_eq_frame, originalUnifiedReadout_eq_frame]
  have h := originalLocalChangeLinear_actual S F z w hx rfl
    (originalLocalChangePoint_base S F x hx) (T (originalNativePoint S i z))
  simpa only [originalSection_transport] using h

/-- Auxiliary finite-column operator in the unchanged original colour model. -/
def originalColourColumnAssembly :
    (Fin (Module.finrank ℝ ASDAdjoint.AdjointModel) → ASDAdjoint.AdjointModel) →L[ℝ]
      (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) :=
  LinearMap.toContinuousLinearMap {
    toFun w := (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).toBasis.constrL w
    map_add' a b := by
      ext v
      simp only [Module.Basis.constrL_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib,
        add_apply]
    map_smul' r a := by
      ext v
      simp only [Module.Basis.constrL_apply, Pi.smul_apply, RingHom.id_apply, smul_apply]
      simp only [smul_comm (_ : ℝ) r, Finset.smul_sum] }

theorem originalColourColumnAssembly_basis
    (w : Fin (Module.finrank ℝ ASDAdjoint.AdjointModel) → ASDAdjoint.AdjointModel)
    (k : Fin (Module.finrank ℝ ASDAdjoint.AdjointModel)) :
    originalColourColumnAssembly w ((stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) k) = w k :=
  (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).toBasis.constrL_basis w k

/-- Smoothness of the actual transition is detected by actual global smooth
sections forming a frame at the point; their existence was proved earlier. -/
theorem originalLocalChangeLinear_smooth :
    ContDiffOn ℝ ∞
      (fun x => (originalLocalChangeLinear S F x).toContinuousLinearEquiv.toContinuousLinearMap)
      F.change.source := by
  classical
  intro x hx
  let z := originalLocalChangeSourcePoint S F x hx
  let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  choose T hT hvalue using fun k : Fin (Module.finrank ℝ ASDAdjoint.AdjointModel) =>
    exists_originalUnifiedReadout_value S i z (b k)
  let P : Model 4 → ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel := fun y =>
    originalColourColumnAssembly (fun k => originalUnifiedReadout S i (T k) y)
  let Q : Model 4 → ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel := fun y =>
    originalColourColumnAssembly (fun k => originalUnifiedReadout S j (T k) (F.change y))
  let M : Model 4 → ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel := fun y =>
    (originalLocalChangeLinear S F y).toContinuousLinearEquiv.toContinuousLinearMap
  have hP : ContDiffOn ℝ ∞ P F.change.source :=
    originalColourColumnAssembly.contDiff.comp_contDiffOn (contDiffOn_pi.mpr (fun k =>
      (originalUnifiedReadout_smooth S i (T k) (hT k)).mono F.source_subset))
  have hQ : ContDiffOn ℝ ∞ Q F.change.source :=
    originalColourColumnAssembly.contDiff.comp_contDiffOn (contDiffOn_pi.mpr (fun k =>
      (originalUnifiedReadout_smooth S j (T k) (hT k)).comp F.smooth
        (fun y hy => F.target_subset (F.change.map_source hy))))
  have hPx : P x = ContinuousLinearMap.id ℝ ASDAdjoint.AdjointModel := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro k
    change originalColourColumnAssembly _ (b k) = b k
    rw [originalColourColumnAssembly_basis]
    exact hvalue k
  have hQP : ∀ y ∈ F.change.source, Q y = (M y).comp (P y) := by
    intro y hy
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro k
    change originalColourColumnAssembly _ (b k) =
      originalLocalChangeLinear S F y (originalColourColumnAssembly _ (b k))
    rw [originalColourColumnAssembly_basis, originalColourColumnAssembly_basis]
    exact (originalLocalChangeLinear_readout S F (T k) y hy).symm
  have hPa := hP.contDiffAt (F.change.open_source.mem_nhds hx)
  have hQa := hQ.contDiffAt (F.change.open_source.mem_nhds hx)
  have hinv : (P x).IsInvertible := by
    rw [hPx]
    exact ⟨ContinuousLinearEquiv.refl ℝ ASDAdjoint.AdjointModel, rfl⟩
  have hPi := (hinv.contDiffAt_map_inverse (n := ∞)).comp x hPa
  have heq : (fun y => (Q y).comp (P y).inverse) =ᶠ[𝓝 x] M := by
    filter_upwards [F.change.open_source.mem_nhds hx,
      hPa.continuousAt.eventually hinv.eventually_nhds] with y hy hiy
    rw [hQP y hy, ContinuousLinearMap.comp_assoc, hiy.self_comp_inverse,
      ContinuousLinearMap.comp_id]
  exact ((hQa.clm_comp hPi).congr_of_eventuallyEq heq.symm).contDiffWithinAt

theorem originalLocalChangeLinear_inverse_smooth :
    ContDiffOn ℝ ∞
      (fun x => (originalLocalChangeLinear S F x).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      F.change.source := by
  intro x hx
  have hf := (originalLocalChangeLinear_smooth S F).contDiffAt
    (F.change.open_source.mem_nhds hx)
  have hi : ((originalLocalChangeLinear S F x).toContinuousLinearEquiv.toContinuousLinearMap).IsInvertible :=
    ⟨(originalLocalChangeLinear S F x).toContinuousLinearEquiv, rfl⟩
  simpa only [ASDAdjoint.modelEndNormedAddGroup, ASDAdjoint.modelEndNormedSpace,
    Function.comp_def, ContinuousLinearMap.inverse_equiv,
    ← LinearIsometryEquiv.toContinuousLinearEquiv_symm] using
    ((hi.contDiffAt_map_inverse (n := ∞)).comp x hf).contDiffWithinAt

/-- The actual coloured arrow, with all smoothness proved from original data. -/
def originalNativeLocalChange_toArrow : OriginalNativeArrow S where
  sourceChart := i
  targetChart := j
  change := F.change
  source_subset := fun _ hx => (F.source_subset hx).1
  target_subset := fun _ hx => (F.target_subset hx).1
  smooth := F.smooth
  smooth_inverse := F.smooth_inverse
  base_agreement := F.base_agreement
  linear := originalLocalChangeLinear S F
  linear_smooth := originalLocalChangeLinear_smooth S F
  linear_inverse_smooth := originalLocalChangeLinear_inverse_smooth S F
  actual_transition := originalLocalChangeLinear_actual S F

#print axioms originalLocalChangeLinear_actual
#print axioms originalLocalChangeLinear_smooth
#print axioms originalNativeLocalChange_toArrow

end KnotHolonomy.P002I02
