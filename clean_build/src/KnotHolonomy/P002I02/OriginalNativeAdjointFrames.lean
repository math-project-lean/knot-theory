import KnotHolonomy.P002I02.OriginalNativeAdjointDeck
import KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

/-! Every native colour frame is the actual supplied unitary conjugation
on the original rank-two bundle. Consequently its commutator law is proved
on the same physical adjoint fibre, with no assumed Lie isometry. -/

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
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

def originalNativeUnitaryFrame (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    S.bundle.Fiber (originalNativePoint S i z) ≃ₗᵢ[ℂ] SU2Model := by
  cases i with
  | inl p => exact (S.atlas.charts p).unitaryFrame ⟨z.val, z.property⟩
  | inr a =>
      exact S.adjoint.unitaryFrame a (originalRegularPoint S a z.val)
        (originalRegularPoint_mem_frame S a z.val z.property.1)

theorem originalNativeFrame_conjugation (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (T : Fiber S.bundle (originalNativePoint S i z)) :
    AdjointFiber.toEnd SU2Model (originalNativeFrame S i z T) =
      conjugateInFrame S.bundle _ (originalNativeUnitaryFrame S i z) T := by
  cases i with
  | inl p => exact (S.atlas.charts p).frame_conjugation ⟨z.val, z.property⟩ T
  | inr a =>
      exact S.adjoint.frame_conjugation a (originalRegularPoint S a z.val)
        (originalRegularPoint_mem_frame S a z.val z.property.1) T

theorem originalNativeFrame_commutator (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (T U : Fiber S.bundle (originalNativePoint S i z)) :
    originalNativeFrame S i z (actualCommutator _ T U) =
      actualCommutator SU2Model (originalNativeFrame S i z T) (originalNativeFrame S i z U) := by
  apply Subtype.ext
  change AdjointFiber.toEnd SU2Model (originalNativeFrame S i z (actualCommutator _ T U)) =
    AdjointFiber.toEnd SU2Model
      (actualCommutator SU2Model (originalNativeFrame S i z T) (originalNativeFrame S i z U))
  rw [originalNativeFrame_conjugation]
  ext v
  rw [actualCommutator_apply, originalNativeFrame_conjugation, originalNativeFrame_conjugation]
  simp only [conjugateInFrame, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    actualCommutator_apply, map_sub, LinearIsometryEquiv.symm_apply_apply]

theorem originalPhysicalCommutator_transport
    {p q : ASDGeometry.Complement S.completion} (h : p = q) (T U : Fiber S.bundle p) :
    (h ▸ actualCommutator (S.bundle.Fiber p) T U) =
      actualCommutator (S.bundle.Fiber q) (h ▸ T) (h ▸ U) := by
  cases h
  rfl

theorem originalNativeFrameMap_commutator
    (i j : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) (w : OriginalNativeOffAxis S j)
    (hbase : originalNativePoint S j w = originalNativePoint S i z)
    (L : AdjointModel → AdjointModel)
    (hL : ∀ T : Fiber S.bundle (originalNativePoint S i z),
      L (originalNativeFrame S i z T) = originalNativeFrame S j w (hbase.symm ▸ T))
    (a b : AdjointModel) :
    L (actualCommutator SU2Model a b) = actualCommutator SU2Model (L a) (L b) := by
  let T := (originalNativeFrame S i z).symm a
  let U := (originalNativeFrame S i z).symm b
  have hT : originalNativeFrame S i z T = a := (originalNativeFrame S i z).apply_symm_apply a
  have hU : originalNativeFrame S i z U = b := (originalNativeFrame S i z).apply_symm_apply b
  calc
    L (actualCommutator SU2Model a b) =
        L (originalNativeFrame S i z (actualCommutator _ T U)) := by
          rw [originalNativeFrame_commutator, hT, hU]
    _ = originalNativeFrame S j w (hbase.symm ▸ actualCommutator _ T U) := hL _
    _ = originalNativeFrame S j w
        (actualCommutator _ (hbase.symm ▸ T) (hbase.symm ▸ U)) := by
          rw [originalPhysicalCommutator_transport]
    _ = actualCommutator SU2Model
        (originalNativeFrame S j w (hbase.symm ▸ T))
        (originalNativeFrame S j w (hbase.symm ▸ U)) := originalNativeFrame_commutator S j w _ _
    _ = actualCommutator SU2Model (L a) (L b) := by rw [← hL T, ← hL U, hT, hU]

theorem originalNativeArrow_commutator_offAxis (F : OriginalNativeArrow S)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source)
    (a b : AdjointModel) :
    F.linear z.val (actualCommutator SU2Model a b) =
      actualCommutator SU2Model (F.linear z.val a) (F.linear z.val b) :=
  originalNativeFrameMap_commutator S F.sourceChart F.targetChart z
    (originalNativeArrowPoint S F z hz) (originalNativeArrowPoint_base S F z hz)
    (F.linear z.val) (F.actual_transition z (originalNativeArrowPoint S F z hz) hz rfl
      (originalNativeArrowPoint_base S F z hz)) a b

theorem originalNativeArrow_commutator (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ F.change.source) (a b : AdjointModel) :
    F.linear x (actualCommutator SU2Model a b) =
      actualCommutator SU2Model (F.linear x a) (F.linear x b) := by
  have hL := F.linear_smooth.continuousOn
  have ha : ContinuousOn (fun y => F.linear y a) F.change.source :=
    hL.clm_apply continuousOn_const
  have hb : ContinuousOn (fun y => F.linear y b) F.change.source :=
    hL.clm_apply continuousOn_const
  have hf : ContinuousOn (fun y => F.linear y (actualCommutator SU2Model a b)) F.change.source :=
    hL.clm_apply continuousOn_const
  have hg : ContinuousOn
      (fun y => actualCommutator SU2Model (F.linear y a) (F.linear y b)) F.change.source :=
    ((commutatorContinuous SU2Model).continuous.comp_continuousOn ha).clm_apply hb
  apply originalNativeOpenSource_eqOn_of_offAxis S F.sourceChart F.change.open_source
    F.source_subset hf hg ?_ hx
  intro y hy
  exact originalNativeArrow_commutator_offAxis S F ⟨y, hy.2⟩ hy.1 a b

theorem originalNativeOffAxis_nonempty (i : OriginalNativeChart S) :
    Nonempty (OriginalNativeOffAxis S i) := by
  cases i with
  | inl p =>
      obtain ⟨z, hz, _⟩ := originalSurfacePoint_fullUniformizer_lift S.bundle S.atlas p
      have hd := originalNativeOpenSource_subset_closure_offAxis S (Sum.inl p)
        (originalNativeDomain_open S (Sum.inl p)) subset_rfl hz
      obtain ⟨w, hw⟩ := (show (closure (originalNativeDomain S (Sum.inl p) ∩
        originalNativeOffAxisSet S (Sum.inl p))).Nonempty from ⟨z, hd⟩).of_closure
      exact ⟨⟨w, hw.2⟩⟩
  | inr a =>
      exact ⟨⟨(chartAt (Model 4) a) a, originalRegularDomain_self S a,
        (originalRegularPoint S a ((chartAt (Model 4) a) a)).property⟩⟩

theorem originalNativeColourDeck_commutator (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (a b : AdjointModel) :
    originalNativeColourDeck S i g (actualCommutator SU2Model a b) =
      actualCommutator SU2Model (originalNativeColourDeck S i g a)
        (originalNativeColourDeck S i g b) := by
  let z := Classical.choice (originalNativeOffAxis_nonempty S i)
  exact originalNativeFrameMap_commutator S i i z (originalNativeDeckPoint S i g z)
    (originalNativeDeckPoint_base S i g z) (originalNativeColourDeck S i g)
    (fun T => (originalNativeColourDeck_actual S i g z T).symm) a b

#print axioms originalNativeFrame_conjugation
#print axioms originalNativeFrame_commutator
#print axioms originalNativeArrow_commutator
#print axioms originalNativeColourDeck_commutator

end KnotHolonomy.P002I02
