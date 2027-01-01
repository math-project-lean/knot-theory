import KnotHolonomy.ContractRevision20261029.ActualNormalEndFrameBounds

/-! The SAME locally L2 tensor evaluated on the original actual end
frame remains locally L2. Pairing with a continuous tensor on that
frame also remains locally L2. All bounds and measurability are supplied
by the original geometry; no smooth extension of the frame across the
axis and no regularity of the unknown is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalFrameTensorL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry
open ActualSupportedEndSuspension ActualNormalCovariantMaximalWeak ActualNormalEndFrameBounds

variable {p q : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem boundedFrame_tensor_memLp
    (P : Set (Model 4)) (hP : MeasurableSet P)
    (L : Model 4 → Fin 4 → Model 4) (B : ℝ) (hB : 0 ≤ B)
    (hL : AEStronglyMeasurable L (volume.restrict P))
    (hbound : ∀ z ∈ P, ∀ i, ‖L z i‖ ≤ B)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) W)
    (hT : MemLp T 2 (volume.restrict P)) (index : Fin p → Fin 4) :
    MemLp (fun z => T z (fun a => L z (index a))) 2 (volume.restrict P) := by
  have hc : Continuous (fun x :
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) W) × (Fin 4 → Model 4) =>
      x.1 (fun a => x.2 (index a))) := by fun_prop
  apply (hT.norm.const_mul (B^p)).mono'
    (hc.comp_aestronglyMeasurable (hT.aestronglyMeasurable.prodMk hL))
  filter_upwards [ae_restrict_mem hP] with z hz
  have hh := (T z).le_opNorm_mul_pow_of_le (m := fun a => L z (index a))
    ((pi_norm_le_iff_of_nonneg hB).mpr (fun a => hbound z hz (index a)))
  simpa only [mul_comm] using hh

theorem boundedFrame_tensor_inner_memLp
    (P : Set (Model 4)) (hP : IsCompact P)
    (L : Model 4 → Fin 4 → Model 4) (B : ℝ) (hB : 0 ≤ B)
    (hL : AEStronglyMeasurable L (volume.restrict P))
    (hbound : ∀ z ∈ P, ∀ i, ‖L z i‖ ≤ B)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) W)
    (R : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin q => Model 4) W)
    (hT : MemLp T 2 (volume.restrict P)) (hR : ContinuousOn R P)
    (index : Fin p → Fin 4) (other : Fin q → Fin 4) :
    MemLp (fun z => inner ℝ (T z (fun a => L z (index a)))
      (R z (fun a => L z (other a)))) 2 (volume.restrict P) := by
  have ht := boundedFrame_tensor_memLp P hP.measurableSet L B hB hL hbound T hT index
  obtain ⟨C,hC⟩ := hP.exists_bound_of_continuousOn hR
  have hr : AEStronglyMeasurable (fun z => R z (fun a => L z (other a)))
      (volume.restrict P) :=
    (by fun_prop : Continuous (fun x :
      (ContinuousMultilinearMap ℝ (fun _ : Fin q => Model 4) W) × (Fin 4 → Model 4) =>
      x.1 (fun a => x.2 (other a)))).comp_aestronglyMeasurable
        ((hR.aestronglyMeasurable hP.measurableSet).prodMk hL)
  apply (ht.norm.const_mul (max C 0 * B^q)).mono'
    (continuous_inner.comp_aestronglyMeasurable (ht.aestronglyMeasurable.prodMk hr))
  filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
  have hh : ‖R z (fun a => L z (other a))‖ ≤ max C 0 * B^q := by
    apply ((R z).le_opNorm_mul_pow_of_le
      ((pi_norm_le_iff_of_nonneg hB).mpr (fun a => hbound z hz (other a)))).trans
    exact mul_le_mul_of_nonneg_right ((hC z hz).trans (le_max_left _ _)) (pow_nonneg hB _)
  exact (norm_inner_le_norm _ _).trans (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh
      (norm_nonneg (T z (fun a => L z (index a)))))

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

theorem actualNormalFrame_tensor_inner_locallyL2
    (U : Set (Model 4))
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) W)
    (R : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin q => Model 4) W)
    (hT : ∀ P, IsCompact P → P ⊆ U → MemLp T 2 (volume.restrict P))
    (hR : ContinuousOn R U) (index : Fin p → Fin 4) (other : Fin q → Fin 4) :
    LocallyL2 U (fun z => inner ℝ
      (T z (fun a => actualNormalEndFrameExtension S hS s circle0 side anchor z (index a)))
      (R z (fun a => actualNormalEndFrameExtension S hS s circle0 side anchor z (other a)))) := by
  intro P hP hPU
  obtain ⟨B,hB,hm,hbound⟩ := actualNormalEndFrame_compact_bound_measurable S hS s circle0 side anchor
    U hUc hUtail P hP hPU
  exact boundedFrame_tensor_inner_memLp P hP _ B hB.le hm hbound T R
    (hT P hP hPU) (hR.mono hPU) index other

#print axioms boundedFrame_tensor_memLp
#print axioms boundedFrame_tensor_inner_memLp
#print axioms actualNormalFrame_tensor_inner_locallyL2
end KnotHolonomy.ContractRevision20261029.ActualNormalFrameTensorL2
end
