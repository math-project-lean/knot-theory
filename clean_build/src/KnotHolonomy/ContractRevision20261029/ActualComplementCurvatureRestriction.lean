import KnotHolonomy.ContractRevision20261029.ActualComplementVectorFieldExtension
import KnotHolonomy.ContractRevision20261029.ActualNormalCurvatureResidue
import KnotHolonomy.ContractRevision20261029.ActualNormalReferenceThomCurvature

/-!
The curvature of the original native restriction of the physical ambient
reference is the actual physical ambient curvature pulled back by the genuine
open inclusion. Ambient smooth section and vector germs are constructed for
every original test; Lie-bracket naturality is proved, not assumed.
The resulting reference/Thom formula retains the SAME physical Abar, original
normal reduction, angular form and tangent vectors.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDConfiguration
open KnotHolonomy.ContractRevision20261026.NativeActualComplementSectionExtension
open KnotHolonomy.ContractRevision20261026.NativeActualComplementConnectionRestriction
open KnotHolonomy.ContractRevision20261026.NativeActualComplementSU2Connection
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTraceRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFiber
open KnotHolonomy.ContractRevision20261029.ActualParallelReductionCurvature
open KnotHolonomy.ContractRevision20261029.ActualNormalCurvatureResidue
open KnotHolonomy.ContractRevision20261029.ActualNormalReferenceCurvature
open KnotHolonomy.ContractRevision20261029.ActualNormalReferenceThomCurvature
open KnotHolonomy.ContractRevision20261029.ActualComplementVectorFieldExtension

namespace KnotHolonomy.ContractRevision20261029.ActualComplementCurvatureRestriction
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The derivative of every original section along every original vector
field is represented by the corresponding actual ambient derivative germ. -/
theorem restricted_covariant_germ
    (s : Section S.bundle) (hs : SmoothSection S.bundle s)
    (Y : VectorField (G := S.completion)) (q : ASDGeometry.Complement S.completion)
    (t : (y : Ambient d) → S.bundle.AmbientFiber y) (ht : SmoothAmbientSection S.bundle t)
    (hg : ∀ᶠ y in 𝓝 q.val, t y = actualComplementZeroExtension S.completion S.bundle s y)
    (W : letI := S.completion.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hWY : ∀ᶠ y in 𝓝 q.val, W y = pushforwardField S.completion Y y) :
    ∀ᶠ y in 𝓝 q.val,
      S.ambientReference t y (W y) = actualComplementZeroExtension S.completion S.bundle
        (fun p => (restrictedReference S hS).val.val s p (Y p)) y := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  filter_upwards [hg.eventually_nhds, hWY,
    S.completion.complementOpen.isOpen.mem_nhds q.property] with y hy hyW hyC
  let p : ASDGeometry.Complement S.completion := ⟨y, hyC⟩
  have hd := restriction_apply_of_germ S.completion S.bundle S.ambientReference
    s hs p t ht hy (Y p)
  have hw : W y = mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement S.completion → Ambient d) p (Y p) :=
    hyW.trans (pushforwardField_apply S.completion Y p)
  rw [hw, actualComplementZeroExtension_apply S.completion S.bundle
    (fun r => (restrictedReference S hS).val.val s r (Y r)) p]
  exact hd.symm

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model S.bundle.AmbientFiber) := by
  letI := S.completion.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := S.bundle.AmbientFiber)

variable (e : letI := S.completion.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model S.bundle.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- The existing actual physical ambient curvature on the SAME complement
fibers and the SAME native inclusion derivatives. -/
def physicalReferenceEndomorphism (q : ASDGeometry.Complement S.completion)
    (hqe : q.val ∈ e.baseSet)
    (v w : letI := S.completion.ambientCharts; TangentSpace (𝓡 4) q) :
    S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact actualAmbientPhysicalCurvatureEndomorphism S.completion S.bundle e
    S.ambientReference hS.ambient_smooth hS.ambient_su2 q.val hqe
      (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement S.completion → Ambient d) q v)
      (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement S.completion → Ambient d) q w)

/-- True curvature naturality of the original native physical restriction.
No vector-field or section-extension hypothesis remains in the conclusion. -/
theorem restrictedReference_curvatureAction_physical
    (s : Section S.bundle) (hs : SmoothSection S.bundle s)
    (X Y : VectorField (G := S.completion))
    (hX : SmoothVectorField (G := S.completion) X)
    (hY : SmoothVectorField (G := S.completion) Y)
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet) :
    curvatureAction S.bundle (restrictedReference S hS) X Y s q =
      physicalReferenceEndomorphism S hS e q hqe (X q) (Y q) (s q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨t, ht, hg⟩ := actualComplementSection_exists_smoothAmbient_germ
    S.completion S.bundle s hs q
  obtain ⟨Z, hZ, hZX⟩ := exists_smoothAmbient_vector_germ S.completion X hX q
  obtain ⟨W, hW, hWY⟩ := exists_smoothAmbient_vector_germ S.completion Y hY q
  have hDY := covariant_along_smooth S (restrictedReference S hS).val s hs Y hY
  have hDX := covariant_along_smooth S (restrictedReference S hS).val s hs X hX
  have htW := covariantSection_smooth S.completion S.bundle S.ambientReference
    hS.ambient_smooth t ht W hW
  have htZ := covariantSection_smooth S.completion S.bundle S.ambientReference
    hS.ambient_smooth t ht Z hZ
  have hXY := restriction_apply_of_germ S.completion S.bundle S.ambientReference
    (fun p => (restrictedReference S hS).val.val s p (Y p)) hDY q
    (fun y => S.ambientReference t y (W y)) htW
    (restricted_covariant_germ S hS s hs Y q t ht hg W hWY) (X q)
  have hYX := restriction_apply_of_germ S.completion S.bundle S.ambientReference
    (fun p => (restrictedReference S hS).val.val s p (X p)) hDX q
    (fun y => S.ambientReference t y (Z y)) htZ
    (restricted_covariant_germ S hS s hs X q t ht hg Z hZX) (Y q)
  have hbr := restriction_apply_of_germ S.completion S.bundle S.ambientReference
    s hs q t ht hg (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
  have hbracket := inclusion_mlieBracket_of_germs S.completion X Y q Z W hZ hW hZX hWY
  have hx : mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement S.completion → Ambient d) q (X q) = Z q.val :=
    (hZX.self_of_nhds.trans (pushforwardField_apply S.completion X q)).symm
  have hy : mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement S.completion → Ambient d) q (Y q) = W q.val :=
    (hWY.self_of_nhds.trans (pushforwardField_apply S.completion Y q)).symm
  have hts : t q.val = s q := hg.self_of_nhds.trans
    (actualComplementZeroExtension_apply S.completion S.bundle s q)
  unfold curvatureAction
  change actualComplementConnection S.completion S.bundle S.ambientReference
      (fun p => (restrictedReference S hS).val.val s p (Y p)) q (X q) -
    actualComplementConnection S.completion S.bundle S.ambientReference
      (fun p => (restrictedReference S hS).val.val s p (X p)) q (Y q) -
    actualComplementConnection S.completion S.bundle S.ambientReference s q
      (_root_.VectorField.mlieBracket (𝓡 4) X Y q) = _
  rw [hXY, hYX, hbr, hbracket]
  unfold physicalReferenceEndomorphism
  rw [hx, hy]
  change ASDCharacteristicNumbers.ambientCurvatureAction S.bundle S.ambientReference Z W t q.val = _
  rw [ambientCurvatureAction_eq_physical S.completion S.bundle e S.ambientReference
    hS.ambient_smooth hS.ambient_su2 Set.univ isOpen_univ t ht.contMDiffOn
    Z W hZ hW q.val (mem_univ _) hqe, hts]
  rfl

/-- The original singular reference curvature is now identified with the
actual physical ambient endomorphism PLUS the actual normal Thom correction.
All original smooth tests and every original point of R are retained. -/
theorem normalReference_curvatureAction_physical_thom
    (s : Section S.bundle) (hs : SmoothSection S.bundle s)
    (X Y : VectorField (G := S.completion))
    (hX : SmoothVectorField (G := S.completion) X)
    (hY : SmoothVectorField (G := S.completion) Y)
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet)
    (hq : q.val ∈ S.normalReduction.neighborhood) :
    curvatureAction S.bundle S.reference X Y s q =
      physicalReferenceEndomorphism S hS e q hqe (X q) (Y q) (s q) +
        (2 * Real.pi * omega * actualThomCoefficient S q (X q) (Y q)) •
          restrictedResidue S q hq (s q) := by
  rw [normalReference_curvatureAction_thom S hS s hs X Y hX hY q hq,
    restrictedReference_curvatureAction_physical S hS e s hs X Y hX hY q hqe]

#print axioms restricted_covariant_germ
#print axioms restrictedReference_curvatureAction_physical
#print axioms normalReference_curvatureAction_physical_thom
end KnotHolonomy.ContractRevision20261029.ActualComplementCurvatureRestriction
end
