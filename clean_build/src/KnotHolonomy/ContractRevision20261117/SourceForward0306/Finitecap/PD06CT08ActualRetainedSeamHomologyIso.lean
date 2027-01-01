import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ExactOriginalAngularSlices
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08RetainedScaleDeformation
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus
open DG01 DG01.RationalCap
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

def actual_CT08_intrinsic_angular_map (side : Bool) : C(Circle,PuncturedSource d.disk) :=
  ⟨fun θ => (actual_CT08_source_end_circle x d side θ).val,
    continuous_subtype_val.comp (actual_CT08_source_end_circle x d side).continuous⟩

def actual_CT08_angle_projection : C(PuncturedSource d.disk,Circle) :=
  ⟨fun p => (actualSourceAnnulusHomeomorph d.disk p).1,
    continuous_fst.comp (actualSourceAnnulusHomeomorph d.disk).continuous⟩

private def ct08SliceMix (side : Bool) (u : unitInterval) (t : ClosedAnnulusTime) : ClosedAnnulusTime :=
  ⟨(1-u.val) * (ct08IntrinsicEndTime side).val + u.val*t.val,by
    have hu : 0 ≤ 1-u.val := sub_nonneg.mpr u.property.2
    refine ⟨add_nonneg (mul_nonneg hu (ct08IntrinsicEndTime side).property.1)
      (mul_nonneg u.property.1 t.property.1),?_⟩
    have h₀ := mul_le_mul_of_nonneg_left (ct08IntrinsicEndTime side).property.2 hu
    have h₁ := mul_le_mul_of_nonneg_left t.property.2 u.property.1
    linarith⟩

private theorem ct08SliceMix_continuous (side : Bool) :
    Continuous (fun p : unitInterval × ClosedAnnulusTime => ct08SliceMix side p.1 p.2) :=
  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- Both original angular maps are themselves homotopy equivalences:
the actual original annulus chart contracts to its corresponding end. -/
def actual_CT08_angular_homotopy_equiv (side : Bool) :
    ContinuousMap.HomotopyEquiv Circle (PuncturedSource d.disk) := by
  let f := actual_CT08_intrinsic_angular_map x d side
  let g := actual_CT08_angle_projection x d
  have l : g.comp f = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro θ
    change (actualSourceAnnulusHomeomorph d.disk (actual_CT08_source_end_circle x d side θ).val).1 = θ
    rw [ct08_original_source_angle_exact_slice,Homeomorph.apply_symm_apply]
  let E := actualSourceAnnulusHomeomorph d.disk
  let H : C(unitInterval × PuncturedSource d.disk,PuncturedSource d.disk) :=
    ⟨fun p => E.symm ((E p.2).1,ct08SliceMix side p.1 (E p.2).2),
      E.symm.continuous.comp ((continuous_fst.comp (E.continuous.comp continuous_snd)).prodMk
        ((ct08SliceMix_continuous side).comp (continuous_fst.prodMk
          (continuous_snd.comp (E.continuous.comp continuous_snd)))))⟩
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ⟨{
    toFun := H, continuous_toFun := H.continuous, map_zero_left := ?_, map_one_left := ?_ }⟩ }
  · rw [l]
  · intro p
    change E.symm ((E p).1,ct08SliceMix side 0 (E p).2) =
      (actual_CT08_source_end_circle x d side (E p).1).val
    rw [ct08_original_source_angle_exact_slice]
    congr 1
    exact Prod.ext rfl (Subtype.ext (by simp [ct08SliceMix]))
  · intro p
    change E.symm ((E p).1,ct08SliceMix side 1 (E p).2) = p
    rw [show ct08SliceMix side 1 (E p).2 = (E p).2 from Subtype.ext (by simp [ct08SliceMix])]
    exact E.symm_apply_apply p

/-- The actual retained-to-original contraction is a homotopy equivalence,
not just a set-theoretic or homological rank observation. -/
def actual_CT08_retained_homotopy_equiv :
    ContinuousMap.HomotopyEquiv (originalSurfacePortion x d G) (PuncturedSource d.disk) := by
  let f := actual_CT08_retained_source_retraction x d G
  let i := sigmaCT08RetainedSourceContinuous x d G |>.comp
    ⟨fun p => ⟨p,actual_CT08_whole_original_core_retained x d G p⟩,
      continuous_id.subtype_mk (actual_CT08_whole_original_core_retained x d G)⟩
  let J : C(unitInterval × originalSurfacePortion x d G,originalSurfacePortion x d G) :=
    (actual_CT08_retained_scale_deformation x d G).comp
      ⟨fun p => (p.2,p.1),continuous_snd.prodMk continuous_fst⟩
  have H : ContinuousMap.Homotopy (i.comp f) (ContinuousMap.id _) := by
    refine ⟨J,?_,?_⟩
    · intro p
      exact Subtype.ext (actual_CT08_retained_scale_zero x d G p)
    · exact actual_CT08_retained_scale_one x d G
  have e : f.comp i = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro p
    exact actual_CT08_retained_retraction_core x d G p
  exact { toFun := f, invFun := i, left_inv := ⟨H⟩, right_inv := by rw [e] }

def actual_CT08_physical_seam_retained_map (side : Bool) (t : capAttachmentTimeOpen x d) :
    C(Circle,originalSurfacePortion x d G) :=
  (actual_CT08_retained_clock_homotopy x d G side t).comp
    ⟨fun θ => (1,θ),continuous_const.prodMk continuous_id⟩

/-- For each true physical seam the actual induced rational H1 map into
the retained carrier is an isomorphism. This uses the exact θ comparison
rather than an abstract isomorphism between equal-sized vector spaces. -/
theorem actual_CT08_physical_seam_retained_H1_iso (side : Bool) (t : capAttachmentTimeOpen x d) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
      (actual_CT08_physical_seam_retained_map x d G side t))) coeff 1) := by
  let E := actual_CT08_retained_homotopy_equiv x d G
  let f := actual_CT08_physical_seam_retained_map x d G side t
  let A := actual_CT08_angular_homotopy_equiv x d side
  have h : E.toFun.comp f = A.toFun := by
    apply ContinuousMap.ext
    intro θ
    exact actual_CT08_retained_retraction_clock x d G side t 1 θ
  let Q := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj coeff ⋙
    HomologicalComplex.homologyFunctor _ _ 1
  let P := TopCat.toSSet ⋙ Q
  haveI : IsIso (P.map (TopCat.ofHom E.toFun)) := absoluteSupportEquiv E 1
  haveI : IsIso (P.map (TopCat.ofHom A.toFun)) := absoluteSupportEquiv A 1
  have e : P.map (TopCat.ofHom f) ≫ P.map (TopCat.ofHom E.toFun) =
      P.map (TopCat.ofHom A.toFun) := by
    rw [← P.map_comp]
    exact congrArg P.map (congrArg TopCat.ofHom h)
  letI : IsIso (P.map (TopCat.ofHom f) ≫ P.map (TopCat.ofHom E.toFun)) := by
    rw [e]
    infer_instance
  exact IsIso.of_isIso_comp_right (P.map (TopCat.ofHom f)) (P.map (TopCat.ofHom E.toFun))

#print axioms actual_CT08_angular_homotopy_equiv
#print axioms actual_CT08_retained_homotopy_equiv
#print axioms actual_CT08_physical_seam_retained_H1_iso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
