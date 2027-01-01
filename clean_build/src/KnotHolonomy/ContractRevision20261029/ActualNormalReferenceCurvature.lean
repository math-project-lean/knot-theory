import KnotHolonomy.ContractRevision20261029.ActualComplementNormalResidue

/-!
Native Cartan differentiation of the ORIGINAL normal reference equation.
The original angular smoothness is obtained from its already proved actual
chart pullback; the original smooth Abar is restricted to the SAME complement.
Neither the weak solution curvature nor an independent characteristic B0 is
substituted for this physical reference.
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
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomCartanOnUnion
open KnotHolonomy.ContractRevision20261026.NativeActualComplementConnectionRestriction
open KnotHolonomy.ContractRevision20261026.NativeActualComplementSU2Connection
open KnotHolonomy.ContractRevision20261029.ActualNormalReferenceDifference
open KnotHolonomy.ContractRevision20261029.ActualComplementNormalResidue
open KnotHolonomy.ContractRevision20261029.ActualNormalResidueAlgebra

namespace KnotHolonomy.ContractRevision20261029.ActualNormalReferenceCurvature
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- The actual angular form is smooth when evaluated on any original smooth
vector field at every point of the original normal neighborhood. -/
theorem angular_evaluation_smoothAt
    (Y : VectorField (G := S.completion)) (hY : SmoothVectorField (G := S.completion) Y)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ S.normalReduction.neighborhood) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => S.angularForm p (Y p)) q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hS.angular.1 hq)
  have hqC : q ∈ chartComplementRegion S a := ha
  have hf := normalInverseCoordinates_smoothAt S a q hqC
  have hα := localAngular_smoothAt S hS a (normalInverseCoordinates S a q)
    (normalInverseCoordinates_off_axis S a q hqC)
  have hD : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4).tangent ∞
      (fun p => (⟨normalInverseCoordinates S a p,
        mfderiv (𝓡 4) 𝓘(ℝ, Model 4) (normalInverseCoordinates S a) p (Y p)⟩ :
          TangentBundle 𝓘(ℝ, Model 4) (Model 4))) q :=
    (hf.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates hY.contMDiffAt hf
  have hd : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞
      (fun p => mvfderiv (𝓡 4) (normalInverseCoordinates S a) p (Y p)) q :=
    (contMDiff_snd_tangentBundle_modelSpace (Model 4) 𝓘(ℝ, Model 4) (n := ∞)).contMDiffAt.comp q hD
  have hm := (hα.contMDiffAt.comp q hf).clm_apply hd
  apply hm.congr_of_eventuallyEq
  filter_upwards [(chartComplementRegion_isOpen S a).mem_nhds hqC] with p hp
  exact original_angular_eq_inverse_pullback S hS a p hp (Y p)

/-- Literal restriction of the SAME physical ambient reference. -/
def restrictedReference : SmoothSU2Connection S.bundle :=
  restrictedSU2Connection S.completion S.bundle S.ambientReference hS.ambient_smooth hS.ambient_su2

theorem restrictedReference_native :
    (restrictedReference S hS).val.val =
      actualComplementConnection S.completion S.bundle S.ambientReference := rfl

/-- Smoothness of actual covariant differentiation on actual global fields,
directly from the original SmoothConnection condition. -/
theorem covariant_along_smooth
    (C : S.bundle.SmoothConnection) (s : Section S.bundle) (hs : SmoothSection S.bundle s)
    (Y : VectorField (G := S.completion)) (hY : SmoothVectorField (G := S.completion) Y) :
    SmoothSection S.bundle (fun p => C.val s p (Y p)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
    (fun p => (TotalSpace.mk' SU2Model p (s p) : TotalSpace SU2Model S.bundle.Fiber)) at hs
  have hD := C.property.contMDiff.contMDiff (σ := s)
    (show ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) (∞ + 1)
      (fun p => (TotalSpace.mk' SU2Model p (s p) : TotalSpace SU2Model S.bundle.Fiber)) Set.univ
      from by simpa using hs.contMDiffOn)
  exact contMDiffOn_univ.mp (hD.clm_bundle_apply hY.contMDiffOn)

/-- The literal original residue, with the complement fiber dictionary explicit. -/
def restrictedResidue (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ S.normalReduction.neighborhood) :
    S.bundle.Fiber q →L[ℝ] S.bundle.Fiber q :=
  (residueEnd S.bundle S.normalReduction ⟨q.val, hq⟩).restrictScalars ℝ

theorem restrictedResidue_apply (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ S.normalReduction.neighborhood) (z : S.bundle.Fiber q) :
    restrictedResidue S q hq z = residueAction S.bundle S.normalReduction ⟨q.val, hq⟩ z := rfl

/-- The first actual iterated derivative, retaining the ordinary derivative
of eta(Y), the physical residue, and the original ambient reference. -/
theorem iterated_restricted_reference
    (s : Section S.bundle) (hs : SmoothSection S.bundle s)
    (Y : VectorField (G := S.completion)) (hY : SmoothVectorField (G := S.completion) Y)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ S.normalReduction.neighborhood)
    (v : letI := S.completion.ambientCharts; TangentSpace (𝓡 4) q) :
    (restrictedReference S hS).val.val (fun p => S.reference.val.val s p (Y p)) q v =
      (restrictedReference S hS).val.val
        (fun p => (restrictedReference S hS).val.val s p (Y p)) q v -
      (omega * S.angularForm q (Y q)) • restrictedResidue S q hq
        ((restrictedReference S hS).val.val s q v) -
      (omega * mvfderiv (𝓡 4) (fun p => S.angularForm p (Y p)) q v) •
        restrictedResidue S q hq (s q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let D := (restrictedReference S hS).val.val
  let rho := complementResidueSection S.completion S.bundle S.normalReduction s
  let f : ASDGeometry.Complement S.completion → ℝ := fun p => omega * S.angularForm p (Y p)
  have hU : IsOpen {p : ASDGeometry.Complement S.completion |
      p.val ∈ S.normalReduction.neighborhood} :=
    S.normalReduction.neighborhood.isOpen.preimage continuous_subtype_val
  have hAd := (covariant_along_smooth S S.reference.val s hs Y hY).mdifferentiable (by simp) q
  have hDd := (covariant_along_smooth S (restrictedReference S hS).val s hs Y hY).mdifferentiable (by simp) q
  have hρd := ((complementResidueSection_smoothOn S.completion S.bundle S.normalReduction s hs).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
  have hη := (angular_evaluation_smoothAt S hS Y hY q hq).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f q := mdifferentiableAt_const.mul hη
  have hprod := hfd.smul_section hρd
  have he : ∀ᶠ p in 𝓝 q,
      S.reference.val.val s p (Y p) = D s p (Y p) + (-1 : ℝ) • (f p • rho p) := by
    filter_upwards [hU.mem_nhds hq] with p hp
    have h := normalReference_all_sections S.completion S.bundle S.normalReduction omega
      S.angularForm S.ambientReference S.reference hS.normalReference s hs p (Y p)
    simpa only [D, restrictedReference_native, rho, f,
      complementResidueSection_apply S.completion S.bundle S.normalReduction s p hp,
      dif_pos hp, neg_one_smul, sub_eq_add_neg] using h
  have hd := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hAd
    (mdifferentiableAt_add_section hDd (hprod.smul_const_section (a := (-1 : ℝ)))) Filter.univ_mem he
  have hadd := D.isCovariantDerivativeOnUniv.add hDd
    (hprod.smul_const_section (a := (-1 : ℝ)))
  have hneg := D.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hprod
  have hmul := D.isCovariantDerivativeOnUniv.leibniz hρd hfd
  have hdf : mvfderiv (𝓡 4) f q =
      omega • mvfderiv (𝓡 4) (fun p => S.angularForm p (Y p)) q := by
    rw [show f = (fun _ => omega) * (fun p => S.angularForm p (Y p)) from rfl,
      mvfderiv_mul mdifferentiableAt_const hη]
    simp only [mvfderiv_const, smul_zero, add_zero]
  change D (fun p => S.reference.val.val s p (Y p)) q v = _
  simp only [restrictedResidue_apply]
  erw [hd, hadd, hneg, hmul]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, neg_one_smul, ContinuousLinearMap.neg_apply]
  rw [hdf]
  have hr := restrictedConnection_residue_parallel S.completion S.bundle S.normalReduction
    S.ambientReference hS.ambient_su2 hS.parallelReduction s hs q hq v
  change D rho q v = residueAction S.bundle S.normalReduction ⟨q.val, hq⟩ (D s q v) at hr
  erw [hr, complementResidueSection_apply S.completion S.bundle S.normalReduction s q hq]
  simp only [D, f, ContinuousLinearMap.smul_apply, smul_eq_mul]
  module


/-- The literal native Cartan curvature of the original singular reference.
Every original smooth section and pair of original smooth vector fields is
retained. The full manifold Lie bracket is present, and the physical reference
is exactly the restriction of S.ambientReference. -/
theorem normalReference_curvatureAction
    (s : Section S.bundle) (hs : SmoothSection S.bundle s)
    (X Y : VectorField (G := S.completion))
    (hX : SmoothVectorField (G := S.completion) X)
    (hY : SmoothVectorField (G := S.completion) Y)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ S.normalReduction.neighborhood) :
    curvatureAction S.bundle S.reference X Y s q =
      curvatureAction S.bundle (restrictedReference S hS) X Y s q -
      (omega * (mvfderiv (𝓡 4) (fun p => S.angularForm p (Y p)) q (X q) -
        mvfderiv (𝓡 4) (fun p => S.angularForm p (X p)) q (Y q) -
        S.angularForm q (_root_.VectorField.mlieBracket (𝓡 4) X Y q))) •
          restrictedResidue S q hq (s q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have ha (t : Section S.bundle) (ht : SmoothSection S.bundle t)
      (v : TangentSpace (𝓡 4) q) :
      S.reference.val.val t q v = (restrictedReference S hS).val.val t q v -
        (omega * S.angularForm q v) • restrictedResidue S q hq (t q) := by
    have h := normalReference_all_sections S.completion S.bundle S.normalReduction omega
      S.angularForm S.ambientReference S.reference hS.normalReference t ht q v
    simpa only [restrictedReference_native, restrictedResidue_apply, dif_pos hq] using h
  have hYs := covariant_along_smooth S S.reference.val s hs Y hY
  have hXs := covariant_along_smooth S S.reference.val s hs X hX
  unfold curvatureAction
  rw [ha _ hYs (X q), ha _ hXs (Y q),
    ha s hs (_root_.VectorField.mlieBracket (𝓡 4) X Y q)]
  rw [iterated_restricted_reference S hS s hs Y hY q hq (X q),
    iterated_restricted_reference S hS s hs X hX q hq (Y q)]
  rw [ha s hs (Y q), ha s hs (X q)]
  simp only [map_sub, map_smul]
  module

#print axioms angular_evaluation_smoothAt
#print axioms iterated_restricted_reference
#print axioms normalReference_curvatureAction
end KnotHolonomy.ContractRevision20261029.ActualNormalReferenceCurvature
end
