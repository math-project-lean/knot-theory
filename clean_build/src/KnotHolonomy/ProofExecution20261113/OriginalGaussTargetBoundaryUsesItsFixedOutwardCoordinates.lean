import KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalLinearMaps

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function ContinuousMap CategoryTheory DifferentialGeometry.Topology
open scoped Topology InnerProductSpace
open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open KnotHolonomy.Dots.Development.SphereIntegration hiding E4
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree (targetGenerator)

namespace KnotHolonomy.ProofExecution20261113.OriginalGaussTargetBoundaryUsesItsFixedOutwardCoordinates

private abbrev R3 := OrientedSphereChart.R3
private abbrev E3 := SphereChart.E3
private abbrev E4 := SphereChart.E4
private abbrev Sphere2 := Metric.sphere (0 : E3) 1
private abbrev Axis := ℝ × R3
private abbrev AxisDot := ({0}ᶜ : Set Axis)
private abbrev X := ({0}ᶜ : Set E4)
private abbrev North := SphereChart.northPole
private abbrev N4 := ((ℝ ∙ (↑(-North) : E4))ᗮ : Submodule ℝ E4)
private abbrev lowSphere : Set S3 := {North}ᶜ
private abbrev highSphere : Set S3 := {-North}ᶜ

private theorem negNorthSpan : N4 = OrientedSphereChart.NorthComplement := by
  change (ℝ ∙ (-(North : E4)))ᗮ = _
  ext x
  simp only [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_neg_right, neg_eq_zero]

private def literalEquator : N4 ≃ₗᵢ[ℝ] E3 :=
  (LinearIsometryEquiv.ofEq _ _ negNorthSpan).trans
    OrientedSphereChart.fixedComplementEuclideanIsometry.symm

private def literalEquatorSphere : (Metric.sphere (0 : N4) 1) ≃ₜ Sphere2 :=
  literalEquator.toHomeomorph.subtype (fun x => by
    simp only [mem_sphere_zero_iff_norm]
    change (‖x‖ = 1) ↔ ‖literalEquator x‖ = 1
    rw [literalEquator.norm_map])

private def fixedSphereShift :
    integralSingularHomology 3 S3 ≃ₗ[ℤ] integralSingularHomology 2 Sphere2 :=
  (integralSphereHomologyShiftEquiv 1 North).trans
    (integralSingularHomologyHomotopyEquiv 2 literalEquatorSphere.toHomotopyEquiv)

/-- Integral target coordinates through the fixed north/south round cover,
a literal signed equator, and the chart-oriented sphere's positive circle.
No reference to the B4415 ray cover is used to define these coordinates. -/
def fixedOutwardTargetCoordinates : integralRelativeHomology 4 X ≃ₗ[ℤ] ℤ :=
  (integralRelativeConnectingEquivOfContractible 3 (by omega) X).trans
    ((integralPuncturedSpaceSphereHomologyEquiv E4 3).trans
      (fixedSphereShift.trans sphere2EquatorCoordinatesZ))

end KnotHolonomy.ProofExecution20261113.OriginalGaussTargetBoundaryUsesItsFixedOutwardCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalGaussTargetBoundaryUsesItsFixedOutwardCoordinates

open Lean in
local macro "Parent(" n:ident ")" : term =>
  pure <| mkIdent <| (((Name.mkSimple "_private").append
    `KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary).num 0).append
    ((`KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary).append n.getId)

private theorem joined_ne (y : AxisDot) : Parent(joinAxis) y.val ≠ 0 := by
  intro h
  apply y.property
  have heq := congrArg Parent(splitAxis) h
  rw [Parent(splitAxis_joinAxis)] at heq
  simpa only [mem_singleton_iff, (Parent(splitAxis_zero_iff) 0).2 rfl] using heq

private def joinRadial : C(AxisDot, S3) :=
  (puncturedSpaceSphereHomotopyEquiv E4).toFun.comp
    ⟨fun y => ⟨Parent(joinAxis) y.val, joined_ne y⟩,
      (Parent(joinAxis)).continuous.comp continuous_subtype_val |>.subtype_mk _⟩

private theorem joinRadial_value (y : AxisDot) :
    (joinRadial y : E4) = ‖Parent(joinAxis) y.val‖⁻¹ • Parent(joinAxis) y.val := by
  unfold joinRadial
  rw [ContinuousMap.comp_apply, puncturedSpaceSphereHomotopyEquiv_apply]
  rfl

private theorem split_join_smul (a : ℝ) (x : Axis) :
    Parent(splitAxis) (a • Parent(joinAxis) x) = (a * x.1, a • x.2) := by
  change Parent(splitAxis)
    (a • (x.1 • (North : E4) + OrientedSphereChart.inclusionLinearMap x.2)) = _
  rw [smul_add, smul_smul, ← map_smul]
  have h := Parent(splitAxis_formula) (a * x.1) (-1) (a • x.2)
  simpa only [neg_smul, one_smul, sub_neg_eq_add, neg_neg] using h

private theorem joinRadial_read (y : AxisDot) :
    Parent(splitAxis) (joinRadial y : E4) =
      (‖Parent(joinAxis) y.val‖⁻¹ * y.val.1, ‖Parent(joinAxis) y.val‖⁻¹ • y.val.2) := by
  rw [joinRadial_value]
  exact split_join_smul _ _

private theorem joinRadial_nonpole {e : ℝ} (he : e = 1 ∨ e = -1)
    {y : AxisDot} (hy : y ∈ Parent(cap) e)
    (p : S3) (hp : Parent(splitAxis) (p : E4) = (-e,0)) : joinRadial y ≠ p := by
  intro h
  have hr := (joinRadial_read y).symm.trans
    ((congrArg (fun p : S3 => Parent(splitAxis) (p : E4)) h).trans hp)
  have hrp := inv_pos.mpr (norm_pos_iff.mpr (joined_ne y))
  rcases hy with hl | hy
  · have hHeight := congrArg Prod.fst hr
    change ‖Parent(joinAxis) y.val‖⁻¹ * y.val.1 = -e at hHeight
    change 0 < e * y.val.1 at hl
    rcases he with rfl | rfl
    · have hp0 : 0 < y.val.1 := by linarith
      linarith [mul_pos hrp hp0]
    · have hp0 : y.val.1 < 0 := by linarith
      linarith [mul_neg_of_pos_of_neg hrp hp0]
  · exact smul_ne_zero hrp.ne' hy (congrArg Prod.snd hr)

private theorem joinRadial_low : MapsTo joinRadial (Parent(cap) (-1)) lowSphere := by
  intro x hx
  apply joinRadial_nonpole (Or.inr rfl) hx North
  change ((North : E4) 0, ![(North : E4) 1,(North : E4) 2,-(North : E4) 3]) = _
  simp [SphereChart.northPole]

private theorem joinRadial_high : MapsTo joinRadial (Parent(cap) 1) highSphere := by
  intro x hx
  apply joinRadial_nonpole (Or.inl rfl) hx (-North)
  change (((↑(-North) : E4) 0),
    ![(↑(-North) : E4) 1,(↑(-North) : E4) 2,-(↑(-North) : E4) 3]) = _
  simp [SphereChart.northPole]

private def joinRadialMid : C(Parent(AxisMiddle), subspaceIntersection lowSphere highSphere) :=
  singularPairRestriction (singularPairRestriction joinRadial joinRadial_high)
    (fun _ hx => joinRadial_low hx)

private def axisEquator : C(Parent(HorizontalPuncture), Parent(AxisMiddle)) :=
  ⟨fun z => ⟨⟨⟨(0,z.val),fun h => z.property (congrArg Prod.snd h)⟩,
    Or.inr z.property⟩,Or.inr z.property⟩,
    (((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _).subtype_mk _⟩

private theorem horizontal_section :
    (Parent(horizontal)).comp axisEquator = ContinuousMap.id _ := by
  ext x
  rfl

private def roundScreen : C(subspaceIntersection lowSphere highSphere, Sphere2) :=
  (⟨literalEquatorSphere, literalEquatorSphere.continuous⟩ : C(Metric.sphere (0 : N4) 1, Sphere2)).comp
    (spherePoleIntersectionHomotopyEquiv North).toFun

private theorem roundScreen_equator
    (x : subspaceIntersection lowSphere highSphere) (h : ((x.val.val : S3) : E4) ∈ N4) :
    (roundScreen x : E3) = literalEquator ⟨((x.val.val : S3) : E4),h⟩ := by
  let r : S3 := x.val.val
  let v : N4 := ⟨(r : E4),h⟩
  have hv : ‖v‖ = 1 := by
    change ‖(r : E4)‖ = 1
    simpa only [mem_sphere_zero_iff_norm] using r.property
  have hInner : ⟪(↑(-North) : E4), (r : E4)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp h
  have hProj : N4.orthogonalProjectionOnto (r : E4) = v :=
    N4.orthogonalProjectionOnto_mem_subspace_eq_self v
  have hStereo : (sphereDoublePunctureHomeomorph North x).val = (2 : ℝ) • v := by
    change spherePunctureHomeomorph (-North) x.val = _
    rw [spherePunctureHomeomorph_apply, stereographic_apply, hInner, hProj]
    norm_num
  have hn : ‖(2 : ℝ) • v‖ = 2 := by rw [norm_smul, hv]; norm_num
  have hNorm :
      (((spherePoleIntersectionHomotopyEquiv North).toFun x :
        Metric.sphere (0 : N4) 1) : N4) = v := by
    change (((puncturedSpaceSphereHomotopyEquiv N4).toFun
      (sphereDoublePunctureHomeomorph North x)) : N4) = v
    rw [puncturedSpaceSphereHomotopyEquiv_apply, hStereo, hn, smul_smul]
    norm_num
  change literalEquator (((spherePoleIntersectionHomotopyEquiv North).toFun x :
    Metric.sphere (0 : N4) 1) : N4) = literalEquator v
  rw [hNorm]

private theorem roundScreen_axisEquator :
    (roundScreen.comp joinRadialMid).comp axisEquator = Parent(normHorizontal) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  let u := SphereChart.euclideanCoordinates (z : R3)
  let i := OrientedSphereChart.fixedComplementEuclideanIsometry
  let q : AxisDot := (axisEquator z).val.val
  have hi : (i u : E4) = OrientedSphereChart.inclusionLinearMap (z : R3) := by
    rw [OrientedSphereChart.fixedComplementEuclideanIsometry_coe, OrientedSphereChart.inclusionLinearMap_apply]
    simp [u]
  have hJoin : Parent(joinAxis) q.val = (i u : E4) := by
    change ((0 : ℝ) • (North : E4) + OrientedSphereChart.inclusionLinearMap (z : R3)) = _
    simpa only [zero_smul, zero_add] using hi.symm
  have hNorm : ‖Parent(joinAxis) q.val‖ = ‖u‖ := by
    rw [hJoin]
    exact i.norm_map u
  let v : N4 := (LinearIsometryEquiv.ofEq _ _ negNorthSpan).symm (i (‖u‖⁻¹ • u))
  have hRadial : (joinRadial q : E4) = (v : E4) := by
    rw [joinRadial_value]
    rw [hNorm, hJoin]
    change ‖u‖⁻¹ • (i u : E4) = (i (‖u‖⁻¹ • u) : E4)
    rw [map_smul]
    rfl
  have hMem : ((joinRadial q : S3) : E4) ∈ N4 := hRadial.symm ▸ v.property
  have hSame : (⟨(joinRadial q : E4),hMem⟩ : N4) = v := Subtype.ext hRadial
  change (roundScreen (joinRadialMid (axisEquator z)) : E3) = (Parent(normHorizontal) z : E3)
  rw [roundScreen_equator (joinRadialMid (axisEquator z)) hMem]
  change literalEquator (⟨(joinRadial q : E4),hMem⟩ : N4) = (Parent(normHorizontal) z : E3)
  rw [hSame, Parent(normHorizontal_value)]
  change i.symm ((LinearIsometryEquiv.ofEq _ _ negNorthSpan)
    ((LinearIsometryEquiv.ofEq _ _ negNorthSpan).symm (i (‖u‖⁻¹ • u)))) = ‖u‖⁻¹ • u
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]

open Lean in
local macro "canonicalNatural" : term =>
  pure <| mkIdent <| (((Name.mkSimple "_private").append
     `DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalLinearMaps).num 0).append
     `DifferentialGeometry.Topology.integralHomologyContractibleCoverEquiv_natural

private theorem roundScreen_homology (a : integralSingularHomology 2 Parent(AxisMiddle)) :
    integralSingularHomologyMap 2 roundScreen (integralSingularHomologyMap 2 joinRadialMid a) =
      integralSingularHomologyMap 2 (Parent(normHorizontal).comp Parent(horizontal)) a := by
  let H := integralSingularHomologyHomotopyEquiv 2 Parent(horizontalEquiv)
  let y := H a
  have hsec : integralSingularHomologyMap 2 axisEquator y = a := by
    apply H.injective
    change integralSingularHomologyMap 2 Parent(horizontal)
      (integralSingularHomologyMap 2 axisEquator y) = y
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, horizontal_section]
    simp [integralSingularHomologyMap_id]
  conv_lhs => rw [← hsec]
  conv_rhs => rw [← hsec]
  have hp : (Parent(normHorizontal).comp Parent(horizontal)).comp axisEquator = Parent(normHorizontal) := by
    apply ContinuousMap.ext
    intro z
    have hz := congrArg (fun F : C(Parent(HorizontalPuncture),Parent(HorizontalPuncture)) => F z)
      horizontal_section
    change Parent(horizontal) (axisEquator z) = z at hz
    change Parent(normHorizontal) (Parent(horizontal) (axisEquator z)) = _
    rw [hz]
  have hs : roundScreen.comp (joinRadialMid.comp axisEquator) = Parent(normHorizontal) :=
    roundScreen_axisEquator
  simp only [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hs, hp]

private theorem compares_ordered_round_cover (a : integralSingularHomology 3 AxisDot) :
    fixedSphereShift (integralSingularHomologyMap 3 joinRadial a) =
      (integralSingularHomologyHomotopyEquiv 2
        (Parent(horizontalEquiv).trans Parent(normHorizontalEquiv))) (Parent(capBoundary) a) := by
  let : ContractibleSpace (Parent(cap) (-1)) := Parent(cap_contractible) (-1) (by norm_num)
  let : ContractibleSpace (Parent(cap) 1) := Parent(cap_contractible) 1 (by norm_num)
  let : ContractibleSpace lowSphere := spherePuncture_contractible North
  let : ContractibleSpace highSphere := spherePuncture_contractible (-North)
  have hn := canonicalNatural 1 joinRadial
    (Parent(cap) (-1)) (Parent(cap) 1) lowSphere highSphere
    (Parent(cap_open) (-1)) (Parent(cap_open) 1) Parent(cap_cover)
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover North)
    joinRadial_low joinRadial_high a
  change integralHomologyContractibleCoverEquiv 1 lowSphere highSphere
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover North)
    (integralSingularHomologyMap 3 joinRadial a) =
      integralSingularHomologyMap 2 joinRadialMid (Parent(capBoundary) a) at hn
  change integralSingularHomologyMap 2 ⟨literalEquatorSphere, literalEquatorSphere.continuous⟩
    (integralSingularHomologyMap 2 (spherePoleIntersectionHomotopyEquiv North).toFun
      (integralHomologyContractibleCoverEquiv 1 lowSphere highSphere
        isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover North)
        (integralSingularHomologyMap 3 joinRadial a))) =
    integralSingularHomologyMap 2 (Parent(normHorizontal).comp Parent(horizontal)) (Parent(capBoundary) a)
  rw [hn, ← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
  exact roundScreen_homology (Parent(capBoundary) a)

private def unrotLinear (b : S3) : E4 ≃L[ℝ] E4 := (poleRotation b).symm.toContinuousLinearEquiv

private def unrotC (b : S3) : C(E4,E4) := ⟨unrotLinear b, (unrotLinear b).continuous⟩

private theorem unrotC_punctured (b : S3) : MapsTo (unrotC b) X X :=
  fun _ h hz => h ((unrotLinear b).injective (hz.trans (map_zero (unrotLinear b)).symm))

private abbrev radial : C(X,S3) := (puncturedSpaceSphereHomotopyEquiv E4).toFun

private theorem radial_unrotate (b : S3) :
    joinRadial.comp (Parent(unrotate) b) =
      radial.comp (singularPairRestriction (unrotC b) (unrotC_punctured b)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  have hj : Parent(joinAxis) ((Parent(unrotate) b x).val) = unrotLinear b x.val :=
    Parent(splitAxisHomeo).symm_apply_apply (unrotLinear b x.val)
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, joinRadial_value,
    puncturedSpaceSphereHomotopyEquiv_apply, hj]
  rfl

private theorem unrot_acts_trivially_rel (b : S3) :
    integralRelativeHomologyMap 4 (unrotC b) (unrotC_punctured b) = LinearMap.id := by
  have hd : Module.finrank ℝ E4 = 4 := by simp [E4, SphereChart.E4]
  have hs (n : ℕ) (hn : Module.finrank ℝ E4 = n) :
      integralRelativeHomologyMap n (unrotC b) (unrotC_punctured b) =
        (SignType.sign (LinearMap.det (unrotLinear b).toLinearMap) : ℤ) • LinearMap.id := by
    subst n
    exact integralRelativeHomologyMap_linearEquiv_eq_det_sign (unrotLinear b)
  have heq : (poleRotation b).toLinearMap.comp (poleRotation b).symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact (poleRotation b).apply_symm_apply v
  have hdet := congrArg LinearMap.det heq
  rw [LinearMap.det_comp, poleRotation_det, one_mul, LinearMap.det_id] at hdet
  have hdet' : LinearMap.det (unrotLinear b).toLinearMap = 1 := hdet
  rw [hs 4 hd, hdet']
  simp

private theorem actual_recursive_generator_is_a_unit :
    IsUnit (fixedOutwardTargetCoordinates targetGenerator) := by
  let Eold := integralEuclideanLocalTopZeroEquiv E4 2 (by simp [E4, SphereChart.E4])
  let u : ℤ ≃ₗ[ℤ] ℤ := Eold.symm.trans fixedOutwardTargetCoordinates
  have hOne : u 1 = fixedOutwardTargetCoordinates targetGenerator := by
    change fixedOutwardTargetCoordinates (Eold.symm 1) = fixedOutwardTargetCoordinates targetGenerator
    unfold targetGenerator
    rfl
  rw [← hOne]
  obtain ⟨k,hk⟩ := u.surjective 1
  have hu : u k = k * u 1 := calc
    u k = u (k • (1 : ℤ)) := congrArg u (mul_one k).symm
    _ = k • u 1 := map_zsmul u k 1
    _ = k * u 1 := rfl
  exact isUnit_iff_dvd_one.mpr ⟨k, hk.symm.trans (hu.trans (mul_comm _ _))⟩

/-- The actual divided-ray boundary, including its pole rotation, reads the
same oriented round equator generator on every relative class. The choice
implicit in a recursive generator is not silently set to +1. -/
theorem signed_actual_target_boundary_has_fixed_outward_coordinates :
  ∀ (b : S3) (a : integralRelativeHomology 4 X),
    signedGaussBoundary b (integralRelativeConnecting 3 X a) =
      fixedOutwardTargetCoordinates a • sphere2EquatorGeneratorZ ∧
    (fixedOutwardTargetCoordinates targetGenerator).natAbs = 1 := by
  intro b a
  refine ⟨?_, Int.isUnit_iff_natAbs_eq.mp actual_recursive_generator_is_a_unit⟩
  let c := integralRelativeConnecting 3 X a
  have hr : integralSingularHomologyMap 3
      (singularPairRestriction (unrotC b) (unrotC_punctured b)) c = c := by
    have h := LinearMap.congr_fun (integralRelativeConnecting_natural 3
      (unrotC b) (unrotC_punctured b)) a
    change integralSingularHomologyMap 3
      (singularPairRestriction (unrotC b) (unrotC_punctured b)) c =
      integralRelativeConnecting 3 X (integralRelativeHomologyMap 4
        (unrotC b) (unrotC_punctured b) a) at h
    simpa only [unrot_acts_trivially_rel, LinearMap.id_apply] using h
  have hPublicMap : signedGaussBoundary b c =
      (integralSingularHomologyHomotopyEquiv 2
        (Parent(horizontalEquiv).trans Parent(normHorizontalEquiv)))
        (Parent(capBoundary) (integralSingularHomologyMap 3 (Parent(unrotate) b) c)) :=
    Eq.refl (signedGaussBoundary b c)
  have hCompare : signedGaussBoundary b c = fixedSphereShift (integralSingularHomologyMap 3 radial c) := by
    rw [hPublicMap, ← compares_ordered_round_cover, ← LinearMap.comp_apply, ← integralSingularHomologyMap_comp,
      radial_unrotate, integralSingularHomologyMap_comp, LinearMap.comp_apply, hr]
  change signedGaussBoundary b c = _
  rw [hCompare]
  exact (sphere2EquatorGeneratorZ_spans (fixedSphereShift (integralSingularHomologyMap 3 radial c))).symm

end KnotHolonomy.ProofExecution20261113.OriginalGaussTargetBoundaryUsesItsFixedOutwardCoordinates
