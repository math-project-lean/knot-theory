import KnotHolonomy.ContractRevision20261109.SourceSphereCyclicPair001

/-! The ORIGINAL sphere-coordinate retraction sends the rotated literal
equator to the SAME positive complex circle, point for point. Only the
actual stereographic factor two and positive radial normalization occur. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Metric NormedSpace
open scoped InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalEquatorRetraction001
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open SourceSphereEquatorGeometry001 SourceSphereNorthRelativeClass001
open SourceSphereCyclicRotation001 SourceSphereCyclicPair001 SourceOriginalRationalCover001

abbrev originalPoleIntersection := subspaceIntersection originalNorthComplement originalSouthComplement

def originalPoleCircleEquiv : ContinuousMap.HomotopyEquiv originalPoleIntersection Circle :=
  (spherePoleIntersectionHomotopyEquiv standardNorthPoleZ).trans
    northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv

def originalEquatorRetraction : C(originalPoleIntersection,Circle) := originalPoleCircleEquiv.toFun

def cyclicEquatorInclusion : C(Circle,originalPoleIntersection) :=
  (TopPair.Hom.snd cyclicNorthPairMap).hom.comp
    (equatorToNorthPuncture.comp equatorCircleInclusion)

theorem cyclicVector_circle_original_plane (z : Circle) :
    cyclicVector (circleVector z)=(complexNorthEquatorIsometryZ (z:ℂ):SphereVector) := by
  ext i
  rw [complexNorthEquatorIsometryZ_coordinates]
  fin_cases i <;> rfl

theorem cyclicEquatorInclusion_stereo (z : Circle) :
    sphereDoublePunctureHomeomorph standardNorthPoleZ (cyclicEquatorInclusion z)=
      (2:ℝ) • complexNorthEquatorIsometryZ (z:ℂ) := by
  apply Subtype.ext
  change (stereoToFun (-(standardNorthPoleZ:SphereVector))
    (cyclicVector (circleVector z)):SphereVector)=_
  rw [cyclicVector_circle_original_plane,stereoToFun_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hi : inner ℝ (-(standardNorthPoleZ:SphereVector))
      (complexNorthEquatorIsometryZ (z:ℂ):SphereVector)=0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (complexNorthEquatorIsometryZ (z:ℂ)).property
  simp only [innerSL_apply_apply,hi,sub_zero,div_one]

theorem originalEquatorRetraction_cyclic (z : Circle) :
    originalEquatorRetraction (cyclicEquatorInclusion z)=z := by
  apply northEquatorCircleHomeomorphZ.injective
  change northEquatorCircleHomeomorphZ
      (northEquatorCircleHomeomorphZ.symm
        ((puncturedSpaceSphereHomotopyEquiv NorthEquatorPlaneZ).toFun
          (sphereDoublePunctureHomeomorph standardNorthPoleZ (cyclicEquatorInclusion z))))=
    northEquatorCircleHomeomorphZ z
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rw [puncturedSpaceSphereHomotopyEquiv_apply,cyclicEquatorInclusion_stereo,
    norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(2:ℝ)),
    complexNorthEquatorIsometryZ.norm_map,Circle.norm_coe,mul_one,smul_smul]
  norm_num
  rfl

theorem originalEquatorRetraction_comp_cyclic :
    originalEquatorRetraction.comp cyclicEquatorInclusion=ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  exact originalEquatorRetraction_cyclic

def originalEquatorH1Iso : H1Object originalPoleIntersection ≅ H1Object Circle :=
  homotopyEquivH1Iso originalPoleCircleEquiv

theorem originalEquatorH1Iso_hom : originalEquatorH1Iso.hom=
    H1Functor.map (TopCat.ofHom originalEquatorRetraction) := rfl

#print axioms originalEquatorRetraction_cyclic
#print axioms originalEquatorH1Iso
end KnotHolonomy.ContractRevision20261109.SourceOriginalEquatorRetraction001
