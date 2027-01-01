import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19Data
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family KnotBoundaryTorus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open DifferentialGeometry.Topology

def torusTubeMap (K : Representative) : H1 TorusSource →ₗ[ℤ] H1 (TubeOpen K) :=
  integralSingularHomologyMap 1 ((overlapToTube K).comp (torusInOverlap K))
def torusExteriorMap (K : Representative) : H1 TorusSource →ₗ[ℤ] H1 (ExteriorOpen K) :=
  integralSingularHomologyMap 1 ((overlapToExterior K).comp (torusInOverlap K))
def actualTorusTubeKernel (K : Representative) := (torusTubeMap K).ker

def kernelToOriginalExterior (K : Representative) :
    actualTorusTubeKernel K →ₗ[ℤ] H1 (ExteriorOpen K) where
  toFun x := torusExteriorMap K x.val
  map_add' x y := (torusExteriorMap K).map_add x.val y.val
  map_smul' n x := (map_zsmul (torusExteriorMap K).toAddMonoidHom n x.val).trans
    (int_smul_eq_zsmul (H1 (ExteriorOpen K)).isModule n _).symm

theorem kernelToOriginalExterior_injective (K : Representative) (anchor : Circle) (D : GG19Data K anchor) :
    Function.Injective (kernelToOriginalExterior K) := by
  intro x y hxy
  apply Subtype.ext
  apply D.torus_equiv.injective
  rw [D.torus_readback,D.torus_readback]
  apply Prod.ext
  · exact hxy
  · have hx : torusTubeMap K x.val=0 := x.property
    have hy : torusTubeMap K y.val=0 := y.property
    change -(torusTubeMap K x.val) = -(torusTubeMap K y.val)
    rw [hx,hy]

theorem kernelToOriginalExterior_surjective (K : Representative) (anchor : Circle) (D : GG19Data K anchor) :
    Function.Surjective (kernelToOriginalExterior K) := by
  intro a
  let t := D.torus_equiv.symm (a,0)
  have he : (torusExteriorMap K t,-torusTubeMap K t)=(a,0) :=
    (D.torus_readback t).symm.trans (D.torus_equiv.apply_symm_apply (a,0))
  have hb := congrArg Prod.snd he
  have hb0 : torusTubeMap K t=0 := neg_eq_zero.mp hb
  exact ⟨⟨t,hb0⟩,congrArg Prod.fst he⟩

/-- Actual GG20 production: the original exterior H1 is the kernel of the
literal tube-inclusion map on the original torus. This consumes the full GG19
actual MV isomorphism, without yet claiming the kernel is Z. -/
def originalExteriorAsActualTorusKernel (K : Representative) (anchor : Circle) (D : GG19Data K anchor) :
    H1 (ExteriorOpen K) ≃ₗ[ℤ] actualTorusTubeKernel K :=
  (LinearEquiv.ofBijective (kernelToOriginalExterior K)
    ⟨kernelToOriginalExterior_injective K anchor D,kernelToOriginalExterior_surjective K anchor D⟩).symm

def actualPositiveMeridianTorusClass (anchor : Circle) : H1 TorusSource :=
  integralSingularHomologyMap 1 (meridianCircle anchor) positiveCircleClass

theorem actualPositiveMeridian_in_kernel (K : Representative) (anchor : Circle) (D : GG19Data K anchor) :
    actualPositiveMeridianTorusClass anchor ∈ actualTorusTubeKernel K := by
  change integralSingularHomologyMap 1 ((overlapToTube K).comp (torusInOverlap K))
    (integralSingularHomologyMap 1 (meridianCircle anchor) positiveCircleClass) = 0
  rw [integralSingularHomologyMap_comp]
  have hm : integralSingularHomologyMap 1 (torusInOverlap K)
      (integralSingularHomologyMap 1 (meridianCircle anchor) positiveCircleClass) = actualMeridianClass K anchor := by
    unfold actualMeridianClass meridianCircleInOverlap
    rw [integralSingularHomologyMap_comp]
    rfl
  change integralSingularHomologyMap 1 (overlapToTube K)
    (integralSingularHomologyMap 1 (torusInOverlap K)
      (integralSingularHomologyMap 1 (meridianCircle anchor) positiveCircleClass)) = 0
  rw [hm]
  exact D.tube_meridian_zero

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
def originalBoundaryExteriorKernel (S : ASDSetup.Raw.{u} d nu omega) (side : Bool) (anchor : Circle) :
    H1 (ExteriorOpen (ASDGeometry.endKnot (K := K) side)) ≃ₗ[ℤ]
      actualTorusTubeKernel (ASDGeometry.endKnot (K := K) side) :=
  originalExteriorAsActualTorusKernel _ anchor (GG19Data.ofOriginalBoundary S side anchor)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.originalExteriorAsActualTorusKernel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualPositiveMeridian_in_kernel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.originalBoundaryExteriorKernel
