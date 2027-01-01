import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20PrimitiveKernel
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family
open DifferentialGeometry.Topology

def actualCompactExteriorHomologyEquiv (K : Representative) (n : ℕ) :
    integralSingularHomology n (KnotExterior.Exterior K) ≃ₗ[ℤ] integralSingularHomology n (ExteriorOpen K) := by
  let e := actualExteriorHomotopyEquiv K
  let i := integralSingularHomologyMap n e.toFun
  let p := integralSingularHomologyMap n e.invFun
  have hpi : p.comp i = LinearMap.id := by
    have h := integralSingularHomologyMap_homotopic n e.left_inv
    rw [integralSingularHomologyMap_comp,integralSingularHomologyMap_id] at h
    exact h
  have hip : i.comp p = LinearMap.id := by
    have h := integralSingularHomologyMap_homotopic n e.right_inv
    rw [integralSingularHomologyMap_comp,integralSingularHomologyMap_id] at h
    exact h
  exact { toLinearMap := i
          invFun := p
          left_inv := fun x => congrArg (fun L => L x) hpi
          right_inv := fun x => congrArg (fun L => L x) hip }

def actualCompactExteriorIntegerEquiv (K : Representative) (anchor : Circle) (D : GG19Data K anchor) :
    H1 (KnotExterior.Exterior K) ≃+ ℤ :=
  (actualCompactExteriorHomologyEquiv K 1).toAddEquiv.trans (originalExteriorIntegerEquiv K anchor D)

def originalCompactPositiveMeridianClass (K : Representative) (anchor : Circle) : H1 (KnotExterior.Exterior K) :=
  integralSingularHomologyMap 1 (KnotExteriorRetraction.retractionMap K)
    (originalExteriorPositiveMeridianClass K anchor)

theorem actualCompactExteriorInteger_positive_meridian (K : Representative) (anchor : Circle) (D : GG19Data K anchor) :
    actualCompactExteriorIntegerEquiv K anchor D (originalCompactPositiveMeridianClass K anchor)=1 := by
  change originalExteriorIntegerEquiv K anchor D
    ((actualCompactExteriorHomologyEquiv K 1) ((actualCompactExteriorHomologyEquiv K 1).symm
      (originalExteriorPositiveMeridianClass K anchor)))=1
  rw [LinearEquiv.apply_symm_apply]
  exact originalExteriorInteger_positive_meridian K anchor D

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualCompactExteriorHomologyEquiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualCompactExteriorInteger_positive_meridian
