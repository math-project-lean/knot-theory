import KnotHolonomy.Dots.Development.ReferenceConnection.RadialComplement
import KnotHolonomy.Topology.CircleFundamentalGroup
import Mathlib.Topology.Homotopy.Product

/-! Actual positively oriented torus loop classes, their genuine commutation,
and their images in the actual complement at an explicit radius and whisker.
The first torus coordinate is the chosen geometric longitude, not a preferred
longitude identification. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Topology.CircleFundamentalGroup
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- The positive normal-circle class in the literal second torus factor. -/
def peripheralMeridianTorusClass : FundamentalGroup TorusSource (1, 1) :=
  Path.Homotopic.prod (Path.Homotopic.Quotient.refl (1 : Circle))
    (Path.Homotopic.Quotient.mk positiveLoop)

/-- The positive base-circle class in the literal first torus factor. -/
def peripheralLongitudeTorusClass : FundamentalGroup TorusSource (1, 1) :=
  Path.Homotopic.prod (Path.Homotopic.Quotient.mk positiveLoop)
    (Path.Homotopic.Quotient.refl (1 : Circle))

/-- Genuine torus commutation follows from the product path homotopies. -/
theorem peripheralTorusClasses_commute :
    Commute peripheralLongitudeTorusClass peripheralMeridianTorusClass := by
  change (peripheralMeridianTorusClass.trans peripheralLongitudeTorusClass) =
    peripheralLongitudeTorusClass.trans peripheralMeridianTorusClass
  simp only [peripheralMeridianTorusClass, peripheralLongitudeTorusClass,
    Path.Homotopic.comp_prod_eq_prod_comp,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]

/-- The literal based whisker operation is a genuine group homomorphism,
respecting Mathlib's reversed multiplication convention. -/
def peripheralWhiskerHom {X : Type*} [TopologicalSpace X] {b x : X}
    (η : Path.Homotopic.Quotient b x) : FundamentalGroup X x →* FundamentalGroup X b where
  toFun γ := (η.trans γ).trans η.symm
  map_one' := by
    change (η.trans (Path.Homotopic.Quotient.refl x)).trans η.symm = Path.Homotopic.Quotient.refl b
    simp
  map_mul' γ δ := by
    change (η.trans (δ.trans γ)).trans η.symm =
      ((η.trans δ).trans η.symm).trans ((η.trans γ).trans η.symm)
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc η.symm η,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Actual torus inclusion at the explicit positive tube radius, followed
by the actual chosen based whisker. No presentation is involved. -/
def radialPeripheralHom (K : Representative) (b : Complement K)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K)
    (η : Path.Homotopic.Quotient b (radialTubePoint K r hr hrR (1, 1))) :
    FundamentalGroup TorusSource (1, 1) →* FundamentalGroup (Complement K) b :=
  (peripheralWhiskerHom η).comp
    (FundamentalGroup.map ⟨radialTubePoint K r hr hrR, (radialTubePoint_contMDiff K r hr hrR).continuous⟩ (1, 1))

/-- The exact positively oriented geometric longitude and meridian images
commute in the actual complement group, before applying any representation. -/
theorem radialPeripheralClasses_commute (K : Representative) (b : Complement K)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K)
    (η : Path.Homotopic.Quotient b (radialTubePoint K r hr hrR (1, 1))) :
    Commute (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass)
      (radialPeripheralHom K b r hr hrR η peripheralMeridianTorusClass) :=
  peripheralTorusClasses_commute.map (radialPeripheralHom K b r hr hrR η)

end KnotHolonomy.Dots.Development.FlatCorrespondence
