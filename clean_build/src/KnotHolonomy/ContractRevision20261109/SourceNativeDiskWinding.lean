import KnotHolonomy.ContractRevision20261109.SourceNativeDiskRadial
import KnotHolonomy.ContractRevision20261109.SourceHomotopyFundamentalGroup

/-!
The actual bounded native disk has the same positive angular generator.
The proof uses its own radius-bounded deformation, not an assumed equality
of the disk domain and the punctured full normal plane.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceNativeDiskWinding
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceNativeNormalWinding SourceNativeNormalRadial
open SourceNativeProductAngleCover SourceNativeDiskRadial SourceHomotopyFundamentalGroup

theorem nativeDiskWinding_phase {r : ℝ} (v : puncturedNativeDisk r)
    (g : FundamentalGroup (puncturedNativeDisk r) v) :
    nativeDiskWinding v g = circlePi1EquivInt
      (FundamentalGroup.mapOfEq (nativeDiskRelativePhase v) (nativeDiskRelativePhase_self v) g) := by
  have h := FundamentalGroup.mapOfEq_comp
    (nativeRelativePhase (nativeDiskInclude r v)) (nativeDiskInclude r)
    (rfl : nativeDiskInclude r v=nativeDiskInclude r v) (nativeRelativePhase_self _) g
  rw [FundamentalGroup.mapOfEq_rfl] at h
  exact congrArg circlePi1EquivInt h

def nativeDiskWindingEquiv {r : ℝ} (v : puncturedNativeDisk r) :
    FundamentalGroup (puncturedNativeDisk r) v ≃* Multiplicative ℤ :=
  MulEquiv.ofBijective (nativeDiskWinding v) (by
    have he : nativeDiskWinding v = circlePi1EquivInt.toMonoidHom.comp
        (FundamentalGroup.mapOfEq (nativeDiskRelativePhase v) (nativeDiskRelativePhase_self v)) :=
      MonoidHom.ext (nativeDiskWinding_phase v)
    rw [he]
    exact circlePi1EquivInt.bijective.comp
      (mapOfEq_bijective_of_homotopyEquiv (nativeDiskPhaseHomotopyEquiv v) v
        (nativeDiskRelativePhase_self v)))

theorem nativeDiskWinding_circleSection {r : ℝ} (v : puncturedNativeDisk r)
    (g : FundamentalGroup Circle (1 : Circle)) :
    nativeDiskWinding v (FundamentalGroup.mapOfEq (nativeDiskCircleSection v)
      (nativeDiskCircleSection_one v) g)=circlePi1EquivInt g := by
  rw [nativeDiskWinding_phase,FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id
    (nativeDiskRelativePhase v) (nativeDiskCircleSection v) (nativeDiskCircleSection_one v)
    (nativeDiskRelativePhase_self v) (nativeDiskRelativePhase_comp_section v) g]

def nativeDiskPositiveClass {r : ℝ} (v : puncturedNativeDisk r) :
    FundamentalGroup (puncturedNativeDisk r) v :=
  FundamentalGroup.mapOfEq (nativeDiskCircleSection v) (nativeDiskCircleSection_one v) positiveClass

theorem nativeDiskWinding_positive {r : ℝ} (v : puncturedNativeDisk r) :
    nativeDiskWinding v (nativeDiskPositiveClass v)=Multiplicative.ofAdd (1 : ℤ) := by
  rw [nativeDiskPositiveClass,nativeDiskWinding_circleSection]
  exact positive_generator_normalization

theorem nativeDiskClass_eq_positive_zpow {r : ℝ} (v : puncturedNativeDisk r)
    (g : FundamentalGroup (puncturedNativeDisk r) v) :
    g=nativeDiskPositiveClass v ^ Multiplicative.toAdd (nativeDiskWinding v g) := by
  apply (nativeDiskWindingEquiv v).injective
  change nativeDiskWinding v g=nativeDiskWinding v (nativeDiskPositiveClass v ^ _)
  rw [map_zpow,nativeDiskWinding_positive]
  change Multiplicative.ofAdd (Multiplicative.toAdd (nativeDiskWinding v g))=
    Multiplicative.ofAdd (Multiplicative.toAdd (nativeDiskWinding v g) • (1 : ℤ))
  simp

theorem nativeDiskCharacter_eq_winding {r : ℝ} (v : puncturedNativeDisk r)
    (L : FundamentalGroup (puncturedNativeDisk r) v →* Multiplicative ℤ)
    (hL : L (nativeDiskPositiveClass v)=Multiplicative.ofAdd (1 : ℤ))
    (g : FundamentalGroup (puncturedNativeDisk r) v) : L g=nativeDiskWinding v g := by
  conv_lhs => rw [nativeDiskClass_eq_positive_zpow v g]
  rw [map_zpow,hL]
  change Multiplicative.ofAdd (Multiplicative.toAdd (nativeDiskWinding v g) • (1 : ℤ))=
    Multiplicative.ofAdd (Multiplicative.toAdd (nativeDiskWinding v g))
  simp

#print axioms nativeDiskWindingEquiv
#print axioms nativeDiskWinding_positive
#print axioms nativeDiskCharacter_eq_winding
end KnotHolonomy.ContractRevision20261109.SourceNativeDiskWinding
