import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06TrueInteriorWitnessInEveryCut
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ReadGlobalCapOnSignedCube
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 DG01.RationalCap
variable {Z : Type} [TopologicalSpace Z] [T2Space Z]
structure SignedCutWitness (F : Set Z) (g : Bool → C(V 4,Z)) where
  T : Set Z
  cf : T ⊆ F
  glue : ∀ y,y 3= -1 → g true y = g false y
  avoid : shellSet g ⊆ Tᶜ
  compact : IsCompact T
  s : ℝ
  phase : s ∈ Ioo (-1:ℝ) 1
  pt : g true (normalAxis s) ∈ T
  neg : ∀ y,g false y ≠ g true (normalAxis s)
  inj : Injective (supportRestriction 4 (singleton_subset_iff.mpr pt))
variable {F : Set Z} {g : Bool → C(V 4,Z)} (W : SignedCutWitness F g)
abbrev SignedCutWitness.point := g true (normalAxis W.s)
def SignedCutWitness.integral (β : ℤ) : integralRelativeHomology 4 W.Tᶜ := β • twoCopyCutClass g W.glue W.T W.avoid
theorem SignedCutWitness.atPoint (β : ℤ) (hq : MapsTo (g true) wall {W.point}ᶜ) :
    integralSupportRestriction 4 (singleton_subset_iff.mpr W.pt) (W.integral β) =
      integralRelativeHomologyMap 4 (g true) hq (β • wallCubeClass) :=
  signedTwoCopyAtInterior g W.glue W.T W.avoid ⟨W.point,W.pt⟩ W.neg hq β
#print axioms SignedCutWitness.atPoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
