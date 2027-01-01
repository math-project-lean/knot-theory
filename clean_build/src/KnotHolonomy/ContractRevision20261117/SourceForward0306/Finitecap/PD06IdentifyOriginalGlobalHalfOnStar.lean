import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06NativeCutPairCoefficientMaps
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CertifiedSignedWindow
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option warningAsError true
set_option linter.defProp false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 GC01 DG01 DG01.RationalCap
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "B" => actualBoundary x d n hn
local notation "F" => Set.range (GC01.inclusion (B) true)
private theorem transportTwoPairImages {P Q R : TopPair.{0}} (j : ℕ) (f f' : P ⟶ R) (g g' : Q ⟶ R)
    (ef : f=f') (eg : g=g') (v : ↥(show ModuleCat ℚ from P.singularHomology coeff j)) (w : ↥(show ModuleCat ℚ from Q.singularHomology coeff j))
    (eq : (TopPair.singularHomologyMap f' coeff j).hom v = (TopPair.singularHomologyMap g' coeff j).hom w) :
    (TopPair.singularHomologyMap f coeff j).hom v = (TopPair.singularHomologyMap g coeff j).hom w := by
  subst f';subst g';exact eq
def actualCap_upper_is_chosen_rational_class (T : Set (doubleTop x d n hn)) (cf : T ⊆ (F)) :=
  fun z w v hz hw => originalGlobalCap_agreesWithUpperCut x d n hn T cf z _ _ hz
    (transportTwoPairImages 4 _ _ _ _ (actualShadowPair_sameCoefficientMap x d n hn T) (actualUpperPair_sameCoefficientMap x d n hn T) _ _
      (cutRationalSignedImagesEqual (B) T w v hw))
#print axioms actualCap_upper_is_chosen_rational_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
