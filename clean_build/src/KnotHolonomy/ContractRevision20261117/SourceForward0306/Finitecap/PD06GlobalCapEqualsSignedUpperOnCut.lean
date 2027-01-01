import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06UpperCutPairCoefficientSquare
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 GC01 DG01 DG01.RationalCap
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "B" => actualBoundary x d n hn
local notation "F" => range (GC01.inclusion (B) true)
local notation "N" => range (GC01.inclusion (B) false)
local notation "Y" => doubleTop x d n hn
variable (C : Set (Y)) (cf : C ⊆ (F))
local notation "ι" => firstCopyTop x d n hn
private theorem recoverThroughPair {P Q R : TopPair.{0}} {U S : ModuleCat ℚ}
    (l : P ⟶ Q) (k : Q ⟶ R) (j : ℕ)
    (c : U ⟶ P.singularHomology coeff j) (r : U ⟶ S) (i : S ⟶ R.singularHomology coeff j)
    [IsIso (TopPair.singularHomologyMap k coeff j)]
    (sq : c ≫ TopPair.singularHomologyMap (l ≫ k) coeff j = r ≫ i)
    (z : U) (w : S) (v : ↥(show ModuleCat ℚ from Q.singularHomology coeff j)) (hz : r.hom z=w)
    (hv : i.hom w = (TopPair.singularHomologyMap k coeff j).hom v) :
    (TopPair.singularHomologyMap l coeff j).hom (c.hom z) = v := by
  apply (ModuleCat.mono_iff_injective (TopPair.singularHomologyMap k coeff j)).mp inferInstance
  rw [TopPair.singularHomologyMap_comp] at sq
  have eq := ConcreteCategory.congr_hom sq z
  exact eq.trans ((congrArg i.hom hz).trans hv)
set_option linter.defProp false
/-- Explicit application returns the equation on every representative, without flattening the massive original pair carriers. -/
noncomputable def originalGlobalCap_agreesWithUpperCut (cut : Set (doubleTop x d n hn))
    (fcut : cut ⊆ Set.range (GC01.inclusion (actualBoundary x d n hn) true)) :=
  letI := actual_allCut_firstCopy_iso x d n hn cut 4
  recoverThroughPair _ _ 4 _ _ _ (actualRelative_commonCut x d n hn cut fcut 4)
#print axioms originalGlobalCap_agreesWithUpperCut
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
