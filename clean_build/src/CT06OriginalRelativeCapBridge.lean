import CT06OriginalCapEvaluationBridge
import CT06OriginalRelativeCochains
import CT06NativeCapHomology
import CT06OriginalH2Class

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalRelativeCapBridge
open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open CT06OriginalFrontCap24 CT06Cap24Differential CT06RelativeCap24Cycle CT06NativeCapHomology
open CT06OriginalCapEvaluationBridge CT06OriginalH2Class

variable (X : Type) [TopologicalSpace X] (A : Set X)
private abbrev P := CT06OriginalRelativeCochains.pair X A

/-- The native relative cap evaluates precisely SOURCE's integer cochain and chain. -/
theorem relativeCap_original_on_chain
    (a : (CT06OriginalRelativeCochains.relativeChains X A).X 2 ⟶ coef ℤ) (z : Chain 4 X) :
    (relativeCap24 ℤ (P X A) a).hom ((CT06OriginalRelativeCochains.projection X A).f 4 z) =
      capTwoFour X (CT06OriginalRelativeCochains.integerCochain X A 2 a) z := by
  have h : (CT06OriginalRelativeCochains.projection X A).f 4 ≫ relativeCap24 ℤ (P X A) a =
      frontCap24 ℤ (TopCat.toSSet.obj (TopCat.of X)) ((CT06OriginalRelativeCochains.projection X A).f 2 ≫ a) := by
    rw [nativeCap24_eq, relativeFaces_proj, frontCap24_composite]
    rfl
  exact (ConcreteCategory.congr_hom h z).trans
    (LinearMap.congr_fun (nativeCap_eq_original X ((CT06OriginalRelativeCochains.projection X A).f 2 ≫ a)) z)

theorem original_relative_top_closed (z : Chain 4 X)
    (hz : SupportedIn 3 A ((integralSingularChains X).d 4 3 z)) :
    (CT06OriginalRelativeCochains.relativeChains X A).d 4 3 ((CT06OriginalRelativeCochains.projection X A).f 4 z) = 0 := by
  obtain ⟨b, hb⟩ := hz
  have hc := ConcreteCategory.congr_hom (CT06OriginalRelativeCochains.projection_comm X A 4 3) z
  change (CT06OriginalRelativeCochains.relativeChains X A).d 4 3 ((CT06OriginalRelativeCochains.projection X A).f 4 z) =
    (CT06OriginalRelativeCochains.projection X A).f 3 ((integralSingularChains X).d 4 3 z) at hc
  rw [← hb] at hc
  exact hc.trans (ConcreteCategory.congr_hom (CT06OriginalRelativeCochains.projection_condition X A 3) b)

/-- The relative H4 representative is the literal projection of the same SOURCE z. -/
def sourceTopRep (z : Chain 4 X)
    (hz : SupportedIn 3 A ((integralSingularChains X).d 4 3 z)) : TopRep ℤ (P X A) :=
  ⟨(CT06OriginalRelativeCochains.projection X A).f 4 z, by
    change (CT06OriginalRelativeCochains.relativeChains X A).d 4 ((ComplexShape.down ℕ).next 4)
      ((CT06OriginalRelativeCochains.projection X A).f 4 z) = 0
    rw [ChainComplex.next_nat_succ 3]
    exact original_relative_top_closed X A z hz⟩

theorem sourceTopRep_val (z : Chain 4 X)
    (hz : SupportedIn 3 A ((integralSingularChains X).d 4 3 z)) :
    (sourceTopRep X A z hz).val = (CT06OriginalRelativeCochains.projection X A).f 4 z := rfl

theorem capRep_val_original (a : CoRep ℤ (P X A)) (z : Chain 4 X)
    (hz : SupportedIn 3 A ((integralSingularChains X).d 4 3 z)) :
    (capRep ℤ (P X A) a (sourceTopRep X A z hz)).val =
      capTwoFour X (CT06OriginalRelativeCochains.integerCochain X A 2 (cochainRep ℤ (P X A) a)) z :=
  relativeCap_original_on_chain X A (cochainRep ℤ (P X A) a) z

theorem native_cap_represents_original (a : CoRep ℤ (P X A)) (z : Chain 4 X)
    (hz : SupportedIn 3 A ((integralSingularChains X).d 4 3 z)) :
    RepresentsH2 (capTwoFour X (CT06OriginalRelativeCochains.integerCochain X A 2 (cochainRep ℤ (P X A) a)) z)
      (capOnHomology ℤ (P X A) (moduleHomologyClass (SCco ℤ (P X A)) a)
        (moduleHomologyClass (SCtop ℤ (P X A)) (sourceTopRep X A z hz))) := by
  rw [capOnHomology_ofReps]
  have h := original_represents_moduleClass (X := X)
    (capRep ℤ (P X A) a (sourceTopRep X A z hz))
  rw [capRep_val_original] at h
  exact h

#print axioms relativeCap_original_on_chain
#print axioms original_relative_top_closed
#print axioms sourceTopRep
#print axioms capRep_val_original
#print axioms native_cap_represents_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalRelativeCapBridge
