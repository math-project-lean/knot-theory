import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualDenominatorIntersection
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory Limits TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG08.CurrentMVShortExact DG08.CurrentSphereMVPushout
variable {X : TopCat.{0}} (K L : Set X)

/-- The same ambient continuous simplex coproduct, with only those generators
which lie in one of the two denominator opens. -/
abbrev ambientSmallDenominator :=
  X.smallSingularSubcomplex ![Kᶜ,Lᶜ]

theorem ambientSmallDenominator_sup :
    ambientSmallDenominator K L = denominatorSubcomplex K ⊔ denominatorSubcomplex L := by
  ext n σ
  change (σ ∈ (X.smallSingularSubcomplex ![Kᶜ,Lᶜ]).obj n) ↔
    (σ ∈ (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal Kᶜ)))).obj n ∨
     σ ∈ (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal Lᶜ)))).obj n)
  rw [mem_smallSingularSubcomplex_iff X,
    mem_range_toSSet_subtypeVal_iff (X:=X) Kᶜ,mem_range_toSSet_subtypeVal_iff (X:=X) Lᶜ]
  simp only [Fin.exists_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem ambientSmallDenominator_shortExact :
    (signedPushoutComplex (currentSmallCoverChainPushout (X:=X) Kᶜ Lᶜ).toCommSq).ShortExact :=
  currentSmallCoverChainShortExact (X:=X) Kᶜ Lᶜ

#print axioms ambientSmallDenominator_sup
#print axioms ambientSmallDenominator_shortExact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
