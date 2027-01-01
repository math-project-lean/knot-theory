import P040ReuseDelta750OriginalPair
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere754
open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass

def originalPair {X : Type} [TopologicalSpace X] (A : Set X) :=
  TopPair.ofSubset (X:=TopCat.of X) A

/-- Canonical quotient comparison: two actual cokernels of the same original
inclusion, not an assumed definitional identification. -/
def nativePairChainIso {X : Type} [TopologicalSpace X] (A : Set X) :
    integralRelativeChains A ≅ (originalPair A).singularChainComplex integerCoefficient :=
  (cokernelIsCokernel (integralSingularChainMap (singularSubspaceInclusion A))).coconePointUniqueUpToIso
    ((originalPair A).shortExact_singularChainComplexShortComplex integerCoefficient).gIsCokernel

theorem nativePairChainIso_quotient {X : Type} [TopologicalSpace X] (A : Set X) :
    (integralRelativeChainSequence A).g ≫ (nativePairChainIso A).hom =
      (originalPair A).singularChainComplexπ integerCoefficient :=
  (cokernelIsCokernel (integralSingularChainMap (singularSubspaceInclusion A))).comp_coconePointUniqueUpToIso_hom
    ((originalPair A).shortExact_singularChainComplexShortComplex integerCoefficient).gIsCokernel
    WalkingParallelPair.one

def nativePairHomologyIso {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    integralRelativeHomology n A ≅ (originalPair A).singularHomology integerCoefficient n :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).mapIso (nativePairChainIso A)

/-- Original absolute-to-relative map commutes with the canonical comparison. -/
theorem nativeAbsolute_local {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    HomologicalComplex.homologyMap (integralRelativeChainSequence A).g n ≫
      (nativePairHomologyIso A n).hom = (originalPair A).singularHomologyπ integerCoefficient n := by
  change HomologicalComplex.homologyMap (integralRelativeChainSequence A).g n ≫
    HomologicalComplex.homologyMap (nativePairChainIso A).hom n = _
  rw [←HomologicalComplex.homologyMap_comp,nativePairChainIso_quotient]

def nativePairSequenceMap {X : Type} [TopologicalSpace X] (A : Set X) :
    integralRelativeChainSequence A ⟶ (originalPair A).singularChainComplexShortComplex integerCoefficient where
  τ₁ := 𝟙 _
  τ₂ := 𝟙 _
  τ₃ := (nativePairChainIso A).hom
  comm₁₂ := by simp; rfl
  comm₂₃ := by simpa using (nativePairChainIso_quotient A).symm

/-- The native integral connecting map is the same original TopPair connecting
map after canonical quotient comparison. -/
theorem nativePair_delta {X : Type} [TopologicalSpace X] (A : Set X) :
    (integralRelativeChainSequence_shortExact A).δ 2 1 rfl =
      (nativePairHomologyIso A 2).hom ≫ (originalPair A).singularHomologyδ integerCoefficient 2 1 rfl := by
  have h := HomologicalComplex.HomologySequence.δ_naturality (nativePairSequenceMap A)
    (integralRelativeChainSequence_shortExact A)
    ((originalPair A).shortExact_singularChainComplexShortComplex integerCoefficient) 2 1 rfl
  simp only [nativePairSequenceMap,HomologicalComplex.homologyMap_id,Category.comp_id] at h
  exact h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere754
