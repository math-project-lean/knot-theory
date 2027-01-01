import P040DG03ThomCochain

/-! Exact conversion of equality to the retained AD08 model class into
the original degree-three coboundary gauge required by the fixed receiver. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open KnotHolonomy.ContractRevision20261109
open DG01 DG01.RationalCap DG07

theorem cohomologyClass4_eq_iff (P : TopPair.{0})
    (a b : (relQ P).X 4 ⟶ coeff)
    (ha : ((dualQ P).d 4 5).hom a = 0) (hb : ((dualQ P).d 4 5).hom b = 0) :
    cohomologyClass4 P a ha = cohomologyClass4 P b hb ↔
      ∃ β : (relQ P).X 3 ⟶ coeff, a = b + (relQ P).d 4 3 ≫ β := by
  rw [cohomologyClass4,cohomologyClass4,
    (dualQ P).moduleCat_homologyπ_eq_iff (by simp : (ComplexShape.up ℕ).prev 4 = 3)]
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  constructor
  · rintro ⟨β,hβ⟩
    refine ⟨β,?_⟩
    change (relQ P).d 4 3 ≫ β = a - b at hβ
    exact (sub_eq_iff_eq_add.mp hβ.symm).trans (add_comm _ _)
  · rintro ⟨β,hβ⟩
    refine ⟨β,?_⟩
    change (relQ P).d 4 3 ≫ β = a - b
    rw [hβ,add_sub_cancel_left]

theorem pullbackCochain4_closed {P Q : TopPair.{0}} (f : P ⟶ Q)
    (a : (dualQ Q).X 4) (ha : ((dualQ Q).d 4 5).hom a = 0) :
    ((dualQ P).d 4 5).hom ((pairChainMap f).f 4 ≫ a) = 0 := by
  have h := ConcreteCategory.congr_hom ((TopPair.singularCochainComplexMap
    (R:=coeff) (k:=ℚ) (M:=coeff) f).comm 4 5) a
  change ((dualQ P).d 4 5).hom ((pairChainMap f).f 4 ≫ a) =
    (pairChainMap f).f 5 ≫ ((dualQ Q).d 4 5).hom a at h
  rw [ha,CategoryTheory.Limits.comp_zero] at h
  exact h

theorem pullbackCochain4_class {P Q : TopPair.{0}} (f : P ⟶ Q)
    (a : (dualQ Q).X 4) (ha : ((dualQ Q).d 4 5).hom a = 0) :
    cohomologyClass4 P ((pairChainMap f).f 4 ≫ a) (pullbackCochain4_closed f a ha) =
      (TopPair.singularCohomologyMap f 4).hom (cohomologyClass4 Q a ha) := by
  exact (HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (TopPair.singularCochainComplexMap (R:=coeff) (k:=ℚ) (M:=coeff) f)
      a 5 (by simp) ha).symm

theorem AD08_model_closed :
    ((dualQ SourceCapSmallConePair.ambientFourPuncturedPair).d 4 5).hom
      (AD08.normalizedCochain AD08.retainedCocycle) = 0 := by
  change AD08.C.d 5 4 ≫ AD08.normalizedCochain AD08.retainedCocycle = 0
  have h := AD08.normalizedCochain_closed AD08.retainedCocycle
  have hn : (ComplexShape.up ℕ).next 4 = 5 :=
    (ComplexShape.up ℕ).next_eq' (by decide)
  rw [hn] at h
  exact h

theorem AD08_model_cohomologyClass4 :
    cohomologyClass4 SourceCapSmallConePair.ambientFourPuncturedPair
      (AD08.normalizedCochain AD08.retainedCocycle)
      AD08_model_closed =
      AD08.normalizedClass AD08.retainedCocycle := by
  change (AD08.D.homologyπ 4).hom
      (AD08.D.moduleCatCyclesMk (AD08.normalizedCochain AD08.retainedCocycle) 5
        (by simp) AD08_model_closed) =
      (AD08.D.homologyπ 4).hom (AD08.normalizedCocycle AD08.retainedCocycle)
  apply congrArg (AD08.D.homologyπ 4).hom
  apply AD08.D.moduleCat_iCycles_injective 4
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact (AD08.normalizedCocycle_readback AD08.retainedCocycle).symm

/-- This internal bridge turns a proved same-class fibre equality into
its actual original cochain correction. The final construction supplies
that equality from the original DG02 and positive-chart geometry. -/
def modelThomNormalizationOfClass
    (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y (PD04.V 4))
    {T : Set (Y × Y)} (G : NormalFiberGeometry Y e T)
    (τ : (dualQ (normalTubePair Y T)).X 4)
    (hτ : ((dualQ (normalTubePair Y T)).d 4 5).hom τ = 0)
    (same : ∀ p,
      (TopPair.singularCohomologyMap (normalFiberPair Y e G p) 4).hom
        (cohomologyClass4 (normalTubePair Y T) τ hτ) =
          AD08.normalizedClass AD08.retainedCocycle) :
    ModelThomNormalization Y e τ := by
  have ex (p : Y) : ∃ β : AD08.C.X 3 ⟶ AD08.R,
      normalThomPullback Y e G τ p = AD08.normalizedCochain AD08.retainedCocycle +
        AD08.C.d 4 3 ≫ β := by
    apply (cohomologyClass4_eq_iff SourceCapSmallConePair.ambientFourPuncturedPair
      (normalThomPullback Y e G τ p) (AD08.normalizedCochain AD08.retainedCocycle)
      (pullbackCochain4_closed (normalFiberPair Y e G p) τ hτ)
      AD08_model_closed).mp
    rw [AD08_model_cohomologyClass4]
    exact (pullbackCochain4_class (normalFiberPair Y e G p) τ hτ).trans (same p)
  choose β hβ using ex
  exact ⟨G,β,hβ⟩

#print axioms cohomologyClass4_eq_iff
#print axioms modelThomNormalizationOfClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
