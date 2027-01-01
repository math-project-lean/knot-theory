import P009RelativeNative

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace P009Bridge
universe u
variable {R : Type u} [Ring R]

/-- Correct a homology representative by the boundary of an actual chain lift. -/
theorem cycle_lift_exact_of_surjective_quasiIso
    {C D : ChainComplex (ModuleCat.{u} R) ℕ} (f : C ⟶ D) [QuasiIso f]
    (hf : ∀ n, Function.Surjective (f.f n).hom)
    (n : ℕ) (y : D.X n) (hy : (D.d n (n-1)).hom y = 0) :
    ∃ x : C.X n, (C.d n (n-1)).hom x = 0 ∧ (f.f n).hom x = y := by
  obtain ⟨x, hx, b, hb⟩ := cycle_lift_of_quasiIso f n y hy
  obtain ⟨a, ha⟩ := hf (n+1) b
  refine ⟨x + (C.d (n+1) n).hom a, ?_, ?_⟩
  · have hd : (C.d n (n-1)).hom ((C.d (n+1) n).hom a) = 0 :=
      ConcreteCategory.congr_hom (C.d_comp_d (n+1) n (n-1)) a
    rw [map_add, hx, hd, zero_add]
  · have he : (f.f n).hom ((C.d (n+1) n).hom a) = (D.d (n+1) n).hom b :=
      (ConcreteCategory.congr_hom (f.comm (n+1) n) a).symm.trans
        (congrArg (D.d (n+1) n).hom ha)
    rw [map_add, he, ← hb]
    abel

/-- Preserve the given target filling, using an exact lift of its cycle discrepancy. -/
theorem filling_lift_exact_of_surjective_quasiIso
    {C D : ChainComplex (ModuleCat.{u} R) ℕ} (f : C ⟶ D) [QuasiIso f]
    (hf : ∀ n, Function.Surjective (f.f n).hom)
    (n : ℕ) (x : C.X n) (hx : (C.d n (n-1)).hom x = 0)
    (b : D.X (n+1)) (hb : (D.d (n+1) n).hom b = (f.f n).hom x) :
    ∃ a : C.X (n+1), (C.d (n+1) n).hom a = x ∧ (f.f (n+1)).hom a = b := by
  obtain ⟨a, ha⟩ := filling_lift_of_quasiIso f n x hx b hb
  have hc : (D.d (n+1) n).hom (b - (f.f (n+1)).hom a) = 0 := by
    have he := ConcreteCategory.congr_hom (f.comm (n+1) n) a
    change (D.d (n+1) n).hom ((f.f (n+1)).hom a) =
      (f.f n).hom ((C.d (n+1) n).hom a) at he
    rw [map_sub, he, ha, hb, sub_self]
  have hdeg : n+1-1 = n := by omega
  obtain ⟨z, hz, he⟩ := cycle_lift_exact_of_surjective_quasiIso f hf (n+1)
    (b - (f.f (n+1)).hom a) (by rw [hdeg]; exact hc)
  have hz' : (C.d (n+1) n).hom z = 0 := by rw [hdeg] at hz; exact hz
  refine ⟨a + z, ?_, ?_⟩
  · rw [map_add, ha, hz', add_zero]
  · rw [map_add, he]
    abel

end P009Bridge

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059

variable {Y : Type} [TopologicalSpace Y]
variable {K L : (Singular (Y:=Y)).Subcomplex}
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)

theorem pairπ_degree_surjective (P : SSetPair) (n : ℕ) :
    Function.Surjective ((P.chainComplexπ rationalCoeff).f n).hom := by
  apply (ModuleCat.epi_iff_surjective _).mp
  change Epi ((((CategoryTheory.evaluation _ _).obj rationalCoeff ⋙
    (CategoryTheory.evaluation _ _).obj P ⋙ HomologicalComplex.eval _ _ n).map
      (SSetPair.chainComplexFunctorπ (ModuleCat ℚ))))
  infer_instance

/-- The original degreewise section descends through the same relative projection. -/
theorem relativeAugmentation_degree_surjective (h : K ≤ L) (n : ℕ) :
    Function.Surjective ((relativeAugmentation U h).f n).hom := by
  intro y
  obtain ⟨c, hc⟩ := pairπ_degree_surjective (smallPair U h) n y
  refine ⟨((relativeTotalπ U h).f n).hom (actualTotalSection L U n c), ?_⟩
  have he := ConcreteCategory.congr_hom
    (congrArg (fun g => g.f n) (relative_augmentation_desc U h))
    (actualTotalSection L U n c)
  change ((relativeAugmentation U h).f n).hom
      (((relativeTotalπ U h).f n).hom (actualTotalSection L U n c)) =
    ((smallPair U h).chainComplexπ rationalCoeff).f n
      (((actualTotalToSmall L U).f n).hom (actualTotalSection L U n c)) at he
  exact he.trans ((congrArg (((smallPair U h).chainComplexπ rationalCoeff).f n).hom
    (actual_total_section_readback L U n c)).trans hc)

/-- Every relative small cycle is the exact image of a relative total cycle. -/
theorem relative_small_cycle_lift_exact (h : K ≤ L) (n : ℕ)
    (c : ((smallPair U h).chainComplex rationalCoeff).X n)
    (hc : (((smallPair U h).chainComplex rationalCoeff).d n (n-1)).hom c = 0) :
    ∃ z : (relativeTotal U h).X n,
      ((relativeTotal U h).d n (n-1)).hom z = 0 ∧
      ((relativeAugmentation U h).f n).hom z = c := by
  letI := relativeAugmentation_quasiIso U h
  exact P009Bridge.cycle_lift_exact_of_surjective_quasiIso (relativeAugmentation U h)
    (relativeAugmentation_degree_surjective U h) n c hc

/-- The relative total filler maps to the given original relative small filling. -/
theorem relative_small_filling_lift_exact (h : K ≤ L) (n : ℕ)
    (z : (relativeTotal U h).X n)
    (hz : ((relativeTotal U h).d n (n-1)).hom z = 0)
    (b : ((smallPair U h).chainComplex rationalCoeff).X (n+1))
    (hb : (((smallPair U h).chainComplex rationalCoeff).d (n+1) n).hom b =
      ((relativeAugmentation U h).f n).hom z) :
    ∃ a : (relativeTotal U h).X (n+1),
      ((relativeTotal U h).d (n+1) n).hom a = z ∧
      ((relativeAugmentation U h).f (n+1)).hom a = b := by
  letI := relativeAugmentation_quasiIso U h
  exact P009Bridge.filling_lift_exact_of_surjective_quasiIso (relativeAugmentation U h)
    (relativeAugmentation_degree_surjective U h) n z hz b hb

section Native
variable {A : SSet} (f : A ⟶ Singular (Y:=Y)) [Mono f]
variable (K : (Singular (Y:=Y)).Subcomplex)
variable {m : ℕ} (V : Fin m → Set Y)

/-- Surjectivity uses the original total section and the literal native pair projection. -/
theorem nativeSmallRelativeAugmentation_degree_surjective (n : ℕ) :
    Function.Surjective ((nativeSmallRelativeAugmentation f K V).f n).hom := by
  intro y
  obtain ⟨c, hc⟩ := pairπ_degree_surjective
    ((SSetPair.of f).restrict (smallSpecies K V)) n y
  refine ⟨((relativeTotalπ V (boundaryLE f K)).f n).hom
    (actualTotalSection K V n c), ?_⟩
  have he := ConcreteCategory.congr_hom
    (congrArg (fun g => g.f n) (nativeSmallRelativeAugmentation_π f K V))
    (actualTotalSection K V n c)
  change ((nativeSmallRelativeAugmentation f K V).f n).hom
      (((relativeTotalπ V (boundaryLE f K)).f n).hom (actualTotalSection K V n c)) =
    ((((SSetPair.of f).restrict (smallSpecies K V)).chainComplexπ rationalCoeff).f n).hom
      (((actualTotalToSmall K V).f n).hom (actualTotalSection K V n c)) at he
  exact he.trans ((congrArg
    ((((SSetPair.of f).restrict (smallSpecies K V)).chainComplexπ rationalCoeff).f n).hom
    (actual_total_section_readback K V n c)).trans hc)

/-- Exact cycle lifting in the unchanged native small relative quotient, including degree zero. -/
theorem native_small_relative_cycle_lift_exact (n : ℕ)
    (c : (((SSetPair.of f).restrict (smallSpecies K V)).chainComplex rationalCoeff).X n)
    (hc : ((((SSetPair.of f).restrict (smallSpecies K V)).chainComplex rationalCoeff).d n (n-1)).hom c = 0) :
    ∃ z : (nativeRelativeTotal f K V).X n,
      ((nativeRelativeTotal f K V).d n (n-1)).hom z = 0 ∧
      ((nativeSmallRelativeAugmentation f K V).f n).hom z = c :=
  P009Bridge.cycle_lift_exact_of_surjective_quasiIso (nativeSmallRelativeAugmentation f K V)
    (nativeSmallRelativeAugmentation_degree_surjective f K V) n c hc

/-- The filler maps exactly to the supplied native relative small filling. -/
theorem native_small_relative_filling_lift_exact (n : ℕ)
    (z : (nativeRelativeTotal f K V).X n)
    (hz : ((nativeRelativeTotal f K V).d n (n-1)).hom z = 0)
    (b : (((SSetPair.of f).restrict (smallSpecies K V)).chainComplex rationalCoeff).X (n+1))
    (hb : ((((SSetPair.of f).restrict (smallSpecies K V)).chainComplex rationalCoeff).d (n+1) n).hom b =
      ((nativeSmallRelativeAugmentation f K V).f n).hom z) :
    ∃ a : (nativeRelativeTotal f K V).X (n+1),
      ((nativeRelativeTotal f K V).d (n+1) n).hom a = z ∧
      ((nativeSmallRelativeAugmentation f K V).f (n+1)).hom a = b :=
  P009Bridge.filling_lift_exact_of_surjective_quasiIso (nativeSmallRelativeAugmentation f K V)
    (nativeSmallRelativeAugmentation_degree_surjective f K V) n z hz b hb

end Native

#print axioms relativeAugmentation_degree_surjective
#print axioms relative_small_cycle_lift_exact
#print axioms relative_small_filling_lift_exact
#print axioms nativeSmallRelativeAugmentation_degree_surjective
#print axioms native_small_relative_cycle_lift_exact
#print axioms native_small_relative_filling_lift_exact

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
