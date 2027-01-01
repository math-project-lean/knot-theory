import CT06NativeEvaluation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicTopology Opposite

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06AbsoluteEvaluation

open DifferentialGeometry.Topology
open CT06OriginalFrontCap24 CT06RelativeCap24Cycle CT06NativeCapHomology
open CT06NativeEvaluation CT06OriginalAbsoluteForgetSquare

abbrev absoluteCochains (P : TopPair.{0}) := (nativeCochains ℤ).obj (op (abs ℤ P))
abbrev SCabsoluteCochains (P : TopPair.{0}) := (absoluteCochains P).sc 2
abbrev HabsoluteCochains (P : TopPair.{0}) := (SCabsoluteCochains P).homology
abbrev AbsoluteCoRep (P : TopPair.{0}) := LinearMap.ker (SCabsoluteCochains P).g.hom

def absoluteEvaluateRep (P : TopPair.{0}) (a : AbsoluteCoRep P) (c : AbsRep ℤ P) : ℤ :=
  (a.val.hom c.val).down

private theorem transport_d {s : ComplexShape ℕ}
    (C : HomologicalComplex (ModuleCat.{0} ℤ) s) {i j k : ℕ}
    (e : i = j) (v : C.X i) :
    (C.d i k).hom v = (C.d j k).hom
      (cast (congrArg (fun q => (C.X q : Type)) e) v) := by
  subst j
  rfl

theorem absoluteEvaluateRep_cochain_class (P : TopPair.{0}) (a a' : AbsoluteCoRep P)
    (c : AbsRep ℤ P)
    (ha : moduleHomologyClass (SCabsoluteCochains P) a' =
      moduleHomologyClass (SCabsoluteCochains P) a) :
    absoluteEvaluateRep P a' c = absoluteEvaluateRep P a c := by
  obtain ⟨b,hb⟩ := (moduleHomologyClass_eq_iff (SCabsoluteCochains P) a' a).1 ha
  have upPrev : (ComplexShape.up ℕ).prev 2 = 1 :=
    (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl)
  let b1 : (absoluteCochains P).X 1 :=
    cast (congrArg (fun q => ((absoluteCochains P).X q : Type)) upPrev) b
  have hb' : (abs ℤ P).d 2 1 ≫ (b1 : (abs ℤ P).X 1 ⟶ coef ℤ) = a'.val - a.val :=
    (transport_d (absoluteCochains P) upPrev b).symm.trans hb
  have hc := LinearMap.mem_ker.mp c.property
  change (abs ℤ P).d 2 ((ComplexShape.down ℕ).next 2) c.val = 0 at hc
  rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at hc
  have h := ConcreteCategory.congr_hom hb' c.val
  change b1.hom ((abs ℤ P).d 2 1 c.val) = a'.val.hom c.val - a.val.hom c.val at h
  rw [hc,map_zero] at h
  exact congrArg ULift.down (sub_eq_zero.mp h.symm)

theorem absoluteEvaluateRep_cycle_class (P : TopPair.{0}) (a : AbsoluteCoRep P)
    (c c' : AbsRep ℤ P)
    (hc : moduleHomologyClass (SCabs ℤ P) c' = moduleHomologyClass (SCabs ℤ P) c) :
    absoluteEvaluateRep P a c' = absoluteEvaluateRep P a c := by
  obtain ⟨b,hb⟩ := (moduleHomologyClass_eq_iff (SCabs ℤ P) c' c).1 hc
  have downPrev : (ComplexShape.down ℕ).prev 2 = 3 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl)
  let b3 : (abs ℤ P).X 3 := cast (congrArg (fun q => ((abs ℤ P).X q : Type)) downPrev) b
  have hb' : (abs ℤ P).d 3 2 b3 = c'.val - c.val :=
    (transport_d (abs ℤ P) downPrev b).symm.trans hb
  have hz := LinearMap.mem_ker.mp a.property
  change (absoluteCochains P).d 2 ((ComplexShape.up ℕ).next 2) a.val = 0 at hz
  rw [(ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 2 3 from rfl)] at hz
  change (abs ℤ P).d 3 2 ≫ a.val = 0 at hz
  have hh := ConcreteCategory.congr_hom hz b3
  change a.val.hom ((abs ℤ P).d 3 2 b3) = 0 at hh
  rw [hb',map_sub] at hh
  exact congrArg ULift.down (sub_eq_zero.mp hh)

def absoluteEvaluate (P : TopPair.{0}) (a : HabsoluteCochains P) (h : Habs ℤ P) : ℤ :=
  absoluteEvaluateRep P
    (Classical.choose (moduleHomologyClass_surjective (SCabsoluteCochains P) a))
    (Classical.choose (moduleHomologyClass_surjective (SCabs ℤ P) h))

theorem absoluteEvaluate_ofReps (P : TopPair.{0}) (a : AbsoluteCoRep P) (c : AbsRep ℤ P) :
    absoluteEvaluate P (moduleHomologyClass (SCabsoluteCochains P) a)
      (moduleHomologyClass (SCabs ℤ P) c) = absoluteEvaluateRep P a c := by
  unfold absoluteEvaluate
  exact (absoluteEvaluateRep_cochain_class P _ _ _
    (Classical.choose_spec (moduleHomologyClass_surjective (SCabsoluteCochains P) _))).trans
      (absoluteEvaluateRep_cycle_class P _ _ _
        (Classical.choose_spec (moduleHomologyClass_surjective (SCabs ℤ P) _)))

def forgetShortComplexMap (P : TopPair.{0}) : SCco ℤ P ⟶ SCabsoluteCochains P :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).map
    ((nativeCochains ℤ).map (P.singularChainComplexπ (coef ℤ)).op)

private theorem integralDual_moduleClass {A B : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : A ⟶ B)
    (a : LinearMap.ker (((nativeCochains ℤ).obj (op B)).sc 2).g.hom) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).map
      (CT05ActualSmallCochainInverse.IntegralCochainsOf.map f.op)).hom
        (moduleHomologyClass (((nativeCochains ℤ).obj (op B)).sc 2) a) =
      moduleHomologyClass (((nativeCochains ℤ).obj (op A)).sc 2)
        (moduleCycleMap
          ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).map
            ((nativeCochains ℤ).map f.op)) a) := by
  have hm : (nativeCochains ℤ).map f.op =
      CT05ActualSmallCochainInverse.IntegralCochainsOf.map f.op := rfl
  rw [← hm]
  exact moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).map
      ((nativeCochains ℤ).map f.op)) a

theorem forgetTwo_moduleClass (P : TopPair.{0}) (a : CoRep ℤ P) :
    (forgetTwo P).hom (moduleHomologyClass (SCco ℤ P) a) =
      moduleHomologyClass (SCabsoluteCochains P) (moduleCycleMap (forgetShortComplexMap P) a) :=
  integralDual_moduleClass (P.singularChainComplexπ (coef ℤ)) a

theorem forget_evaluateRep (P : TopPair.{0}) (a : CoRep ℤ P) (c : AbsRep ℤ P) :
    absoluteEvaluateRep P (moduleCycleMap (forgetShortComplexMap P) a) c =
      evaluateRep P a c := rfl

/-- The relative evaluation used by CT06 is literally absolute Kronecker
evaluation after forgetting support by the original `j_X`. -/
theorem absoluteEvaluate_forget (P : TopPair.{0}) (a : Hco ℤ P) (h : Habs ℤ P) :
    absoluteEvaluate P ((forgetTwo P).hom a) h = evaluate P a h := by
  obtain ⟨ar,ha⟩ := moduleHomologyClass_surjective (SCco ℤ P) a
  obtain ⟨hr,hh⟩ := moduleHomologyClass_surjective (SCabs ℤ P) h
  rw [← ha,← hh,forgetTwo_moduleClass,absoluteEvaluate_ofReps,evaluate_ofReps]
  exact forget_evaluateRep P ar hr

#print axioms absoluteEvaluate_ofReps
#print axioms absoluteEvaluate_forget

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06AbsoluteEvaluation
