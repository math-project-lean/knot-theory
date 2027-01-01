import CT06OriginalRawCapExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicTopology Opposite

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06NativeEvaluation

open DifferentialGeometry.Topology
open CT06OriginalFrontCap24 CT06RelativeCap24Cycle CT06NativeCapHomology
open CT06OriginalCapNaturality CT05Packet

private abbrev proj (P : TopPair.{0}) := P.singularChainComplexπ (coef ℤ)
private abbrev PC (P : TopPair.{0}) :=
  (nativeCochains ℤ).obj (op (rel ℤ P))

/-- The literal integer evaluation of a relative cocycle on an absolute cycle. -/
def evaluateRep (P : TopPair.{0}) (a : CoRep ℤ P) (c : AbsRep ℤ P) : ℤ :=
  ((cochainRep ℤ P a).hom ((proj P).f 2 c.val)).down

private theorem absRep_closed (P : TopPair.{0}) (c : AbsRep ℤ P) :
    (abs ℤ P).d 2 1 c.val = 0 := by
  have h := LinearMap.mem_ker.mp c.property
  change (abs ℤ P).d 2 ((ComplexShape.down ℕ).next 2) c.val = 0 at h
  rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at h
  exact h

private theorem transport_d {s : ComplexShape ℕ}
    (C : HomologicalComplex (ModuleCat.{0} ℤ) s) {i j k : ℕ}
    (e : i = j) (v : C.X i) :
    (C.d i k).hom v = (C.d j k).hom
      (cast (congrArg (fun q => (C.X q : Type)) e) v) := by
  subst j
  rfl

theorem evaluateRep_cochain_class (P : TopPair.{0}) (a a' : CoRep ℤ P)
    (c : AbsRep ℤ P)
    (ha : moduleHomologyClass (SCco ℤ P) a' = moduleHomologyClass (SCco ℤ P) a) :
    evaluateRep P a' c = evaluateRep P a c := by
  obtain ⟨b,hb⟩ := (moduleHomologyClass_eq_iff (SCco ℤ P) a' a).1 ha
  have upPrev : (ComplexShape.up ℕ).prev 2 = 1 :=
    (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl)
  let b1 : (PC P).X 1 := cast (congrArg (fun q => ((PC P).X q : Type)) upPrev) b
  have hb' : (rel ℤ P).d 2 1 ≫ (b1 : (rel ℤ P).X 1 ⟶ coef ℤ) =
      cochainRep ℤ P a' - cochainRep ℤ P a :=
    (transport_d (PC P) upPrev b).symm.trans hb
  have hc : (rel ℤ P).d 2 1 ((proj P).f 2 c.val) = 0 := by
    have h := ConcreteCategory.congr_hom ((proj P).comm 2 1) c.val
    change (rel ℤ P).d 2 1 ((proj P).f 2 c.val) =
      (proj P).f 1 ((abs ℤ P).d 2 1 c.val) at h
    rw [h,absRep_closed,map_zero]
  have h := ConcreteCategory.congr_hom hb' ((proj P).f 2 c.val)
  change b1.hom ((rel ℤ P).d 2 1 ((proj P).f 2 c.val)) =
    (cochainRep ℤ P a').hom ((proj P).f 2 c.val) -
      (cochainRep ℤ P a).hom ((proj P).f 2 c.val) at h
  rw [hc,map_zero] at h
  exact congrArg ULift.down (sub_eq_zero.mp h.symm)

theorem evaluateRep_cycle_class (P : TopPair.{0}) (a : CoRep ℤ P)
    (c c' : AbsRep ℤ P)
    (hc : moduleHomologyClass (SCabs ℤ P) c' = moduleHomologyClass (SCabs ℤ P) c) :
    evaluateRep P a c' = evaluateRep P a c := by
  obtain ⟨b,hb⟩ := (moduleHomologyClass_eq_iff (SCabs ℤ P) c' c).1 hc
  have downPrev : (ComplexShape.down ℕ).prev 2 = 3 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl)
  let b3 : (abs ℤ P).X 3 := cast (congrArg (fun q => ((abs ℤ P).X q : Type)) downPrev) b
  have hb' : (abs ℤ P).d 3 2 b3 = c'.val - c.val :=
    (transport_d (abs ℤ P) downPrev b).symm.trans hb
  have hz := ConcreteCategory.congr_hom (cochainRep_closed ℤ P a) ((proj P).f 3 b3)
  change (cochainRep ℤ P a).hom ((rel ℤ P).d 3 2 ((proj P).f 3 b3)) = 0 at hz
  have hd := ConcreteCategory.congr_hom ((proj P).comm 3 2) b3
  change (rel ℤ P).d 3 2 ((proj P).f 3 b3) =
    (proj P).f 2 ((abs ℤ P).d 3 2 b3) at hd
  rw [hd,hb',map_sub,map_sub] at hz
  exact congrArg ULift.down (sub_eq_zero.mp hz)

theorem evaluateRep_class (P : TopPair.{0}) (a a' : CoRep ℤ P)
    (c c' : AbsRep ℤ P)
    (ha : moduleHomologyClass (SCco ℤ P) a' = moduleHomologyClass (SCco ℤ P) a)
    (hc : moduleHomologyClass (SCabs ℤ P) c' = moduleHomologyClass (SCabs ℤ P) c) :
    evaluateRep P a' c' = evaluateRep P a c :=
  (evaluateRep_cochain_class P a a' c' ha).trans (evaluateRep_cycle_class P a c c' hc)

/-- Kronecker evaluation on the original native modules. This is not an intersection form. -/
def evaluate (P : TopPair.{0}) (a : Hco ℤ P) (h : Habs ℤ P) : ℤ :=
  evaluateRep P (Classical.choose (moduleHomologyClass_surjective (SCco ℤ P) a))
    (Classical.choose (moduleHomologyClass_surjective (SCabs ℤ P) h))

theorem evaluate_ofReps (P : TopPair.{0}) (a : CoRep ℤ P) (c : AbsRep ℤ P) :
    evaluate P (moduleHomologyClass (SCco ℤ P) a) (moduleHomologyClass (SCabs ℤ P) c) =
      evaluateRep P a c := by
  unfold evaluate
  exact evaluateRep_class P _ _ _ _
    (Classical.choose_spec (moduleHomologyClass_surjective (SCco ℤ P) _))
    (Classical.choose_spec (moduleHomologyClass_surjective (SCabs ℤ P) _))

private abbrev relMap {P Q : TopPair.{0}} (f : P ⟶ Q) :=
  TopPair.singularChainComplexMap f (coef ℤ)
private abbrev absMap {P Q : TopPair.{0}} (f : P ⟶ Q) :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) (coef ℤ)
private abbrev coSCMap {P Q : TopPair.{0}} (f : P ⟶ Q) :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).map
    ((nativeCochains ℤ).map (relMap f).op)
private abbrev absSCMap {P Q : TopPair.{0}} (f : P ⟶ Q) :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map (absMap f)

theorem evaluate_natural {P Q : TopPair.{0}} (f : P ⟶ Q)
    (a : Hco ℤ Q) (c : Habs ℤ P) :
    evaluate Q a ((absPush ℤ f).hom c) = evaluate P ((capRestr ℤ f).hom a) c := by
  obtain ⟨ar,rfl⟩ := moduleHomologyClass_surjective (SCco ℤ Q) a
  obtain ⟨cr,rfl⟩ := moduleHomologyClass_surjective (SCabs ℤ P) c
  have ha : (capRestr ℤ f).hom (moduleHomologyClass (SCco ℤ Q) ar) =
      moduleHomologyClass (SCco ℤ P) (moduleCycleMap (coSCMap f) ar) :=
    moduleHomologyClass_map (coSCMap f) ar
  have hc : (absPush ℤ f).hom (moduleHomologyClass (SCabs ℤ P) cr) =
      moduleHomologyClass (SCabs ℤ Q) (moduleCycleMap (absSCMap f) cr) :=
    moduleHomologyClass_map (absSCMap f) cr
  rw [ha,hc,evaluate_ofReps,evaluate_ofReps]
  have hn := congrArg (fun g => g.f 2)
    (TopPair.singularChainComplexπ_pair_naturality f (coef ℤ))
  have hv := ConcreteCategory.congr_hom hn cr.val
  exact congrArg (fun z => (ar.val.hom z).down) hv

/-- Small generic naturality receiver: inverse equalities are rewritten as
equalities of maps before specializing to the large actual Raw geometry. -/
theorem evaluate_extension {P Q : TopPair.{0}} (f : P ⟶ Q)
    (e : Hco ℤ P ⟶ Hco ℤ Q) (i : Habs ℤ P ⟶ Habs ℤ Q)
    (he : e ≫ capRestr ℤ f = 𝟙 _) (hi : absPush ℤ f = i)
    (a : Hco ℤ P) (h : Habs ℤ P) :
    evaluate Q (e.hom a) (i.hom h) = evaluate P a h := by
  have ha : (capRestr ℤ f).hom (e.hom a) = a := ConcreteCategory.congr_hom he a
  simpa only [hi,ha] using evaluate_natural f (e.hom a) h

open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031044Record GP031045V2 GP031050 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology

universe u
theorem actual_CT06_Raw_extension_evaluation (x : TargetSpectralPoint)
    (d : SourceWorkingDisk x) (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (a : Hco ℤ (Wp x d)) (h : Habs ℤ (Wp x d)) :
    evaluate (Xp x d S.completion) ((actual_CT05_Raw_CT06_extension x d n S).hom a)
      ((literalPush ℤ x d S.completion).hom h) = evaluate (Wp x d) a h := by
  let K := actual_CT01Data x d S.completion
  have he : actual_CT05_Raw_CT06_extension x d n S ≫
      capRestr ℤ (actualF x d S.completion K) = 𝟙 _ :=
    (congrArg (fun g => actual_CT05_Raw_CT06_extension x d n S ≫ g)
      (CT06OriginalRawCapExtension.actual_CT06_capRestr_is_canonical_degree_two x d n S)).trans
      (actual_CT05_Raw_CT06_extension_inverse x d n S).1
  exact evaluate_extension (actualF x d S.completion K)
    (actual_CT05_Raw_CT06_extension x d n S) (literalPush ℤ x d S.completion) he
    (nativeAbsPush_is_literal ℤ x d S.completion K) a h

#print axioms evaluate_ofReps
#print axioms evaluate_natural
#print axioms actual_CT06_Raw_extension_evaluation

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06NativeEvaluation
