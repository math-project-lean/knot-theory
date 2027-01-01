import P029SC28ComplexCap

/-! Naturality of the exact complex relative AW cap at cohomology level. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.ComplexCap
open DG01 DG01.RationalCap
abbrev cPush {X Y : TopCat.{0}} (f : X ⟶ Y) := SSet.chainComplexMap (TopCat.toSSet.map f) CurrentCoefficients.ccCoeff
abbrev cChains := ChainComplex (ModuleCat.{0} ℂ) ℕ

@[reassoc] theorem cPush_generator {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (s : simplex X n) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ (cPush f).f n =
      (TopCat.toSSet.obj Y).ιChainComplex (pushSimplex f n s) :=
  SSet.ι_chainComplexMap_f _ _ _ CurrentCoefficients.ccCoeff s

theorem complexAW_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (A : (awCChains Y).X p ⟶ CurrentCoefficients.ccCoeff) :
    (cPush f).f (p+q) ≫ complexAW Y p q A =
      complexAW X p q ((cPush f).f p ≫ A) ≫ (cPush f).f q := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [cPush_generator_assoc,complexAW_simplex,complexAW_simplex_assoc,awFaces_push]
  simp only [Category.assoc,cPush_generator,cPush_generator_assoc]


abbrev pairChainMap {P Q : TopPair.{0}} (f : P ⟶ Q) :=
  SSetPair.chainComplexMap (TopPair.toSSetPair.map f) CurrentCoefficients.ccCoeff

theorem pairπ_natural_f {P Q : TopPair.{0}} (f : P ⟶ Q) (k : ℕ) :
    (cPush (f.right : P.right ⟶ Q.right)).f k ≫ pairπ Q k = pairπ P k ≫ (pairChainMap f).f k := by
  exact congrArg (fun u => u.f k) (SSetPair.chainComplexπ_naturality CurrentCoefficients.ccCoeff (TopPair.toSSetPair.map f))


theorem relativeAW_natural {P Q : TopPair.{0}} (f : P ⟶ Q) (p q : ℕ)
    (A : ((TopPair.toSSetPair.obj Q).chainComplex CurrentCoefficients.ccCoeff).X p ⟶ CurrentCoefficients.ccCoeff) :
    (pairChainMap f).f (p+q) ≫ relativeAW Q p q A =
      relativeAW P p q ((pairChainMap f).f p ≫ A) ≫ (cPush (f.right : P.right ⟶ Q.right)).f q := by
  let i : P.right ⟶ Q.right := f.right
  letI := pairπ_epi P (p+q)
  apply (cancel_epi (pairπ P (p+q))).mp
  rw [←Category.assoc (pairπ P (p+q)) ((pairChainMap f).f (p+q)),←pairπ_natural_f f]
  rw [Category.assoc,relativeAW_π]
  rw [←Category.assoc (pairπ P (p+q)) (relativeAW P p q _),relativeAW_π]
  have square : (cPush i).f p ≫ pairπ Q p ≫ A = pairπ P p ≫ (pairChainMap f).f p ≫ A := by
    simpa only [Category.assoc] using congrArg (fun u => u ≫ A) (pairπ_natural_f f p)
  exact (complexAW_natural i p q (pairπ Q p ≫ A)).trans
    (congrArg (fun b => complexAW P.right p q b ≫ (cPush i).f q) square)


abbrev relCochainMap {P Q : TopPair.{0}} (f : P ⟶ Q) :=
  (TauCeti.ChainComplex.linearYonedaFunctor ℂ CurrentCoefficients.ccCoeff).map (pairChainMap f).op

private theorem mapped_closed {K L : ChainComplex (ModuleCat.{0} ℂ) ℕ}
    (F : K ⟶ L) (i j : ℕ) (z : K.X i) (h : (K.d i j).hom z = 0) :
    (L.d i j).hom ((F.f i).hom z) = 0 := by
  have r := ConcreteCategory.congr_hom (F.comm i j) z
  change (L.d i j).hom ((F.f i).hom z) = (F.f j).hom ((K.d i j).hom z) at r
  simpa [h] using r

private theorem pulled_closed {P Q : TopPair.{0}} (f : P ⟶ Q)
    (a : (dualC Q).X 2) (h : ((dualC Q).d 2 3).hom a = 0) :
    ((dualC P).d 2 3).hom (((relCochainMap f).f 2).hom a) = 0 := by
  have r := ConcreteCategory.congr_hom ((relCochainMap f).comm 2 3) a
  change ((dualC P).d 2 3).hom (((relCochainMap f).f 2).hom a) = ((relCochainMap f).f 3).hom (((dualC Q).d 2 3).hom a) at r
  exact r.trans ((congrArg (((relCochainMap f).f 3).hom) h).trans (map_zero _))

private theorem cyEq {K : cChains} (a b : K.X 2) (ha hb) (hh : a = b) : cyclass K a ha = cyclass K b hb := by subst b; rfl

theorem capH24_natural {P Q : TopPair.{0}} (f : P ⟶ Q) (A : (dualC Q).homology 2) (Z : (relC P).homology 4) :
    capH24 Q A ((HomologicalComplex.homologyMap (pairChainMap f) 4).hom Z) =
      (HomologicalComplex.homologyMap (cPush (f.right : P.right ⟶ Q.right)) 2).hom
        (capH24 P ((HomologicalComplex.homologyMap (relCochainMap f) 2).hom A) Z) := by
  obtain ⟨a,ha,rfl⟩ := (dualC Q).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) A
  obtain ⟨z,hz,rfl⟩ := (relC P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) Z
  have hc := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (relCochainMap f) a 3 (by simp) ha
  have hh := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (pairChainMap f) z 3 (by simp) hz
  rw [hc,hh]
  let a' := ((relCochainMap f).f 2).hom a
  let z' := ((pairChainMap f).f 4).hom z
  have ha' := pulled_closed f a ha
  have hz' := mapped_closed (pairChainMap f) 4 3 z hz
  change capH24 Q (relCoclass Q a ha) (relCy4 Q z' hz') = (HomologicalComplex.homologyMap (cPush (f.right : P.right ⟶ Q.right)) 2).hom (capH24 P (relCoclass P a' ha') (relCy4 P z hz))
  rw [capH24_representatives,capH24_representatives]
  let c := relativeAW P 2 2 a' z
  have pc := cap22_cycle P a' ha' z hz
  have h := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (cPush (f.right : P.right ⟶ Q.right)) c 1 (by simp) pc
  change _ = (HomologicalComplex.homologyMap (cPush (f.right : P.right ⟶ Q.right)) 2).hom (cyclass _ c pc)
  rw [show (HomologicalComplex.homologyMap (cPush (f.right : P.right ⟶ Q.right)) 2).hom (cyclass _ c pc) = _ from h]
  have hn := ConcreteCategory.congr_hom (relativeAW_natural f 2 2 a) z
  change relativeAW Q 2 2 a z' = ((cPush (f.right : P.right ⟶ Q.right)).f 2).hom c at hn
  exact cyEq _ _ _ _ hn

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.ComplexCap
