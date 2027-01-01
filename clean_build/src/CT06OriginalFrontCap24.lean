import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT05
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalFrontCap24
open CT05Packet CT05ActualOpenRelativeSmall

-- These are the literal ordered faces (0,1,2) and (2,3,4).
def front : ⦋2⦌ ⟶ ⦋4⦌ :=
  SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5)
def back : ⦋2⦌ ⟶ ⦋4⦌ :=
  SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5)

section Native
variable (k : Type) [CommRing k]
abbrev coef := ModuleCat.of k (ULift.{0} k)
private abbrev C (X : SSet.{0}) := X.chainComplex (coef k)
private abbrev s (X : SSet.{0}) (n : ℕ) := X.obj (op (SimplexCategory.mk n))

private def scalar (q : k) : coef k ⟶ coef k :=
  ModuleCat.ofHom (q • (LinearMap.id : coef k →ₗ[k] coef k))

private def value (X : SSet.{0}) (a : (C k X).X 2 ⟶ coef k) (u : s X 2) : k :=
  ((X.ιChainComplex u ≫ a).hom (ULift.up (1:k))).down

def frontCap24 (X : SSet.{0}) (a : (C k X).X 2 ⟶ coef k) : (C k X).X 4 ⟶ (C k X).X 2 :=
  Sigma.desc (fun u : s X 4 => scalar k (value k X a (X.map front.op u)) ≫
    X.ιChainComplex (X.map back.op u))

theorem frontCap24_generator (X : SSet.{0}) (a : (C k X).X 2 ⟶ coef k) (u : s X 4) :
    X.ιChainComplex u ≫ frontCap24 k X a =
      scalar k (value k X a (X.map front.op u)) ≫ X.ιChainComplex (X.map back.op u) := by
  simp [frontCap24,SSet.ιChainComplex]

private theorem face_natural {X Y : SSet.{0}} (f : X ⟶ Y) (m : ⦋2⦌ ⟶ ⦋4⦌) (u : s X 4) :
    f.app _ (X.map m.op u) = Y.map m.op (f.app _ u) :=
  ConcreteCategory.congr_hom (f.naturality m.op) u

theorem frontCap24_natural {X Y : SSet.{0}} (f : X ⟶ Y) (a : (C k Y).X 2 ⟶ coef k) :
    frontCap24 k X ((SSet.chainComplexMap f (coef k)).f 2 ≫ a) ≫
      (SSet.chainComplexMap f (coef k)).f 2 =
    (SSet.chainComplexMap f (coef k)).f 4 ≫ frontCap24 k Y a := by
  apply SSet.chainComplex_hom_ext
  intro u
  rw [← Category.assoc,frontCap24_generator,Category.assoc,SSet.ι_chainComplexMap_f,face_natural,
    ← Category.assoc,SSet.ι_chainComplexMap_f,frontCap24_generator]
  have hs : value k X ((SSet.chainComplexMap f (coef k)).f 2 ≫ a) (X.map front.op u) =
      value k Y a (Y.map front.op (f.app _ u)) := by
    unfold value
    rw [← Category.assoc,SSet.ι_chainComplexMap_f,face_natural]
  rw [hs]

variable (P : TopPair.{0})
private abbrev pp := TopPair.toSSetPair.obj P
private abbrev π := (P.singularChainComplexπ (coef k))
private abbrev pin := SSet.chainComplexMap (pp P).hom (coef k)

private theorem cap_annihilates_subspace (a : (P.singularChainComplex (coef k)).X 2 ⟶ coef k) :
    (pin k P).f 4 ≫ frontCap24 k (pp P).right ((π k P).f 2 ≫ a) = 0 := by
  have H : (pin k P).f 2 ≫ (π k P).f 2 = 0 :=
    congrArg (fun f => f.f 2) (P.cokernelCoforkSingularChainComplex (coef k)).condition
  have h := frontCap24_natural k (pp P).hom ((π k P).f 2 ≫ a)
  rw [← Category.assoc,H,zero_comp] at h
  have hz : frontCap24 k (pp P).left (0 : (C k (pp P).left).X 2 ⟶ coef k) = 0 := by
    apply SSet.chainComplex_hom_ext
    intro u
    rw [frontCap24_generator, comp_zero]
    have hv : value k (pp P).left (0 : (C k (pp P).left).X 2 ⟶ coef k)
        ((pp P).left.map front.op u) = 0 := by
      unfold value
      simp
    rw [hv]
    simp [scalar]
  change frontCap24 k (pp P).left 0 ≫ (pin k P).f 2 =
    (pin k P).f 4 ≫ frontCap24 k (pp P).right ((π k P).f 2 ≫ a) at h
  rw [hz,zero_comp] at h
  exact h.symm

private def evalCokernel (n : ℕ) :
    IsColimit (CokernelCofork.ofπ ((π k P).f n)
      (show (pin k P).f n ≫ (π k P).f n = 0 from
        congrArg (fun f => f.f n) (P.cokernelCoforkSingularChainComplex (coef k)).condition)) := by
  let F := HomologicalComplex.eval (ModuleCat.{0} k) (ComplexShape.down ℕ) n
  exact (CokernelCofork.isColimitMapCoconeEquiv
    (P.cokernelCoforkSingularChainComplex (coef k)) F)
    (isColimitOfPreserves F (P.isColimitCokernelCoforkSingularChainComplex (coef k)))

def relativeCap24 (a : (P.singularChainComplex (coef k)).X 2 ⟶ coef k) :
    (P.singularChainComplex (coef k)).X 4 ⟶ (C k (pp P).right).X 2 :=
  (evalCokernel k P 4).desc (CokernelCofork.ofπ
    (frontCap24 k (pp P).right ((π k P).f 2 ≫ a)) (cap_annihilates_subspace k P a))

private theorem relativeCap24_proj (a : (P.singularChainComplex (coef k)).X 2 ⟶ coef k) :
    (π k P).f 4 ≫ relativeCap24 k P a = frontCap24 k (pp P).right ((π k P).f 2 ≫ a) :=
  (evalCokernel k P 4).fac _ WalkingParallelPair.one

theorem relativeCap24_natural {Q : TopPair.{0}} (f : P ⟶ Q)
    (a : (Q.singularChainComplex (coef k)).X 2 ⟶ coef k) :
    relativeCap24 k P ((TopPair.singularChainComplexMap f (coef k)).f 2 ≫ a) ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) (coef k)).f 2 =
    (TopPair.singularChainComplexMap f (coef k)).f 4 ≫ relativeCap24 k Q a := by
  have E : Epi ((π k P).f 4) := ⟨fun _ _ h => Cofork.IsColimit.hom_ext (evalCokernel k P 4) h⟩
  apply (cancel_epi ((π k P).f 4)).mp
  let F := SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) (coef k)
  let M := TopPair.singularChainComplexMap f (coef k)
  have n (j : ℕ) : F.f j ≫ (π k Q).f j = (π k P).f j ≫ M.f j :=
    congrArg (fun h => h.f j) (TopPair.singularChainComplexπ_pair_naturality f (coef k))
  change (π k P).f 4 ≫ relativeCap24 k P (M.f 2 ≫ a) ≫ F.f 2 =
    (π k P).f 4 ≫ M.f 4 ≫ relativeCap24 k Q a
  have hc :
      (π k P).f 2 ≫ (M.f 2 ≫ a) = F.f 2 ≫ ((π k Q).f 2 ≫ a) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun g => g ≫ a) (n 2).symm).trans (Category.assoc _ _ _))
  calc
    _ = frontCap24 k (pp P).right ((π k P).f 2 ≫ (M.f 2 ≫ a)) ≫ F.f 2 :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun g => g ≫ F.f 2) (relativeCap24_proj k P (M.f 2 ≫ a)))
    _ = frontCap24 k (pp P).right (F.f 2 ≫ ((π k Q).f 2 ≫ a)) ≫ F.f 2 :=
      congrArg (fun g => frontCap24 k (pp P).right g ≫ F.f 2) hc
    _ = F.f 4 ≫ frontCap24 k (pp Q).right ((π k Q).f 2 ≫ a) :=
      frontCap24_natural k (TopCat.toSSet.map (TopPair.Hom.fst f)) ((π k Q).f 2 ≫ a)
    _ = F.f 4 ≫ (π k Q).f 4 ≫ relativeCap24 k Q a :=
      congrArg (fun g => F.f 4 ≫ g) (relativeCap24_proj k Q a).symm
    _ = (π k P).f 4 ≫ M.f 4 ≫ relativeCap24 k Q a :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun g => g ≫ relativeCap24 k Q a) (n 4)).trans (Category.assoc _ _ _))
end Native

open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031044Record GP031045V2 GP031050 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
private abbrev WX := originalWPair x d
private abbrev CX := originalXCapsPair x d G
private abbrev jmap (K : CT01Data x d G) := (actualCT05Data x d G K).relativeExcision

theorem original_CT06_relative_cap24_naturality (K : CT01Data x d G)
    (a : ((CX x d G).singularChainComplex (coef ℚ)).X 2 ⟶ coef ℚ) :
    relativeCap24 ℚ (WX x d) ((TopPair.singularChainComplexMap (jmap x d G K) (coef ℚ)).f 2 ≫ a) ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (jmap x d G K))) (coef ℚ)).f 2 =
    (TopPair.singularChainComplexMap (jmap x d G K) (coef ℚ)).f 4 ≫ relativeCap24 ℚ (CX x d G) a :=
  relativeCap24_natural ℚ (WX x d) (jmap x d G K) a

universe u
theorem original_CT06_Raw_signed_cap24_slot (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (a : ((CX x d S.completion).singularChainComplex (coef ℚ)).X 2 ⟶ coef ℚ)
    (zW : ((WX x d).singularChainComplex (coef ℚ)).X 4)
    (zX : ((CX x d S.completion).singularChainComplex (coef ℚ)).X 4)
    (h_top : let K := actual_CT01Data x d S.completion
      ((TopPair.singularChainComplexMap (jmap x d S.completion K) (coef ℚ)).f 4).hom zW = zX) :
    let K := actual_CT01Data x d S.completion
    let m := TopPair.singularChainComplexMap (jmap x d S.completion K) (coef ℚ)
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (jmap x d S.completion K))) (coef ℚ)).f 2).hom
      ((relativeCap24 ℚ (WX x d) (m.f 2 ≫ a)).hom zW) = (relativeCap24 ℚ (CX x d S.completion) a).hom zX := by
  dsimp only
  have e := ConcreteCategory.congr_hom
    (original_CT06_relative_cap24_naturality x d S.completion (actual_CT01Data x d S.completion) a) zW
  change _ = (relativeCap24 ℚ (CX x d S.completion) a).hom
    (((TopPair.singularChainComplexMap (jmap x d S.completion (actual_CT01Data x d S.completion)) (coef ℚ)).f 4).hom zW) at e
  rw [h_top] at e
  exact e

#print axioms original_CT06_relative_cap24_naturality
#print axioms original_CT06_Raw_signed_cap24_slot
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalFrontCap24
