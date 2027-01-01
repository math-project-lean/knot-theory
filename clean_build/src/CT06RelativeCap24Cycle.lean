import CT06Cap24Differential
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive AlgebraicTopology Opposite
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06RelativeCap24Cycle
open CT06OriginalFrontCap24 CT06Cap24Differential CT05Packet

variable (k : Type) [CommRing k]
private theorem face_nat {X Y : SSet.{0}} (f : X ⟶ Y) {r p : ℕ}
    (m : ⦋p⦌ ⟶ ⦋r⦌) (u : X.obj (op ⦋r⦌)) :
    f.app _ (X.map m.op u) = Y.map m.op (f.app _ u) :=
  ConcreteCategory.congr_hom (f.naturality m.op) u

theorem capFaces_natural {X Y : SSet.{0}} (f : X ⟶ Y)
    {r p q : ℕ} (F : ⦋p⦌ ⟶ ⦋r⦌) (B : ⦋q⦌ ⟶ ⦋r⦌)
    (a : (C k Y).X p ⟶ coef k) :
    capFaces k X F B ((SSet.chainComplexMap f (coef k)).f p ≫ a) ≫
      (SSet.chainComplexMap f (coef k)).f q =
    (SSet.chainComplexMap f (coef k)).f r ≫ capFaces k Y F B a := by
  apply SSet.chainComplex_hom_ext
  intro u
  let m := SSet.chainComplexMap f (coef k)
  calc
    _ = X.ιChainComplex (X.map F.op u) ≫ (m.f p ≫ a) ≫
        X.ιChainComplex (X.map B.op u) ≫ m.f q := capFaces_gen_assoc _ _ _ _ _ _ _
    _ = (X.ιChainComplex (X.map F.op u) ≫ m.f p) ≫ a ≫
        (X.ιChainComplex (X.map B.op u) ≫ m.f q) := by simp only [Category.assoc]
    _ = Y.ιChainComplex (Y.map F.op (f.app _ u)) ≫ a ≫ Y.ιChainComplex (Y.map B.op (f.app _ u)) := by
      dsimp only [m]
      rw [SSet.ι_chainComplexMap_f,SSet.ι_chainComplexMap_f,face_nat,face_nat]
    _ = Y.ιChainComplex (f.app _ u) ≫ capFaces k Y F B a := by
      simpa only [Category.assoc] using (capFaces_gen k Y F B a (f.app _ u)).symm
    _ = _ := by rw [← Category.assoc,SSet.ι_chainComplexMap_f]

private theorem capFaces_zero (X : SSet.{0}) {r p q : ℕ} (F : ⦋p⦌ ⟶ ⦋r⦌) (B : ⦋q⦌ ⟶ ⦋r⦌) :
    capFaces k X F B 0 = 0 := by
  apply SSet.chainComplex_hom_ext
  intro u
  simp [capFaces_gen]

variable (P : TopPair.{0})
abbrev rel := P.singularChainComplex (coef k)
abbrev abs := C k (TopPair.toSSetPair.obj P).right
private abbrev left := (TopPair.toSSetPair.obj P).left
private abbrev right := (TopPair.toSSetPair.obj P).right
private abbrev incl := SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom (coef k)
abbrev proj := P.singularChainComplexπ (coef k)

private def cok (n : ℕ) :
    IsColimit (CokernelCofork.ofπ ((proj k P).f n)
      (show (incl k P).f n ≫ (proj k P).f n = 0 from
        congrArg (fun f => f.f n) (P.cokernelCoforkSingularChainComplex (coef k)).condition)) := by
  let F := HomologicalComplex.eval (ModuleCat.{0} k) (ComplexShape.down ℕ) n
  exact (CokernelCofork.isColimitMapCoconeEquiv (P.cokernelCoforkSingularChainComplex (coef k)) F)
    (isColimitOfPreserves F (P.isColimitCokernelCoforkSingularChainComplex (coef k)))

private theorem proj_epi (n : ℕ) : Epi ((proj k P).f n) :=
  ⟨fun _ _ h => Cofork.IsColimit.hom_ext (cok k P n) h⟩

private theorem rel_annihilate {r p q : ℕ} (F : ⦋p⦌ ⟶ ⦋r⦌) (B : ⦋q⦌ ⟶ ⦋r⦌)
    (a : (rel k P).X p ⟶ coef k) :
    (incl k P).f r ≫ capFaces k (right P) F B ((proj k P).f p ≫ a) = 0 := by
  have H : (incl k P).f p ≫ (proj k P).f p = 0 :=
    congrArg (fun f => f.f p) (P.cokernelCoforkSingularChainComplex (coef k)).condition
  have h := capFaces_natural k (TopPair.toSSetPair.obj P).hom F B ((proj k P).f p ≫ a)
  change capFaces k (left P) F B ((incl k P).f p ≫ (proj k P).f p ≫ a) ≫ (incl k P).f q =
    (incl k P).f r ≫ capFaces k (right P) F B ((proj k P).f p ≫ a) at h
  rw [← Category.assoc,H,zero_comp,capFaces_zero,zero_comp] at h
  exact h.symm

def relativeFaces {r p q : ℕ} (F : ⦋p⦌ ⟶ ⦋r⦌) (B : ⦋q⦌ ⟶ ⦋r⦌)
    (a : (rel k P).X p ⟶ coef k) : (rel k P).X r ⟶ (abs k P).X q :=
  (cok k P r).desc (CokernelCofork.ofπ _ (rel_annihilate k P F B a))

@[reassoc] theorem relativeFaces_proj {r p q : ℕ} (F : ⦋p⦌ ⟶ ⦋r⦌) (B : ⦋q⦌ ⟶ ⦋r⦌)
    (a : (rel k P).X p ⟶ coef k) :
    (proj k P).f r ≫ relativeFaces k P F B a =
      capFaces k (right P) F B ((proj k P).f p ≫ a) :=
  (cok k P r).fac _ WalkingParallelPair.one

theorem relativeFaces_zero {r p q : ℕ} (F : ⦋p⦌ ⟶ ⦋r⦌) (B : ⦋q⦌ ⟶ ⦋r⦌) :
    relativeFaces k P F B 0 = 0 := by
  have := proj_epi k P r
  apply (cancel_epi ((proj k P).f r)).mp
  rw [relativeFaces_proj,comp_zero,capFaces_zero,comp_zero]

theorem nativeCap24_eq (a : (rel k P).X 2 ⟶ coef k) :
    relativeCap24 k P a = relativeFaces k P front back a := by
  have := proj_epi k P 4
  apply (cancel_epi ((proj k P).f 4)).mp
  rw [relativeFaces_proj, ← frontCap24_composite]
  have z : (incl k P).f 4 ≫ frontCap24 k (right P) ((proj k P).f 2 ≫ a) = 0 := by
    rw [frontCap24_composite]
    exact rel_annihilate k P front back a
  exact (cok k P 4).fac (CokernelCofork.ofπ _ z) WalkingParallelPair.one

theorem relativeCap24_boundary (a : (rel k P).X 2 ⟶ coef k) :
    relativeCap24 k P a ≫ (abs k P).d 2 1 =
      (rel k P).d 4 3 ≫ relativeFaces k P F23 B23 a -
        relativeFaces k P F34 B34 ((rel k P).d 3 2 ≫ a) := by
  have := proj_epi k P 4
  apply (cancel_epi ((proj k P).f 4)).mp
  rw [nativeCap24_eq, ← Category.assoc, relativeFaces_proj, ← frontCap24_composite,
    frontCap24_boundary_actual, comp_sub]
  have h4 := (proj k P).comm 4 3
  have h3 := (proj k P).comm 3 2
  change (proj k P).f 4 ≫ (rel k P).d 4 3 =
    (abs k P).d 4 3 ≫ (proj k P).f 3 at h4
  change (proj k P).f 3 ≫ (rel k P).d 3 2 =
    (abs k P).d 3 2 ≫ (proj k P).f 2 at h3
  rw [← Category.assoc (f := (proj k P).f 4), h4, Category.assoc, relativeFaces_proj,
    relativeFaces_proj, ← Category.assoc ((abs k P).d 3 2), ← h3, Category.assoc]

theorem relativeCap24_cycle (a : (rel k P).X 2 ⟶ coef k)
    (z : (rel k P).X 4)
    (ha : (rel k P).d 3 2 ≫ a = 0) (hz : ((rel k P).d 4 3).hom z = 0) :
    ((abs k P).d 2 1).hom ((relativeCap24 k P a).hom z) = 0 := by
  have h := ConcreteCategory.congr_hom (relativeCap24_boundary k P a) z
  rw [ha, relativeFaces_zero, sub_zero] at h
  change _ = (relativeFaces k P F23 B23 a).hom (((rel k P).d 4 3).hom z) at h
  rw [hz,map_zero] at h
  exact h

open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031044Record GP031045V2 GP031050 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology
universe u
theorem original_CT06_Raw_cap24_cycle (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (a : (rel k (originalXCapsPair x d S.completion)).X 2 ⟶ coef k)
    (z : (rel k (originalXCapsPair x d S.completion)).X 4)
    (ha : (rel k (originalXCapsPair x d S.completion)).d 3 2 ≫ a = 0)
    (hz : ((rel k (originalXCapsPair x d S.completion)).d 4 3).hom z = 0) :
    ((abs k (originalXCapsPair x d S.completion)).d 2 1).hom
      ((relativeCap24 k (originalXCapsPair x d S.completion) a).hom z) = 0 :=
  relativeCap24_cycle _ _ a z ha hz

#print axioms relativeCap24_boundary
#print axioms original_CT06_Raw_cap24_cycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06RelativeCap24Cycle
