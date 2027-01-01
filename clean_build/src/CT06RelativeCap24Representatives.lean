import CT06RelativeCap24Cycle
import CT06CapAdjacentDifferentials
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive AlgebraicTopology Opposite
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06RelativeCap24Representatives
open CT06OriginalFrontCap24 CT06Cap24Differential CT06RelativeCap24Cycle CT06CapAdjacentDifferentials CT05Packet
variable (k : Type) [CommRing k]
variable (P : TopPair.{0})

private theorem capFaces_add (X : SSet.{0}) {r p q : ℕ} (F : ⦋p⦌ ⟶ ⦋r⦌) (B : ⦋q⦌ ⟶ ⦋r⦌)
    (a b : (C k X).X p ⟶ coef k) :
    capFaces k X F B (a+b) = capFaces k X F B a + capFaces k X F B b := by
  apply SSet.chainComplex_hom_ext
  intro u
  rw [capFaces_gen,comp_add,capFaces_gen,capFaces_gen,add_comp,comp_add]

private theorem relativeFaces_add {r p q : ℕ} (F : ⦋p⦌ ⟶ ⦋r⦌) (B : ⦋q⦌ ⟶ ⦋r⦌)
    (a b : (rel k P).X p ⟶ coef k) :
    relativeFaces k P F B (a+b) = relativeFaces k P F B a + relativeFaces k P F B b := by
  apply (cancel_epi ((proj k P).f r)).mp
  rw [comp_add,relativeFaces_proj,relativeFaces_proj,relativeFaces_proj,comp_add,capFaces_add]

private theorem cap24_add (a b : (rel k P).X 2 ⟶ coef k) :
    relativeCap24 k P (a+b) = relativeCap24 k P a + relativeCap24 k P b := by
  simp only [nativeCap24_eq,relativeFaces_add]

private theorem relative25_boundary (a : (rel k P).X 2 ⟶ coef k) :
    relativeFaces k P F25 B25 a ≫ (abs k P).d 3 2 =
      (rel k P).d 5 4 ≫ relativeCap24 k P a -
        relativeFaces k P F35 B35 ((rel k P).d 3 2 ≫ a) := by
  apply (cancel_epi ((proj k P).f 5)).mp
  rw [nativeCap24_eq,← Category.assoc,relativeFaces_proj,cap25_boundary_actual,comp_sub]
  have h4 := (proj k P).comm 5 4
  have h3 := (proj k P).comm 3 2
  change (proj k P).f 5 ≫ (rel k P).d 5 4 =
    (abs k P).d 5 4 ≫ (proj k P).f 4 at h4
  change (proj k P).f 3 ≫ (rel k P).d 3 2 =
    (abs k P).d 3 2 ≫ (proj k P).f 2 at h3
  rw [← Category.assoc (f := (proj k P).f 5), h4, Category.assoc, relativeFaces_proj,
    relativeFaces_proj, ← Category.assoc ((abs k P).d 3 2), ← h3, Category.assoc]

private theorem relative14_boundary (a : (rel k P).X 1 ⟶ coef k) :
    relativeFaces k P F14 B14 a ≫ (abs k P).d 3 2 =
      -((rel k P).d 4 3 ≫ relativeFaces k P F13 B13 a) +
        relativeCap24 k P ((rel k P).d 2 1 ≫ a) := by
  apply (cancel_epi ((proj k P).f 4)).mp
  rw [nativeCap24_eq,← Category.assoc,relativeFaces_proj,cap14_boundary_actual,comp_add,comp_neg]
  have h4 := (proj k P).comm 4 3
  have h2 := (proj k P).comm 2 1
  change (proj k P).f 4 ≫ (rel k P).d 4 3 =
    (abs k P).d 4 3 ≫ (proj k P).f 3 at h4
  change (proj k P).f 2 ≫ (rel k P).d 2 1 =
    (abs k P).d 2 1 ≫ (proj k P).f 1 at h2
  rw [← Category.assoc (f := (proj k P).f 4), h4, Category.assoc, relativeFaces_proj,
    relativeFaces_proj, ← Category.assoc ((abs k P).d 2 1), ← h2, Category.assoc]

theorem top_rep_change (a : (rel k P).X 2 ⟶ coef k)
    (z z' : (rel k P).X 4) (w : (rel k P).X 5)
    (ha : (rel k P).d 3 2 ≫ a = 0)
    (hh : z'-z = ((rel k P).d 5 4).hom w) :
    (relativeCap24 k P a).hom z' - (relativeCap24 k P a).hom z =
      ((abs k P).d 3 2).hom ((relativeFaces k P F25 B25 a).hom w) := by
  have h := ConcreteCategory.congr_hom (relative25_boundary k P a) w
  rw [ha,relativeFaces_zero,sub_zero] at h
  change _ = (relativeCap24 k P a).hom (((rel k P).d 5 4).hom w) at h
  rw [← map_sub,hh]
  exact h.symm

theorem cochain_rep_change (a a' : (rel k P).X 2 ⟶ coef k)
    (b : (rel k P).X 1 ⟶ coef k) (z : (rel k P).X 4)
    (hz : ((rel k P).d 4 3).hom z = 0)
    (hh : a' = a + (rel k P).d 2 1 ≫ b) :
    (relativeCap24 k P a').hom z - (relativeCap24 k P a).hom z =
      ((abs k P).d 3 2).hom ((relativeFaces k P F14 B14 b).hom z) := by
  have h := ConcreteCategory.congr_hom (relative14_boundary k P b) z
  change _ = -(relativeFaces k P F13 B13 b).hom (((rel k P).d 4 3).hom z) +
    (relativeCap24 k P ((rel k P).d 2 1 ≫ b)).hom z at h
  rw [hz,map_zero,neg_zero,zero_add] at h
  rw [hh,cap24_add]
  change (relativeCap24 k P a).hom z + (relativeCap24 k P ((rel k P).d 2 1 ≫ b)).hom z -
    (relativeCap24 k P a).hom z = _
  rw [add_sub_cancel_left]
  exact h.symm

def Native24RepresentativeProperty : Prop :=
  ∀ (a a' : (rel k P).X 2 ⟶ coef k) (z z' : (rel k P).X 4)
    (w : (rel k P).X 5) (b : (rel k P).X 1 ⟶ coef k),
    (rel k P).d 3 2 ≫ a = 0 →
    ((rel k P).d 4 3).hom z' = 0 →
    z'-z = ((rel k P).d 5 4).hom w →
    a' = a + (rel k P).d 2 1 ≫ b →
    (relativeCap24 k P a').hom z' - (relativeCap24 k P a).hom z =
      ((abs k P).d 3 2).hom
        ((relativeFaces k P F14 B14 b).hom z' + (relativeFaces k P F25 B25 a).hom w)

theorem relative_cap24_representative_witness : Native24RepresentativeProperty k P := by
  intro a a' z z' w b ha hz htop hco
  calc
    _ = ((relativeCap24 k P a').hom z' - (relativeCap24 k P a).hom z') +
        ((relativeCap24 k P a).hom z' - (relativeCap24 k P a).hom z) := by abel
    _ = _ := by
      rw [cochain_rep_change k P a a' b z' hz hco,top_rep_change k P a z z' w ha htop,map_add]

open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031044Record GP031045V2 GP031050 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology
universe u
theorem actual_CT06_Raw_cap24_representative_independence
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) :
    Native24RepresentativeProperty k (originalWPair x d) ∧
      Native24RepresentativeProperty k (originalXCapsPair x d S.completion) :=
  ⟨relative_cap24_representative_witness _ _,relative_cap24_representative_witness _ _⟩

#print axioms relative_cap24_representative_witness
#print axioms actual_CT06_Raw_cap24_representative_independence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06RelativeCap24Representatives
