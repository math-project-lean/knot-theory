import CT06RelativeCap24Representatives
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology Opposite
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06NativeCapHomology
open DifferentialGeometry.Topology
open CT06OriginalFrontCap24 CT06RelativeCap24Cycle CT06RelativeCap24Representatives CT05Packet
open CT05ActualSmallCochainInverse

variable (k : Type) [CommRing k]
abbrev Chains := ChainComplex (ModuleCat.{0} k) ℕ
abbrev Cochains := CochainComplex (ModuleCat.{0} k) ℕ
def nativeCochains : (Chains k)ᵒᵖ ⥤ Cochains k :=
  (HomologicalComplex.opFunctor (ModuleCat k) (ComplexShape.down ℕ)) ⋙
    ((linearYoneda k (ModuleCat.{0} k)).obj (coef k)).mapHomologicalComplex (ComplexShape.up ℕ)

theorem nativeCochains_integer : nativeCochains ℤ = IntegralCochainsOf := rfl

variable (P : TopPair.{0})
abbrev SCco := ((nativeCochains k).obj (op (rel k P))).sc 2
abbrev SCtop := (rel k P).sc 4
abbrev SCabs := (abs k P).sc 2
abbrev Hco := (SCco k P).homology
abbrev Htop := (SCtop k P).homology
abbrev Habs := (SCabs k P).homology
abbrev CoRep := LinearMap.ker (SCco k P).g.hom
abbrev TopRep := LinearMap.ker (SCtop k P).g.hom
abbrev AbsRep := LinearMap.ker (SCabs k P).g.hom

abbrev cochainRep (a : CoRep k P) : (rel k P).X 2 ⟶ coef k := a.val
abbrev topRep (z : TopRep k P) : (rel k P).X 4 := z.val
private abbrev PC := (nativeCochains k).obj (op (rel k P))
private theorem upNext : (ComplexShape.up ℕ).next 2 = 3 :=
  (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 2 3 from rfl)
private theorem upPrev : (ComplexShape.up ℕ).prev 2 = 1 :=
  (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl)
private theorem downNext4 : (ComplexShape.down ℕ).next 4 = 3 :=
  (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 4 3 from rfl)
private theorem downPrev4 : (ComplexShape.down ℕ).prev 4 = 5 :=
  (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 5 4 from rfl)
private theorem downNext2 : (ComplexShape.down ℕ).next 2 = 1 :=
  (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)
private theorem downPrev2 : (ComplexShape.down ℕ).prev 2 = 3 :=
  (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl)

theorem cochainRep_closed (a : CoRep k P) : (rel k P).d 3 2 ≫ cochainRep k P a = 0 := by
  have h := LinearMap.mem_ker.mp a.property
  change ((PC k P).d 2 ((ComplexShape.up ℕ).next 2)).hom a.val = 0 at h
  rw [upNext] at h
  exact h

theorem topRep_closed (z : TopRep k P) : ((rel k P).d 4 3).hom (topRep k P z) = 0 := by
  have h := LinearMap.mem_ker.mp z.property
  change ((rel k P).d 4 ((ComplexShape.down ℕ).next 4)).hom z.val = 0 at h
  rw [downNext4] at h
  exact h

def capRep (a : CoRep k P) (z : TopRep k P) : AbsRep k P :=
  ⟨(relativeCap24 k P (cochainRep k P a)).hom (topRep k P z), by
    apply LinearMap.mem_ker.mpr
    change ((abs k P).d 2 ((ComplexShape.down ℕ).next 2)).hom _ = 0
    rw [downNext2]
    exact relativeCap24_cycle k P (cochainRep k P a) (topRep k P z)
      (cochainRep_closed k P a) (topRep_closed k P z)⟩

private theorem transport_d {c : ComplexShape ℕ} (M : HomologicalComplex (ModuleCat.{0} k) c)
    {i j h : ℕ} (e : i = j) (p : M.X i) :
    (M.d i h).hom p = (M.d j h).hom (cast (congrArg (fun n => (M.X n : Type)) e) p) := by
  subst j
  rfl

theorem capRep_class_eq (a a' : CoRep k P) (z z' : TopRep k P)
    (ha : moduleHomologyClass (SCco k P) a' = moduleHomologyClass (SCco k P) a)
    (hz : moduleHomologyClass (SCtop k P) z' = moduleHomologyClass (SCtop k P) z) :
    moduleHomologyClass (SCabs k P) (capRep k P a' z') =
      moduleHomologyClass (SCabs k P) (capRep k P a z) := by
  obtain ⟨b,hb⟩ := (moduleHomologyClass_eq_iff (SCco k P) a' a).1 ha
  obtain ⟨w,hw⟩ := (moduleHomologyClass_eq_iff (SCtop k P) z' z).1 hz
  let b1 : (PC k P).X 1 :=
    cast (congrArg (fun j => ((PC k P).X j : Type)) upPrev) b
  let w5 : (rel k P).X 5 :=
    cast (congrArg (fun j => ((rel k P).X j : Type)) downPrev4) w
  have hb' : (rel k P).d 2 1 ≫ (b1 : (rel k P).X 1 ⟶ coef k) =
      cochainRep k P a' - cochainRep k P a :=
    (transport_d k (PC k P) upPrev b).symm.trans hb
  have hw' : ((rel k P).d 5 4).hom w5 = topRep k P z' - topRep k P z :=
    (transport_d k (rel k P) downPrev4 w).symm.trans hw
  have hc : cochainRep k P a' = cochainRep k P a + (rel k P).d 2 1 ≫ b1 := by
    rw [hb']
    abel
  have h := relative_cap24_representative_witness k P
    (cochainRep k P a) (cochainRep k P a') (topRep k P z) (topRep k P z') w5 b1
    (cochainRep_closed k P a) (topRep_closed k P z') hw'.symm hc
  obtain ⟨v,hv⟩ := show ∃ v : (abs k P).X 3, ((abs k P).d 3 2).hom v =
      (capRep k P a' z').val - (capRep k P a z).val from ⟨_,h.symm⟩
  let v0 : (SCabs k P).X₁ :=
    cast (congrArg (fun j => ((abs k P).X j : Type)) downPrev2.symm) v
  apply (moduleHomologyClass_eq_iff (SCabs k P) _ _).2
  refine ⟨v0,?_⟩
  exact (transport_d k (abs k P) downPrev2.symm v).symm.trans hv

/-- Cap on the literal native relative H² and H₄, with absolute H₂ output. -/
def capOnHomology (a : Hco k P) (z : Htop k P) : Habs k P :=
  let A := Classical.choose (moduleHomologyClass_surjective (SCco k P) a)
  let V := Classical.choose (moduleHomologyClass_surjective (SCtop k P) z)
  moduleHomologyClass (SCabs k P) (capRep k P A V)

theorem capOnHomology_ofReps (a : CoRep k P) (z : TopRep k P) :
    capOnHomology k P (moduleHomologyClass (SCco k P) a) (moduleHomologyClass (SCtop k P) z) =
      moduleHomologyClass (SCabs k P) (capRep k P a z) := by
  unfold capOnHomology
  exact capRep_class_eq k P _ _ _ _ (Classical.choose_spec (moduleHomologyClass_surjective (SCco k P) _))
    (Classical.choose_spec (moduleHomologyClass_surjective (SCtop k P) _))

open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031044Record GP031045V2 GP031050 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology
universe u
def actual_CT06_Raw_cap24_interfaces (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) :=
  (capOnHomology k (originalWPair x d), capOnHomology k (originalXCapsPair x d S.completion))

#print axioms capOnHomology_ofReps
#print axioms actual_CT06_Raw_cap24_interfaces
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06NativeCapHomology
