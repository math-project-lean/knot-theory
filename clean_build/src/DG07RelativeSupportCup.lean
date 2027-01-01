import DG07SupportCochainLift
import SC24FiniteCupLeibniz

/-! Genuine relative cup support on the intersection of two supports.
The ordinary support representative is derived by the two-open-set
small-chain theorem and retains the actual cup up to an explicit boundary. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open SC20Actual SC22 SC24 AD02Reentry1015 AD03Reentry1023 P009Applications

variable {Y : Type} [TopologicalSpace Y]

theorem relativeValue_zero_of_image (U : Set Y) (p : ℕ)
    (a : RelativeCochain (ordinarySubsetPair U) p)
    (s : (Singular (Y:=Y)) _⦋p⦌)
    (hs : ∀ z, (TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋p⦌) s z ∈ U) :
    simplexValue _ p (relativeForget (ordinarySubsetPair U) p a) s = 0 := by
  have hm : s ∈ (((⊤ : (Singular (Y:=Y)).Subcomplex).preimage
      (subsetSingularInclusion U)).image (subsetSingularInclusion U)).obj (Opposite.op ⦋p⦌) := by
    rw [subset_boundary_species_eq]
    exact ⟨trivial,hs⟩
  rcases hm with ⟨t,_,ht⟩
  rw [← ht]
  exact relativeValue_boundary_zero (ordinarySubsetPair U) p a t

theorem relativeSupportCup_small_zero (U V : Set Y) (p q : ℕ)
    (a : RelativeCochain (ordinarySubsetPair U) p)
    (b : RelativeCochain (ordinarySubsetPair V) q) :
    (SSet.chainComplexMap (unionSmallPair U V).hom rationalCoeff).f (p+q) ≫
      awCup (Singular (Y:=Y)) p q (relativeForget (ordinarySubsetPair U) p a)
        (relativeForget (ordinarySubsetPair V) q b) = 0 := by
  apply cochainOfValues_boundary_zero
  rintro ⟨s,hs⟩
  rcases hs with hs | hs
  · have hf := (front (supported (⊤ : (Singular (Y:=Y)).Subcomplex) U).toSSet
      p q ⟨s,hs⟩).property.2
    exact (congrArg (fun z => z * simplexValue _ q
      (relativeForget (ordinarySubsetPair V) q b) (back (Singular (Y:=Y)) p q s))
        (relativeValue_zero_of_image U p a _ hf)).trans (zero_mul _)
  · have hb := (back (supported (⊤ : (Singular (Y:=Y)).Subcomplex) V).toSSet
      p q ⟨s,hs⟩).property.2
    exact (congrArg (fun z => simplexValue _ p
      (relativeForget (ordinarySubsetPair U) p a) (front (Singular (Y:=Y)) p q s) * z)
        (relativeValue_zero_of_image V q b _ hb)).trans (mul_zero _)

def relativeSupportCup (U V : Set Y) (p q : ℕ)
    (a : RelativeCochain (ordinarySubsetPair U) p)
    (b : RelativeCochain (ordinarySubsetPair V) q) :
    RelativeCochain (unionSmallPair U V) (p+q) :=
  relativeDesc _ (p+q)
    (awCup (Singular (Y:=Y)) p q (relativeForget (ordinarySubsetPair U) p a)
      (relativeForget (ordinarySubsetPair V) q b))
    (relativeSupportCup_small_zero U V p q a b)

theorem relativeSupportCup_forget (U V : Set Y) (p q : ℕ)
    (a : RelativeCochain (ordinarySubsetPair U) p)
    (b : RelativeCochain (ordinarySubsetPair V) q) :
    relativeForget (unionSmallPair U V) (p+q) (relativeSupportCup U V p q a b) =
      awCup (Singular (Y:=Y)) p q (relativeForget (ordinarySubsetPair U) p a)
        (relativeForget (ordinarySubsetPair V) q b) :=
  relativeDesc_forget _ _ _ _

theorem relativeSupportCup_closed (U V : Set Y) (p q : Fin 5)
    (a : RelativeCochain (ordinarySubsetPair U) p.val)
    (b : RelativeCochain (ordinarySubsetPair V) q.val)
    (ha : relativeCochainD (ordinarySubsetPair U) p.val a = 0)
    (hb : relativeCochainD (ordinarySubsetPair V) q.val b = 0) :
    relativeCochainD (unionSmallPair U V) (p.val+q.val)
      (relativeSupportCup U V p.val q.val a b) = 0 := by
  apply (cancel_epi (((unionSmallPair U V).chainComplexπ rationalCoeff).f (p.val+q.val+1))).mp
  rw [comp_zero]
  change relativeForget _ (p.val+q.val+1) (relativeCochainD _ (p.val+q.val)
    (relativeSupportCup U V p.val q.val a b)) = 0
  rw [relativeForget_d,relativeSupportCup_forget]
  apply finiteCup_closed (Singular (Y:=Y)) p q
  · exact (relativeForget_d (ordinarySubsetPair U) p.val a).symm.trans
      ((congrArg (relativeForget (ordinarySubsetPair U) (p.val+1)) ha).trans (comp_zero))
  · exact (relativeForget_d (ordinarySubsetPair V) q.val b).symm.trans
      ((congrArg (relativeForget (ordinarySubsetPair V) (q.val+1)) hb).trans (comp_zero))

def ordinaryRelativeCup44 (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (a : RelativeCochain (ordinarySubsetPair U) 4)
    (b : RelativeCochain (ordinarySubsetPair V) 4)
    (ha : relativeCochainD (ordinarySubsetPair U) 4 a = 0)
    (hb : relativeCochainD (ordinarySubsetPair V) 4 b = 0) :
    OrdinarySupportLift U V 7 (relativeSupportCup U V 4 4 a b) :=
  ordinarySupportLift U V hU hV 7 (relativeSupportCup U V 4 4 a b)
    (relativeSupportCup_closed U V (4 : Fin 5) (4 : Fin 5) a b ha hb)

theorem ordinaryRelativeCup44_forget_coboundary (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V)
    (a : RelativeCochain (ordinarySubsetPair U) 4)
    (b : RelativeCochain (ordinarySubsetPair V) 4)
    (ha : relativeCochainD (ordinarySubsetPair U) 4 a = 0)
    (hb : relativeCochainD (ordinarySubsetPair V) 4 b = 0) :
    @Sub.sub (Cochain (Singular (Y:=Y)) 8) inferInstance
      (awCup (Singular (Y:=Y)) 4 4 (relativeForget (ordinarySubsetPair U) 4 a)
        (relativeForget (ordinarySubsetPair V) 4 b))
      (relativeForget (ordinaryUnionPair U V) 8 (ordinaryRelativeCup44 U V hU hV a b ha hb).cochain) =
        cochainD (Singular (Y:=Y)) 7 (relativeForget (unionSmallPair U V) 7
          (ordinaryRelativeCup44 U V hU hV a b ha hb).primitive) := by
  exact (congrArg (fun t : Cochain (Singular (Y:=Y)) 8 =>
      @Sub.sub (Cochain (Singular (Y:=Y)) 8) inferInstance t
        (relativeForget (ordinaryUnionPair U V) 8
          (ordinaryRelativeCup44 U V hU hV a b ha hb).cochain))
    (relativeSupportCup_forget U V 4 4 a b)).symm.trans
      (ordinaryRelativeCup44 U V hU hV a b ha hb).forget_coboundary

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
