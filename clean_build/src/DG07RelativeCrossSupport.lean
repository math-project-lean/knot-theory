import DG07ActualClassConsumer
import DG07SupportSmallComparison

/-! The actual external cup of the retained PD inverse classes descends
through the SUM of the two complementary small-simplex species. The
ordinary product-support class is obtained only after the genuine small
chain comparison, never by a false assertion about a crossing simplex. -/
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
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap SC20Actual SC22 SC24
open AD02Reentry1015 AD03Reentry1023 P009Applications

def ordinaryProductProjection (Y : TopCat.{0}) (right : Bool) :
    TopCat.of (Y × Y) ⟶ Y :=
  if right then TopCat.ofHom ⟨Prod.snd,continuous_snd⟩
  else TopCat.ofHom ⟨Prod.fst,continuous_fst⟩

def ordinaryProductSimplices (Y : TopCat.{0}) :
    TopCat.toSSet.obj (TopCat.of (Y × Y)) ⟶ productSSet (TopCat.toSSet.obj Y) where
  app m := TypeCat.ofHom (fun s =>
    ((TopCat.toSSet.map (ordinaryProductProjection Y false)).app m s,
      (TopCat.toSSet.map (ordinaryProductProjection Y true)).app m s))
  naturality _ _ f := by
    ext s
    apply Prod.ext
    · exact ConcreteCategory.congr_hom
        ((TopCat.toSSet.map (ordinaryProductProjection Y false)).naturality f) s
    · exact ConcreteCategory.congr_hom
        ((TopCat.toSSet.map (ordinaryProductProjection Y true)).naturality f) s

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance dg07CrossSupportDoubleT2 : T2Space (doubleTop x d n hn) :=
  GC01.actualAuxiliaryDouble_hausdorff x d n hn

abbrev originalProductSpace : TopCat.{0} :=
  TopCat.of (doubleTop x d n hn × doubleTop x d n hn)

def originalCrossLeftComplement (A : OriginalH2 x d n hn) :
    Set (originalProductSpace x d n hn) :=
  Prod.fst ⁻¹' (originalPhysicalSupport x d n hn A).valᶜ

def originalCrossRightComplement (B : OriginalH2 x d n hn) :
    Set (originalProductSpace x d n hn) :=
  Prod.snd ⁻¹' (originalPhysicalSupport x d n hn B).valᶜ

theorem originalCrossLeftComplement_open (A : OriginalH2 x d n hn) :
    IsOpen (originalCrossLeftComplement x d n hn A) :=
  (originalPhysicalSupport x d n hn A).property.isClosed.isOpen_compl.preimage continuous_fst

theorem originalCrossRightComplement_open (B : OriginalH2 x d n hn) :
    IsOpen (originalCrossRightComplement x d n hn B) :=
  (originalPhysicalSupport x d n hn B).property.isClosed.isOpen_compl.preimage continuous_snd

theorem originalCrossComplement_union (A B : OriginalH2 x d n hn) :
    originalCrossLeftComplement x d n hn A ∪ originalCrossRightComplement x d n hn B =
      ((originalPhysicalSupport x d n hn A).val ×ˢ
        (originalPhysicalSupport x d n hn B).val)ᶜ := by
  ext p
  simp only [originalCrossLeftComplement,originalCrossRightComplement,mem_union,
    mem_preimage,mem_compl_iff,mem_prod]
  tauto

abbrev originalCrossSmallPair (A B : OriginalH2 x d n hn) : SSetPair :=
  unionSmallPair (originalCrossLeftComplement x d n hn A)
    (originalCrossRightComplement x d n hn B)

def originalProductCrossCup (A B : OriginalH2 x d n hn) :
    Cochain (TopCat.toSSet.obj (originalProductSpace x d n hn)) 4 :=
  cochainPullback (ordinaryProductSimplices (doubleTop x d n hn)) 4
    (originalClassCrossCup x d n hn A B)

theorem originalProductCrossCup_closed (A B : OriginalH2 x d n hn) :
    cochainD _ 4 (originalProductCrossCup x d n hn A B) = 0 :=
  cochainPullback_closed _ 4 _ (originalClassCrossCup_closed x d n hn A B)

theorem originalInverseValue_zero_of_image (A : OriginalH2 x d n hn)
    (s : (originalDoubleSSet x d n hn) _⦋2⦌)
    (hs : ∀ z, (doubleTop x d n hn).toSSetObjEquiv (Opposite.op ⦋2⦌) s z ∈
      (originalPhysicalSupport x d n hn A).valᶜ) :
    simplexValue _ 2 (originalInverseValue x d n hn A) s = 0 := by
  let O := (originalPhysicalSupport x d n hn A).valᶜ
  have hm : s ∈ (((⊤ : (originalDoubleSSet x d n hn).Subcomplex).preimage
      (subsetSingularInclusion O)).image (subsetSingularInclusion O)).obj (Opposite.op ⦋2⦌) := by
    rw [subset_boundary_species_eq]
    exact ⟨trivial,hs⟩
  rcases hm with ⟨t,_,ht⟩
  rw [← ht]
  exact originalInverseValue_outside_support x d n hn A t

theorem originalProductCrossCup_small_zero (A B : OriginalH2 x d n hn) :
    (SSet.chainComplexMap (originalCrossSmallPair x d n hn A B).hom rationalCoeff).f 4 ≫
      originalProductCrossCup x d n hn A B = 0 := by
  apply SC28ComplexPairing.cochain_ext_simplex
    (originalCrossSmallPair x d n hn A B).left 4
  rintro ⟨s,hs⟩
  change simplexValue _ 4
    (cochainPullback (originalCrossSmallPair x d n hn A B).hom 4
      (originalProductCrossCup x d n hn A B)) ⟨s,hs⟩ = 0
  rw [simplexValue_pullback]
  change simplexValue _ 4 (cochainPullback (ordinaryProductSimplices (doubleTop x d n hn)) 4
    (originalClassCrossCup x d n hn A B)) s = 0
  rw [simplexValue_pullback]
  change simplexValue _ 4 (actualCrossCup (originalDoubleSSet x d n hn) 2 2
    (originalInverseValue x d n hn A) (originalInverseValue x d n hn B))
    (((TopCat.toSSet.map (ordinaryProductProjection (doubleTop x d n hn) false)).app _ s),
      ((TopCat.toSSet.map (ordinaryProductProjection (doubleTop x d n hn) true)).app _ s)) = 0
  erw [actualCrossCup_simplex (originalDoubleSSet x d n hn) 2 2
    (originalInverseValue x d n hn A) (originalInverseValue x d n hn B) _ _]
  rcases hs with hs | hs
  · have hfirst : (TopCat.toSSet.map
        (ordinaryProductProjection (doubleTop x d n hn) false)).app _ s ∈
      (supported (⊤ : (originalDoubleSSet x d n hn).Subcomplex)
        (originalPhysicalSupport x d n hn A).valᶜ).obj (Opposite.op ⦋4⦌) :=
      ⟨trivial,hs.2⟩
    have hf := (front (supported (⊤ : (originalDoubleSSet x d n hn).Subcomplex)
      (originalPhysicalSupport x d n hn A).valᶜ).toSSet 2 2 ⟨_,hfirst⟩).property.2
    have hz : simplexValue (originalDoubleSSet x d n hn) 2
        (originalInverseValue x d n hn A)
        (front (originalDoubleSSet x d n hn) 2 2 ((TopCat.toSSet.map
          (ordinaryProductProjection (doubleTop x d n hn) false)).app _ s)) = 0 :=
      originalInverseValue_zero_of_image x d n hn A _ hf
    rw [hz,zero_mul]
  · have hsecond : (TopCat.toSSet.map
        (ordinaryProductProjection (doubleTop x d n hn) true)).app _ s ∈
      (supported (⊤ : (originalDoubleSSet x d n hn).Subcomplex)
        (originalPhysicalSupport x d n hn B).valᶜ).obj (Opposite.op ⦋4⦌) :=
      ⟨trivial,hs.2⟩
    have hb := (back (supported (⊤ : (originalDoubleSSet x d n hn).Subcomplex)
      (originalPhysicalSupport x d n hn B).valᶜ).toSSet 2 2 ⟨_,hsecond⟩).property.2
    have hz : simplexValue (originalDoubleSSet x d n hn) 2
        (originalInverseValue x d n hn B)
        (back (originalDoubleSSet x d n hn) 2 2 ((TopCat.toSSet.map
          (ordinaryProductProjection (doubleTop x d n hn) true)).app _ s)) = 0 :=
      originalInverseValue_zero_of_image x d n hn B _ hb
    rw [hz,mul_zero]

def originalRelativeCrossCup (A B : OriginalH2 x d n hn) :
    RelativeCochain (originalCrossSmallPair x d n hn A B) 4 :=
  relativeDesc _ 4 (originalProductCrossCup x d n hn A B)
    (originalProductCrossCup_small_zero x d n hn A B)

theorem originalRelativeCrossCup_forget (A B : OriginalH2 x d n hn) :
    relativeForget (originalCrossSmallPair x d n hn A B) 4
      (originalRelativeCrossCup x d n hn A B) = originalProductCrossCup x d n hn A B :=
  relativeDesc_forget _ _ _ _

theorem originalRelativeCrossCup_closed (A B : OriginalH2 x d n hn) :
    relativeCochainD (originalCrossSmallPair x d n hn A B) 4
      (originalRelativeCrossCup x d n hn A B) = 0 := by
  apply (cancel_epi (((originalCrossSmallPair x d n hn A B).chainComplexπ rationalCoeff).f 5)).mp
  rw [comp_zero]
  change relativeForget _ 5 (relativeCochainD _ 4
    (originalRelativeCrossCup x d n hn A B)) = 0
  rw [relativeForget_d,originalRelativeCrossCup_forget]
  exact originalProductCrossCup_closed x d n hn A B

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
