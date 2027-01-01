import P040DG11IndependentSurfaceProduct

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
open Set CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW PD03Reentry1024

theorem relative_enlarge_closed (X : TopCat.{0}) (A B : Set X) (h : A ⊆ B) (n : ℕ)
    (c : (awQChains X).X (n+1))
    (hc : (((qSubsetPair A).chainComplex coeff).d (n+1) n).hom (((qSubsetπ A).f (n+1)).hom c) = 0) :
    (((qSubsetPair B).chainComplex coeff).d (n+1) n).hom (((qSubsetπ B).f (n+1)).hom c) = 0 := by
  have hz := relative_push_closed A B (𝟙 X) h n c hc
  simpa [originalChainPush] using hz

theorem quotientCycleClass_enlarge (X : TopCat.{0}) (A B : Set X) (h : A ⊆ B) (n : ℕ)
    (c : (awQChains X).X (n+1))
    (hc : (((qSubsetPair A).chainComplex coeff).d (n+1) n).hom (((qSubsetπ A).f (n+1)).hom c) = 0) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) h) coeff (n+1)).hom
      (quotientCycleClass X A n c hc) =
      quotientCycleClass X B n c (relative_enlarge_closed X A B h n c hc) := by
  have hz := quotientCycleClass_push A B (𝟙 X) h n c hc
  simpa [originalChainPush] using hz

/-- The actual proper source-product boundary, with its two ordered
boundary faces retained. -/
def relativeProductBoundary (X Y : TopCat.{0}) (A : Set X) (B : Set Y) : Set (actualProduct X Y) :=
  {z | z.1 ∈ A} ∪ {z | z.2 ∈ B}

theorem relativeShuffle_closed22 (X Y : TopCat.{0}) (A : Set X) (B : Set Y)
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : (((qSubsetPair A).chainComplex coeff).d 2 1).hom (((qSubsetπ A).f 2).hom c) = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 2 1).hom (((qSubsetπ B).f 2).hom d) = 0) :
    (((qSubsetPair (relativeProductBoundary X Y A B)).chainComplex coeff).d 4 3).hom
      (((qSubsetπ (relativeProductBoundary X Y A B)).f 4).hom
        (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d))) = 0 := by
  apply full_closed_of_small (actualProduct X Y) {z | z.1 ∈ A} {z | z.2 ∈ B}
    (relativeProductBoundary X Y A B) (fun _ h => h) 3
  have h := shuffle_small_cycle_22 X Y (actualProduct X Y) A B {z | z.1 ∈ A} {z | z.2 ∈ B}
    (𝟙 _) (fun a _ => a.property) (fun _ b => b.property) c d hc hd
  simpa [originalChainPush] using h

def relativeShuffleClass22 (X Y : TopCat.{0}) (A : Set X) (B : Set Y)
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : (((qSubsetPair A).chainComplex coeff).d 2 1).hom (((qSubsetπ A).f 2).hom c) = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 2 1).hom (((qSubsetπ B).f 2).hom d) = 0) :
    ((qSubsetPair (relativeProductBoundary X Y A B)).chainComplex coeff).homology 4 :=
  quotientCycleClass (actualProduct X Y) (relativeProductBoundary X Y A B) 3
    (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d)) (relativeShuffle_closed22 X Y A B c d hc hd)

theorem subset_point_complement {X : Type} (A : Set X) (p : X) (hp : p ∉ A) : A ⊆ ({p}ᶜ) := by
  intro a ha heq
  exact hp (mem_singleton_iff.mp heq ▸ ha)

theorem relativeProductBoundary_avoids_point (X Y : TopCat.{0}) (A : Set X) (B : Set Y)
    (p : X) (q : Y) (hp : p ∉ A) (hq : q ∉ B) :
    relativeProductBoundary X Y A B ⊆ ({(p,q)}ᶜ) := by
  apply subset_point_complement
  rintro (ha|hb)
  · exact hp ha
  · exact hq hb

/-- Restriction of the literal relative product is the literal product of
the two point restrictions, through the actual quotient maps. -/
theorem relativeShuffleClass22_point (X Y : TopCat.{0}) (A : Set X) (B : Set Y)
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : (((qSubsetPair A).chainComplex coeff).d 2 1).hom (((qSubsetπ A).f 2).hom c) = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 2 1).hom (((qSubsetπ B).f 2).hom d) = 0)
    (p : X) (q : Y) (hp : p ∉ A) (hq : q ∉ B) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (actualProduct X Y))
      (relativeProductBoundary_avoids_point X Y A B p q hp hq)) coeff 4).hom
      (relativeShuffleClass22 X Y A B c d hc hd) =
    pointShuffleClass22 X Y p q c d
      (relative_enlarge_closed X A ({p}ᶜ) (subset_point_complement A p hp) 1 c hc)
      (relative_enlarge_closed Y B ({q}ᶜ) (subset_point_complement B q hq) 1 d hd) :=
  quotientCycleClass_enlarge (actualProduct X Y) (relativeProductBoundary X Y A B) ({(p,q)}ᶜ)
    (relativeProductBoundary_avoids_point X Y A B p q hp hq) 3
    (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d)) (relativeShuffle_closed22 X Y A B c d hc hd)

/-- The proper relative product has the original positive local mu4 at
each interior pair, derived from its two actual positive surface classes. -/
theorem relativeShuffleClass22_positive_at (X Y : TopCat.{0}) [T2Space X] [T2Space Y]
    (A : Set X) (B : Set Y)
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : (((qSubsetPair A).chainComplex coeff).d 2 1).hom (((qSubsetπ A).f 2).hom c) = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 2 1).hom (((qSubsetπ B).f 2).hom d) = 0)
    (p : X) (q : Y) (hp : p ∉ A) (hq : q ∉ B)
    (e : OpenPartialHomeomorph X (PD04.V 2)) (ep : p ∈ e.source)
    (f : OpenPartialHomeomorph Y (PD04.V 2)) (fq : q ∈ f.source)
    (positiveL : (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X)
      (subset_point_complement A p hp)) coeff 2).hom (quotientCycleClass X A 1 c hc) =
        chartPointClass 2 e p ep PD04.literalPlaneTwo)
    (positiveR : (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 Y)
      (subset_point_complement B q hq)) coeff 2).hom (quotientCycleClass Y B 1 d hd) =
        chartPointClass 2 f q fq PD04.literalPlaneTwo) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (actualProduct X Y))
      (relativeProductBoundary_avoids_point X Y A B p q hp hq)) coeff 4).hom
      (relativeShuffleClass22 X Y A B c d hc hd) =
      chartPointClass 4 (localSurfaceProductChart e f) (p,q)
        (localSurfaceProductChart_mem e p ep f q fq) PD04.literalFourClass := by
  rw [relativeShuffleClass22_point X Y A B c d hc hd p q hp hq]
  apply pointShuffle_positive22_at e p ep f q fq
  · exact (quotientCycleClass_enlarge X A ({p}ᶜ) (subset_point_complement A p hp) 1 c hc).symm.trans positiveL
  · exact (quotientCycleClass_enlarge Y B ({q}ᶜ) (subset_point_complement B q hq) 1 d hd).symm.trans positiveR

#print axioms relativeShuffleClass22_positive_at
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
