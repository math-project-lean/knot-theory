import P013ActualLocalAdmissible
import P013StaircaseReadback
import P013OriginalPrismComparison

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 200000

open Set Function CategoryTheory CategoryTheory.Limits Opposite Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Local

open SC20Actual SC22 AD01Reentry1014 P013SmoothPrism P013Admissible P013Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable {X : Type} [TopologicalSpace X]
variable (E : Set X) (ι : C(X,Filled x d n)) (b : X)
  (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X b))
  (hE : ∀ (t : unitInterval) (y : X), y ∈ E → H (t,y) ∈ E)

abbrev ordinaryPair : TopPair.{0} := TopPair.ofSubset (X := TopCat.of X) E
abbrev ordinarySSetPair : SSetPair.{0} := TopPair.toSSetPair.obj (ordinaryPair E)

def startMap : ordinaryPair E ⟶ ordinaryPair E :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (fun _ hy => hy)

def endMap : ordinaryPair E ⟶ ordinaryPair E :=
  TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.const X b)) (fun y hy => by
    change b ∈ E
    simpa only [H.apply_one, ContinuousMap.const_apply] using hE 1 y hy)

/-- The original TopPair homotopy, with exactly the supplied H. -/
def originalK : TopPair.Homotopy (startMap E) (endMap E b H hE) :=
  TopPair.ofSubsetHomotopy (X := TopCat.of X) (Y := TopCat.of X)
    (B := E) (B' := E) (g₀ := 𝟙 (TopCat.of X))
    (g₁ := TopCat.ofHom (ContinuousMap.const X b)) H hE

abbrev ordinaryStart : ordinarySSetPair E ⟶ ordinarySSetPair E :=
  TopPair.toSSetPair.map (startMap E)

abbrev ordinaryEnd : ordinarySSetPair E ⟶ ordinarySSetPair E :=
  TopPair.toSSetPair.map (endMap E b H hE)

def ordinaryCombinatorial : PairHomotopy (ordinaryStart E) (ordinaryEnd E b H hE) :=
  ofOriginalPairHomotopy (originalK E b H hE).toSSetPair

theorem ordinaryCombinatorial_total :
    (ordinaryCombinatorial E b H hE).total =
      (originalK E b H hE).fst.toSSet.toSimplicialObjectHomotopy := by
  change (originalK E b H hE).toSSetPair.right.toSimplicialObjectHomotopy = _
  rw [TopPair.Homotopy.toSSetPair_right]

theorem startPreserves :
    localSmooth x d n hn ι ≤
      (localSmooth x d n hn ι).preimage (ordinaryStart E).right := by
  intro a s hs
  exact hs

theorem constantPreserves :
    localSmooth x d n hn ι ≤
      (localSmooth x d n hn ι).preimage (ordinaryEnd E b H hE).right := by
  intro a s _
  change (TopCat.toSSet.map (TopCat.ofHom ι)).app a
      ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X b))).app a s) ∈
    (filledSmoothSingular x d n hn).obj a
  have hc : (TopCat.toSSet.map (TopCat.ofHom ι)).app a
      ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X b))).app a s) =
      (TopCat.toSSetObjEquiv (TopCat.of (Filled x d n)) a).symm
        (ContinuousMap.const _ (ι b)) := by
    apply (TopCat.toSSetObjEquiv (TopCat.of (Filled x d n)) a).injective
    ext w
    rfl
  rw [hc]
  exact constantSmooth x d n hn (ι b) a.unop.len

abbrev admissibleStart : localSmoothPair x d n hn E ι ⟶ localSmoothPair x d n hn E ι :=
  SSetPair.restrictMap (ordinaryStart E) (startPreserves x d n hn E ι)

abbrev admissibleEnd : localSmoothPair x d n hn E ι ⟶ localSmoothPair x d n hn E ι :=
  SSetPair.restrictMap (ordinaryEnd E b H hE) (constantPreserves x d n hn E ι b H hE)

variable (he : letI := capFilledChartedSpace x d n hn
  ChartPrismExtension (𝓡∂ 4) ι H.toContinuousMap)

include he in
/-- Membership of the literal original staircase, obtained by an actual
AD01 producer call followed by the exact pushed-simplex readback. -/
theorem staircaseMember (k : ℕ) (i : Fin (k+1))
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌)
    (hs : s ∈ (localSmooth x d n hn ι).obj (op ⦋k⦌)) :
    (ordinaryCombinatorial E b H hE).total.h i s ∈
      (localSmooth x d n hn ι).obj (op ⦋k+1⦌) := by
  rw [ordinaryCombinatorial_total]
  simp only [localSmooth, SSet.Subcomplex.preimage_obj, Set.mem_preimage]
  have hp := filledPrismMember x d n hn ι H.toContinuousMap he k s hs i
  rw [← P013Staircase.toSSet_staircase_pushed ι H s i] at hp
  exact hp

/-- The exact original pair restriction, with the chosen admissibility
and the literal original H on both total space and boundary. -/
def admissiblePairHomotopy :
    PairHomotopy (admissibleStart x d n hn E ι) (admissibleEnd x d n hn E ι b H hE) :=
  restrictOriginalPairHomotopy (P := ordinarySSetPair E) (Q := ordinarySSetPair E)
    (f := ordinaryStart E) (g := ordinaryEnd E b H hE)
    (localSmooth x d n hn ι) (localSmooth x d n hn ι)
    (startPreserves x d n hn E ι) (constantPreserves x d n hn E ι b H hE)
    (ordinaryCombinatorial E b H hE) (staircaseMember x d n hn E ι b H hE he)

def ordinaryAbsolute := (originalK E b H hE).fst.toSSet.chainComplexMap rationalCoeff
def ordinaryRelative := (originalK E b H hE).singularChainComplexMap rationalCoeff

def admissibleAbsolute :=
  (admissiblePairHomotopy x d n hn E ι b H hE he).total.sSetChainComplexMap rationalCoeff

def admissibleRelative :=
  PairHomotopy.relativeHomotopy rationalCoeff (admissiblePairHomotopy x d n hn E ι b H hE he)

theorem startMap_eq_id : startMap E = 𝟙 (ordinaryPair E) :=
  TopPair.ofSubsetMap_id (fun _ hy => hy)

theorem ordinaryStart_eq_id : ordinaryStart E = 𝟙 (ordinarySSetPair E) := by
  unfold ordinaryStart
  rw [startMap_eq_id]
  exact TopPair.toSSetPair.map_id _

theorem admissibleStart_eq_id :
    admissibleStart x d n hn E ι = 𝟙 (localSmoothPair x d n hn E ι) := by
  unfold admissibleStart
  simp only [ordinaryStart_eq_id, SSetPair.restrictMap_id]

abbrev ordinaryChains : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (TopCat.toSSet.obj (TopCat.of X)).chainComplex rationalCoeff

abbrev admissibleChains : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (localSmooth x d n hn ι).toSSet.chainComplex rationalCoeff

abbrev ordinaryRelativeChains : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (ordinaryPair E).singularChainComplex rationalCoeff

abbrev admissibleRelativeChains : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (localSmoothPair x d n hn E ι).chainComplex rationalCoeff

def absoluteInclusion : admissibleChains x d n hn ι ⟶ ordinaryChains (X := X) :=
  SSet.chainComplexMap (localSmooth x d n hn ι).ι rationalCoeff

def relativeInclusion :
    admissibleRelativeChains x d n hn E ι ⟶ ordinaryRelativeChains E :=
  SSetPair.chainComplexMap ((ordinarySSetPair E).restrictι (localSmooth x d n hn ι)) rationalCoeff

/-- The inherited original face differential commutes with admissibility inclusion. -/
@[reassoc]
theorem absolute_d (p q : ℕ) :
    (absoluteInclusion x d n hn ι).f p ≫ (ordinaryChains (X := X)).d p q =
      (admissibleChains x d n hn ι).d p q ≫ (absoluteInclusion x d n hn ι).f q :=
  (absoluteInclusion x d n hn ι).comm p q

@[reassoc]
theorem relative_d (p q : ℕ) :
    (relativeInclusion x d n hn E ι).f p ≫ (ordinaryRelativeChains E).d p q =
      (admissibleRelativeChains x d n hn E ι).d p q ≫ (relativeInclusion x d n hn E ι).f q :=
  (relativeInclusion x d n hn E ι).comm p q

/-- The exact original local quotient projection commutes with inclusion. -/
@[reassoc]
theorem π (k : ℕ) :
    (absoluteInclusion x d n hn ι).f k ≫ ((ordinarySSetPair E).chainComplexπ rationalCoeff).f k =
      ((localSmoothPair x d n hn E ι).chainComplexπ rationalCoeff).f k ≫
        (relativeInclusion x d n hn E ι).f k :=
  (pairπ_naturality rationalCoeff
    ((ordinarySSetPair E).restrictι (localSmooth x d n hn ι)) k).symm

@[reassoc]
theorem quotient_d (p q : ℕ) :
    ((localSmoothPair x d n hn E ι).chainComplexπ rationalCoeff).f p ≫
        (admissibleRelativeChains x d n hn E ι).d p q =
      (admissibleChains x d n hn ι).d p q ≫
        ((localSmoothPair x d n hn E ι).chainComplexπ rationalCoeff).f q :=
  ((localSmoothPair x d n hn E ι).chainComplexπ rationalCoeff).comm p q

/-- Admissible and ordinary absolute prisms use the same staircase sum. -/
@[reassoc]
theorem absolute_ι (p q : ℕ) :
    (admissibleAbsolute x d n hn E ι b H hE he).hom p q ≫
        (absoluteInclusion x d n hn ι).f q =
      (absoluteInclusion x d n hn ι).f p ≫ (ordinaryAbsolute E b H hE).hom p q := by
  have h := chainHomotopy_naturality rationalCoeff
    (ordinaryCombinatorial E b H hE).total
    (admissiblePairHomotopy x d n hn E ι b H hE he).total
    (localSmooth x d n hn ι).ι (localSmooth x d n hn ι).ι (fun _ _ => rfl) p q
  rw [ordinaryCombinatorial_total] at h
  exact h

/-- The admissible relative prism includes into the literal original
TopPair prism, not just a homotopy with the same endpoints. -/
@[reassoc]
theorem relative_ι (p q : ℕ) :
    (admissibleRelative x d n hn E ι b H hE he).hom p q ≫
        (relativeInclusion x d n hn E ι).f q =
      (relativeInclusion x d n hn E ι).f p ≫ (ordinaryRelative E b H hE).hom p q := by
  have h := PairHomotopy.relativeHomotopy_naturality rationalCoeff
    (ordinaryCombinatorial E b H hE) (admissiblePairHomotopy x d n hn E ι b H hE he)
    ((ordinarySSetPair E).restrictι (localSmooth x d n hn ι))
    ((ordinarySSetPair E).restrictι (localSmooth x d n hn ι)) (fun _ _ => rfl) p q
  change _ = _ ≫
    (PairHomotopy.relativeHomotopy rationalCoeff
      (ofOriginalPairHomotopy (originalK E b H hE).toSSetPair)).hom p q at h
  rw [originalTopPairPrism_eq] at h
  exact h

/-- The actual local quotient projection reads back the same admissible prism. -/
@[reassoc]
theorem prism_π (p q : ℕ) :
    ((localSmoothPair x d n hn E ι).chainComplexπ rationalCoeff).f p ≫
        (admissibleRelative x d n hn E ι b H hE he).hom p q =
      (admissibleAbsolute x d n hn E ι b H hE he).hom p q ≫
        ((localSmoothPair x d n hn E ι).chainComplexπ rationalCoeff).f q :=
  PairHomotopy.relativeHomotopy_π rationalCoeff
    (admissiblePairHomotopy x d n hn E ι b H hE he) p q

alias admissibleRelative_π := prism_π

/-- Literal constant map into the same original admissible boundary,
available precisely when the supplied point belongs to that boundary. -/
def admissibleBoundaryFactor (hb : b ∈ E) :
    (localSmoothPair x d n hn E ι).right ⟶ (localSmoothPair x d n hn E ι).left :=
  restrictMap (localSmooth x d n hn ι)
    ((localSmooth x d n hn ι).preimage (ordinarySSetPair E).hom)
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X (⟨b,hb⟩ : E)))) (by
      intro a s hs
      exact constantPreserves x d n hn E ι b H hE a hs)

theorem admissibleBoundaryFactor_eq (hb : b ∈ E) :
    admissibleBoundaryFactor x d n hn E ι b H hE hb ≫ (localSmoothPair x d n hn E ι).hom =
      (admissibleEnd x d n hn E ι b H hE).right := by
  rfl

/-- The same endpoint vanishes at the actual admissible relative π. -/
theorem admissibleEndpoint_zero (hb : b ∈ E) :
    SSetPair.chainComplexMap (admissibleEnd x d n hn E ι b H hE) rationalCoeff = 0 :=
  relativeMap_eq_zero_of_factor rationalCoeff (admissibleEnd x d n hn E ι b H hE)
    (admissibleBoundaryFactor x d n hn E ι b H hE hb)
    (admissibleBoundaryFactor_eq x d n hn E ι b H hE hb)

theorem ordinaryEndpoint_zero (hb : b ∈ E) :
    TopPair.singularChainComplexMap (endMap E b H hE) rationalCoeff = 0 := by
  let t : (ordinaryPair E).fst ⟶ (ordinaryPair E).snd :=
    TopCat.ofHom (ContinuousMap.const X (⟨b,hb⟩ : E))
  exact TopPair.singularChainComplexMap_eq_zero_of_fac (endMap E b H hE) rationalCoeff t (by
    ext y
    rfl)

theorem ordinaryRelative_start :
    TopPair.singularChainComplexMap (startMap E) rationalCoeff =
      𝟙 (ordinaryRelativeChains E) := by
  rw [startMap_eq_id]
  exact ((TopPair.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj rationalCoeff).map_id _

theorem admissibleRelative_start :
    SSetPair.chainComplexMap (admissibleStart x d n hn E ι) rationalCoeff =
      𝟙 (admissibleRelativeChains x d n hn E ι) := by
  rw [admissibleStart_eq_id]
  exact ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).obj rationalCoeff).map_id _

/-- Change only proven equal endpoints; retain every original prism map. -/
def retargetHomotopy {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    {f₀ f₁ g₀ g₁ : A ⟶ B} (L : Homotopy f₀ f₁) (h₀ : f₀ = g₀) (h₁ : f₁ = g₁) :
    Homotopy g₀ g₁ where
  hom := L.hom
  zero := L.zero
  comm k := by simpa only [h₀,h₁] using L.comm k

theorem ordinaryAbsolute_start :
    SSet.chainComplexMap (ordinaryStart E).right rationalCoeff =
      𝟙 (ordinaryChains (X := X)) := by
  rw [ordinaryStart_eq_id]
  exact ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj rationalCoeff).map_id _

theorem admissibleAbsolute_start :
    SSet.chainComplexMap (admissibleStart x d n hn E ι).right rationalCoeff =
      𝟙 (admissibleChains x d n hn ι) := by
  rw [admissibleStart_eq_id]
  exact ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj rationalCoeff).map_id _

def ordinaryConstant : ordinaryChains (X := X) ⟶ ordinaryChains (X := X) :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X b))) rationalCoeff

def admissibleConstant : admissibleChains x d n hn ι ⟶ admissibleChains x d n hn ι :=
  SSet.chainComplexMap (admissibleEnd x d n hn E ι b H hE).right rationalCoeff

def ordinaryRelativeConstant : ordinaryRelativeChains E ⟶ ordinaryRelativeChains E :=
  TopPair.singularChainComplexMap (endMap E b H hE) rationalCoeff

def admissibleRelativeConstant :
    admissibleRelativeChains x d n hn E ι ⟶ admissibleRelativeChains x d n hn E ι :=
  SSetPair.chainComplexMap (admissibleEnd x d n hn E ι b H hE) rationalCoeff

/-- Actual absolute identity-to-the-same-constant homotopy; no augmentation is discarded. -/
def ordinaryAbsoluteNormalized :
    Homotopy (𝟙 (ordinaryChains (X := X))) (ordinaryConstant b) :=
  retargetHomotopy (ordinaryAbsolute E b H hE) (ordinaryAbsolute_start E) rfl

def admissibleAbsoluteNormalized :
    Homotopy (𝟙 (admissibleChains x d n hn ι)) (admissibleConstant x d n hn E ι b H hE) :=
  retargetHomotopy (admissibleAbsolute x d n hn E ι b H hE he)
    (admissibleAbsolute_start x d n hn E ι) rfl

def ordinaryRelativeNormalized :
    Homotopy (𝟙 (ordinaryRelativeChains E)) (ordinaryRelativeConstant E b H hE) :=
  retargetHomotopy (ordinaryRelative E b H hE) (ordinaryRelative_start E) rfl

def admissibleRelativeNormalized :
    Homotopy (𝟙 (admissibleRelativeChains x d n hn E ι))
      (admissibleRelativeConstant x d n hn E ι b H hE) :=
  retargetHomotopy (admissibleRelative x d n hn E ι b H hE he)
    (admissibleRelative_start x d n hn E ι) rfl

theorem identityHomotopy_degreeZero {A : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    {g : A ⟶ A} (L : Homotopy (𝟙 A) g) :
    L.hom 0 1 ≫ A.d 1 0 = 𝟙 (A.X 0) - g.f 0 := by
  have h := L.comm 0
  rw [HomologicalComplex.id_f, Homotopy.dNext_zero_chainComplex,
    Homotopy.prevD_chainComplex, zero_add] at h
  exact (eq_sub_iff_add_eq).2 h.symm

theorem identityHomotopy_degreeSucc {A : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    {g : A ⟶ A} (L : Homotopy (𝟙 A) g) (k : ℕ) :
    A.d (k+1) k ≫ L.hom k (k+1) + L.hom (k+1) (k+2) ≫ A.d (k+2) (k+1) =
      𝟙 (A.X (k+1)) - g.f (k+1) := by
  have h := L.comm (k+1)
  rw [HomologicalComplex.id_f, Homotopy.dNext_succ_chainComplex,
    Homotopy.prevD_chainComplex] at h
  exact (eq_sub_iff_add_eq).2 h.symm

def ordinaryContraction (hb : b ∈ E) : Homotopy (𝟙 (ordinaryRelativeChains E)) 0 :=
  retargetHomotopy (ordinaryRelative E b H hE)
    (ordinaryRelative_start E) (ordinaryEndpoint_zero E b H hE hb)

def admissibleContraction (hb : b ∈ E) :
    Homotopy (𝟙 (admissibleRelativeChains x d n hn E ι)) 0 :=
  retargetHomotopy (admissibleRelative x d n hn E ι b H hE he)
    (admissibleRelative_start x d n hn E ι) (admissibleEndpoint_zero x d n hn E ι b H hE hb)

/-- Degree zero consumes the same admissible relative prism and original differential. -/
theorem boundary_degreeZero (hb : b ∈ E) :
    (admissibleRelative x d n hn E ι b H hE he).hom 0 1 ≫
        (admissibleRelativeChains x d n hn E ι).d 1 0 =
      𝟙 ((admissibleRelativeChains x d n hn E ι).X 0) := by
  have h := (admissibleContraction x d n hn E ι b H hE he hb).comm 0
  simpa only [HomologicalComplex.id_f, HomologicalComplex.zero_f,
    Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
    zero_add, add_zero, admissibleContraction, retargetHomotopy] using h.symm

theorem boundary_degreeSucc (hb : b ∈ E) (k : ℕ) :
    (admissibleRelativeChains x d n hn E ι).d (k+1) k ≫
        (admissibleRelative x d n hn E ι b H hE he).hom k (k+1) +
      (admissibleRelative x d n hn E ι b H hE he).hom (k+1) (k+2) ≫
        (admissibleRelativeChains x d n hn E ι).d (k+2) (k+1) =
      𝟙 ((admissibleRelativeChains x d n hn E ι).X (k+1)) := by
  have h := (admissibleContraction x d n hn E ι b H hE he hb).comm (k+1)
  simpa only [HomologicalComplex.id_f, HomologicalComplex.zero_f,
    Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    add_zero, admissibleContraction, retargetHomotopy] using h.symm

theorem ordinaryBoundary_degreeZero (hb : b ∈ E) :
    (ordinaryRelative E b H hE).hom 0 1 ≫ (ordinaryRelativeChains E).d 1 0 =
      𝟙 ((ordinaryRelativeChains E).X 0) := by
  have h := (ordinaryContraction E b H hE hb).comm 0
  simpa only [HomologicalComplex.id_f, HomologicalComplex.zero_f,
    Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
    zero_add, add_zero, ordinaryContraction, retargetHomotopy] using h.symm

theorem ordinaryBoundary_degreeSucc (hb : b ∈ E) (k : ℕ) :
    (ordinaryRelativeChains E).d (k+1) k ≫ (ordinaryRelative E b H hE).hom k (k+1) +
      (ordinaryRelative E b H hE).hom (k+1) (k+2) ≫
        (ordinaryRelativeChains E).d (k+2) (k+1) =
      𝟙 ((ordinaryRelativeChains E).X (k+1)) := by
  have h := (ordinaryContraction E b H hE hb).comm (k+1)
  simpa only [HomologicalComplex.id_f, HomologicalComplex.zero_f,
    Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    add_zero, ordinaryContraction, retargetHomotopy] using h.symm

/-- The original signed admissible prism, in every finite degree. -/
theorem signed_sum (k : ℕ) :
    (admissibleAbsolute x d n hn E ι b H hE he).hom k (k+1) =
      -∑ i : Fin (k+1), ((-1 : ℤ)^i.val) •
        (sigmaConst.obj rationalCoeff).map
          ((admissiblePairHomotopy x d n hn E ι b H hE he).total.h i) :=
  chainHomotopy_hom_succ rationalCoeff
    (admissiblePairHomotopy x d n hn E ι b H hE he).total k

/-- Boundary restriction commutes with each original staircase before taking chains. -/
@[reassoc]
theorem face_compat (k : ℕ) (i : Fin (k+1)) :
    (admissiblePairHomotopy x d n hn E ι b H hE he).boundary.h i ≫
        (localSmoothPair x d n hn E ι).hom.app (op ⦋k+1⦌) =
      (localSmoothPair x d n hn E ι).hom.app (op ⦋k⦌) ≫
        (admissiblePairHomotopy x d n hn E ι b H hE he).total.h i :=
  (admissiblePairHomotopy x d n hn E ι b H hE he).compat k i

theorem absolute_degreeZero :
    (admissibleAbsolute x d n hn E ι b H hE he).hom 0 1 ≫
        (admissibleChains x d n hn ι).d 1 0 =
      𝟙 ((admissibleChains x d n hn ι).X 0) -
        (admissibleConstant x d n hn E ι b H hE).f 0 := by
  simpa only [admissibleAbsoluteNormalized,retargetHomotopy] using
    identityHomotopy_degreeZero (admissibleAbsoluteNormalized x d n hn E ι b H hE he)

theorem absolute_degreeSucc (k : ℕ) :
    ((admissibleChains x d n hn ι).d (k+1) k ≫
        (admissibleAbsolute x d n hn E ι b H hE he).hom k (k+1) :
      (admissibleChains x d n hn ι).X (k+1) ⟶ (admissibleChains x d n hn ι).X (k+1)) +
      ((admissibleAbsolute x d n hn E ι b H hE he).hom (k+1) (k+2) ≫
        (admissibleChains x d n hn ι).d (k+2) (k+1) :
      (admissibleChains x d n hn ι).X (k+1) ⟶ (admissibleChains x d n hn ι).X (k+1)) =
      𝟙 ((admissibleChains x d n hn ι).X (k+1)) -
        (admissibleConstant x d n hn E ι b H hE).f (k+1) := by
  simpa only [admissibleAbsoluteNormalized,retargetHomotopy] using
    identityHomotopy_degreeSucc (admissibleAbsoluteNormalized x d n hn E ι b H hE he) k

theorem ordinaryAbsolute_degreeZero :
    (ordinaryAbsolute E b H hE).hom 0 1 ≫ (ordinaryChains (X := X)).d 1 0 =
      𝟙 ((ordinaryChains (X := X)).X 0) - (ordinaryConstant b).f 0 := by
  simpa only [ordinaryAbsoluteNormalized,retargetHomotopy] using
    identityHomotopy_degreeZero (ordinaryAbsoluteNormalized E b H hE)

theorem ordinaryAbsolute_degreeSucc (k : ℕ) :
    ((ordinaryChains (X := X)).d (k+1) k ≫ (ordinaryAbsolute E b H hE).hom k (k+1) :
      (ordinaryChains (X := X)).X (k+1) ⟶ (ordinaryChains (X := X)).X (k+1)) +
      ((ordinaryAbsolute E b H hE).hom (k+1) (k+2) ≫ (ordinaryChains (X := X)).d (k+2) (k+1) :
      (ordinaryChains (X := X)).X (k+1) ⟶ (ordinaryChains (X := X)).X (k+1)) =
      𝟙 ((ordinaryChains (X := X)).X (k+1)) - (ordinaryConstant b).f (k+1) := by
  simpa only [ordinaryAbsoluteNormalized,retargetHomotopy] using
    identityHomotopy_degreeSucc (ordinaryAbsoluteNormalized E b H hE) k

theorem relative_degreeZero :
    (admissibleRelative x d n hn E ι b H hE he).hom 0 1 ≫
        (admissibleRelativeChains x d n hn E ι).d 1 0 =
      𝟙 ((admissibleRelativeChains x d n hn E ι).X 0) -
        (admissibleRelativeConstant x d n hn E ι b H hE).f 0 := by
  simpa only [admissibleRelativeNormalized,retargetHomotopy] using
    identityHomotopy_degreeZero (admissibleRelativeNormalized x d n hn E ι b H hE he)

theorem relative_degreeSucc (k : ℕ) :
    (admissibleRelativeChains x d n hn E ι).d (k+1) k ≫
        (admissibleRelative x d n hn E ι b H hE he).hom k (k+1) +
      (admissibleRelative x d n hn E ι b H hE he).hom (k+1) (k+2) ≫
        (admissibleRelativeChains x d n hn E ι).d (k+2) (k+1) =
      𝟙 ((admissibleRelativeChains x d n hn E ι).X (k+1)) -
        (admissibleRelativeConstant x d n hn E ι b H hE).f (k+1) := by
  simpa only [admissibleRelativeNormalized,retargetHomotopy] using
    identityHomotopy_degreeSucc (admissibleRelativeNormalized x d n hn E ι b H hE he) k

theorem ordinaryRelative_degreeZero :
    (ordinaryRelative E b H hE).hom 0 1 ≫ (ordinaryRelativeChains E).d 1 0 =
      𝟙 ((ordinaryRelativeChains E).X 0) - (ordinaryRelativeConstant E b H hE).f 0 := by
  simpa only [ordinaryRelativeNormalized,retargetHomotopy] using
    identityHomotopy_degreeZero (ordinaryRelativeNormalized E b H hE)

theorem ordinaryRelative_degreeSucc (k : ℕ) :
    (ordinaryRelativeChains E).d (k+1) k ≫ (ordinaryRelative E b H hE).hom k (k+1) +
      (ordinaryRelative E b H hE).hom (k+1) (k+2) ≫ (ordinaryRelativeChains E).d (k+2) (k+1) =
      𝟙 ((ordinaryRelativeChains E).X (k+1)) - (ordinaryRelativeConstant E b H hE).f (k+1) := by
  simpa only [ordinaryRelativeNormalized,retargetHomotopy] using
    identityHomotopy_degreeSucc (ordinaryRelativeNormalized E b H hE) k

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Local
