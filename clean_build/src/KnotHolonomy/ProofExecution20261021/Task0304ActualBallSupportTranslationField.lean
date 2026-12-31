import KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanPointH3Generator
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! M787 SOURCE ONLY. Given arbitrary originclass and an actually normalized
translation family, construct one closed-ball support class before all its points.
No original-P provider, nonzero class, degree, orientation or global xi is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

namespace M787TranslationHomotopyFragment

open scoped Topology

private abbrev m787E3 := EuclideanSpace ℝ (Fin 3)
private abbrev m787Y := ULift.{u} m787E3

private def m787ClosedBall (r : ℝ) : Set m787Y.{u} :=
  {y | ‖y.down‖ ≤ r}

private def m787AK (r : ℝ) : Set m787Y.{u} :=
  {y | r < ‖y.down‖}

private def m787Ax (x : m787Y.{u}) : Set m787Y.{u} := {y | y ≠ x}

private theorem m787AK_eq_compl (r : ℝ) :
    m787AK.{u} r = (m787ClosedBall.{u} r)ᶜ := by
  ext y
  change (r < ‖y.down‖) ↔ ¬ ‖y.down‖ ≤ r
  exact not_le.symm

private def m787Translation (x y : m787Y.{u}) : m787Y.{u} :=
  ULift.up (x.down + y.down)

/-- Every intermediate point avoids x, including when norm(x)=r.
If y+t*x=x then y=(1-t)*x and norm(y)≤norm(x)≤r, contrary to y∈AK. -/
private theorem m787HomotopyPoint_ne
    (r : ℝ) (x : m787Y.{u}) (hx : ‖x.down‖ ≤ r)
    (t : unitInterval) (y : ↥(m787AK.{u} r)) :
    (ULift.up (y.val.down + t.val • x.down) : m787Y.{u}) ≠ x := by
  intro heq
  have hdown : y.val.down + t.val • x.down = x.down :=
    congrArg ULift.down heq
  have hy : y.val.down = (1 - t.val) • x.down := by
    calc
      y.val.down = x.down - t.val • x.down := eq_sub_iff_add_eq.mpr hdown
      _ = (1 - t.val) • x.down := by rw [sub_smul, one_smul]
  have hnonneg : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
  have hleone : 1 - t.val ≤ 1 := sub_le_self 1 t.property.1
  have hnorm : ‖y.val.down‖ ≤ ‖x.down‖ := by
    rw [hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc
      (1 - t.val) * ‖x.down‖ ≤ 1 * ‖x.down‖ :=
        mul_le_mul_of_nonneg_right hleone (norm_nonneg _)
      _ = ‖x.down‖ := one_mul _
  exact (not_le_of_gt y.property) (hnorm.trans hx)

/-- Literal inclusion of AK into the puncture complement of this same x. -/
private def m787IdAK
    (r : ℝ) (x : m787Y.{u}) (hx : ‖x.down‖ ≤ r) :
    C(↥(m787AK.{u} r), ↥(m787Ax.{u} x)) where
  toFun y := ⟨y.val, by
    intro h
    apply not_lt_of_ge hx
    have hy : r < ‖y.val.down‖ := y.property
    simpa only [h] using hy⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val

/-- Restriction of exactly up(x.down+y.down), with no reselected translation. -/
private def m787TransAK
    (r : ℝ) (x : m787Y.{u}) (hx : ‖x.down‖ ≤ r) :
    C(↥(m787AK.{u} r), ↥(m787Ax.{u} x)) where
  toFun y := ⟨m787Translation.{u} x y.val, by
    have h := m787HomotopyPoint_ne.{u} r x hx (1 : unitInterval) y
    change (ULift.up (y.val.down + (1 : ℝ) • x.down) : m787Y.{u}) ≠ x at h
    change (ULift.up (x.down + y.val.down) : m787Y.{u}) ≠ x
    simpa only [one_smul, add_comm] using h⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_uliftUp.comp
      (continuous_const.add (continuous_uliftDown.comp continuous_subtype_val))

/-- The actual homotopy H(t,y)=up(y.down+t*x.down) in Ax. -/
private def m787ActualH
    (r : ℝ) (x : m787Y.{u}) (hx : ‖x.down‖ ≤ r) :
    ContinuousMap.Homotopy (m787IdAK.{u} r x hx) (m787TransAK.{u} r x hx) where
  toFun p := ⟨ULift.up (p.2.val.down + p.1.val • x.down),
    m787HomotopyPoint_ne.{u} r x hx p.1 p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.comp continuous_uliftUp
    exact (continuous_uliftDown.comp
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  map_zero_left y := by
    apply Subtype.ext
    apply ULift.ext
    change y.val.down + (0 : ℝ) • x.down = y.val.down
    simp only [zero_smul, add_zero]
  map_one_left y := by
    apply Subtype.ext
    apply ULift.ext
    change y.val.down + (1 : ℝ) • x.down = x.down + y.val.down
    simpa only [one_smul] using add_comm y.val.down x.down

private theorem m787IdAK_formula
    (r : ℝ) (x : m787Y.{u}) (hx : ‖x.down‖ ≤ r)
    (y : ↥(m787AK.{u} r)) :
    (m787IdAK.{u} r x hx y).val = y.val := rfl

private theorem m787TransAK_formula
    (r : ℝ) (x : m787Y.{u}) (hx : ‖x.down‖ ≤ r)
    (y : ↥(m787AK.{u} r)) :
    (m787TransAK.{u} r x hx y).val =
      (ULift.up (x.down + y.val.down) : m787Y.{u}) := rfl

private theorem m787ActualH_formula
    (r : ℝ) (x : m787Y.{u}) (hx : ‖x.down‖ ≤ r)
    (t : unitInterval) (y : ↥(m787AK.{u} r)) :
    (m787ActualH.{u} r x hx (t,y)).val =
      (ULift.up (y.val.down + t.val • x.down) : m787Y.{u}) := rfl

end M787TranslationHomotopyFragment

namespace M787PairHomologyHomotopyFragment

private abbrev m787Chains (R : ModuleCat.{u} ℚ) :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R

private def m787ActualPairMap
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y)
    (l : TopCat.of ↥A ⟶ TopCat.of ↥B) (f : TopCat.of X ⟶ TopCat.of Y)
    (hsquare : l ≫ actualSubsetInclusion Y B = actualSubsetInclusion X A ≫ f) :
    actualSingularPair X A ⟶ actualSingularPair Y B :=
  SSetPair.homMk (TopCat.toSSet.map l) (TopCat.toSSet.map f) (by
    change TopCat.toSSet.map l ≫ TopCat.toSSet.map (actualSubsetInclusion Y B) =
      TopCat.toSSet.map (actualSubsetInclusion X A) ≫ TopCat.toSSet.map f
    simpa only [CategoryTheory.Functor.map_comp] using
      congrArg (fun k : TopCat.of ↥A ⟶ TopCat.of Y => TopCat.toSSet.map k) hsquare)

private abbrev m787ActualPairChains
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y)
    (l : TopCat.of ↥A ⟶ TopCat.of ↥B) (f : TopCat.of X ⟶ TopCat.of Y)
    (hsquare : l ≫ actualSubsetInclusion Y B = actualSubsetInclusion X A ≫ f)
    (R : ModuleCat.{u} ℚ) :
    (actualSingularPair X A).chainComplex R ⟶
      (actualSingularPair Y B).chainComplex R :=
  SSetPair.chainComplexMap (m787ActualPairMap.{u} X Y A B l f hsquare) R

private theorem m787ActualPairChains_projection
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y)
    (l : TopCat.of ↥A ⟶ TopCat.of ↥B) (f : TopCat.of X ⟶ TopCat.of Y)
    (hsquare : l ≫ actualSubsetInclusion Y B = actualSubsetInclusion X A ≫ f)
    (R : ModuleCat.{u} ℚ) :
    (actualSingularPair X A).chainComplexπ R ≫
        m787ActualPairChains.{u} X Y A B l f hsquare R =
      (m787Chains.{u} R).map f ≫ (actualSingularPair Y B).chainComplexπ R := by
  let p := m787ActualPairMap.{u} X Y A B l f hsquare
  have hn := ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app R).naturality p
  change (m787Chains.{u} R).map f ≫ (actualSingularPair Y B).chainComplexπ R =
    (actualSingularPair X A).chainComplexπ R ≫
      m787ActualPairChains.{u} X Y A B l f hsquare R at hn
  exact hn.symm

private def m787ActualPairShortMap
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y)
    (l : TopCat.of ↥A ⟶ TopCat.of ↥B) (f : TopCat.of X ⟶ TopCat.of Y)
    (hsquare : l ≫ actualSubsetInclusion Y B = actualSubsetInclusion X A ≫ f)
    (R : ModuleCat.{u} ℚ) :
    (actualSingularPair X A).chainComplexShortComplex R ⟶
      (actualSingularPair Y B).chainComplexShortComplex R :=
  let p := m787ActualPairMap.{u} X Y A B l f hsquare
  ShortComplex.homMk
    (SSet.chainComplexMap p.left R)
    (SSet.chainComplexMap p.right R)
    (SSetPair.chainComplexMap p R)
    (((SSetPair.chainComplexFunctorLeftToRight (ModuleCat.{u} ℚ)).app R).naturality p)
    (((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app R).naturality p)

/-- The boundary is mono because the ACTUAL target ambient H3 is zero. -/
private theorem m787TargetDelta_mono
    (Y : Type u) [TopologicalSpace Y] (B : Set Y) (R : ModuleCat.{u} ℚ)
    (hY3 : IsZero (((m787Chains.{u} R).obj (TopCat.of Y)).homology 3)) :
    Mono ((actualSingularPair Y B).homologyδ R 3 2) := by
  let P := actualSingularPair Y B
  have hz : IsZero ((P.chainComplexShortComplex R).X₂.homology 3) := by
    change IsZero (((m787Chains.{u} R).obj (TopCat.of Y)).homology 3)
    exact hY3
  change Mono ((P.shortExact_chainComplexShortComplex R).δ
    (3 : ℕ) (2 : ℕ) (by decide))
  exact (P.shortExact_chainComplexShortComplex R).mono_δ 3 2 (by decide) hz

private theorem m787ActualPairChains_delta_naturality
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y)
    (l : TopCat.of ↥A ⟶ TopCat.of ↥B) (f : TopCat.of X ⟶ TopCat.of Y)
    (hsquare : l ≫ actualSubsetInclusion Y B = actualSubsetInclusion X A ≫ f)
    (R : ModuleCat.{u} ℚ) :
    HomologicalComplex.homologyMap (m787ActualPairChains.{u} X Y A B l f hsquare R) 3 ≫
        (actualSingularPair Y B).homologyδ R 3 2 =
      (actualSingularPair X A).homologyδ R 3 2 ≫
        HomologicalComplex.homologyMap ((m787Chains.{u} R).map l) 2 := by
  let φ := m787ActualPairShortMap.{u} X Y A B l f hsquare R
  have hn :=
    (HomologicalComplex.HomologySequence.δ_naturality φ
      ((actualSingularPair X A).shortExact_chainComplexShortComplex R)
      ((actualSingularPair Y B).shortExact_chainComplexShortComplex R)
      (3 : ℕ) (2 : ℕ) (by decide)).symm
  change HomologicalComplex.homologyMap
      (m787ActualPairChains.{u} X Y A B l f hsquare R) 3 ≫
        (actualSingularPair Y B).homologyδ R 3 2 =
      (actualSingularPair X A).homologyδ R 3 2 ≫
        HomologicalComplex.homologyMap ((m787Chains.{u} R).map l) 2 at hn
  exact hn

private theorem m787CanonicalPairChains_H3_eq_of_leftHomotopy
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (R : ModuleCat.{u} ℚ)
    (l0 l1 : TopCat.of ↥A ⟶ TopCat.of ↥B)
    (f0 f1 : TopCat.of X ⟶ TopCat.of Y)
    (sq0 : l0 ≫ actualSubsetInclusion Y B = actualSubsetInclusion X A ≫ f0)
    (sq1 : l1 ≫ actualSubsetInclusion Y B = actualSubsetInclusion X A ≫ f1)
    (H : TopCat.Homotopy l0 l1)
    (hY3 : IsZero (((m787Chains.{u} R).obj (TopCat.of Y)).homology 3)) :
    HomologicalComplex.homologyMap (m787ActualPairChains.{u} X Y A B l0 f0 sq0 R) 3 =
      HomologicalComplex.homologyMap (m787ActualPairChains.{u} X Y A B l1 f1 sq1 R) 3 := by
  letI : Mono ((actualSingularPair Y B).homologyδ R 3 2) :=
    m787TargetDelta_mono.{u} Y B R hY3
  have hleft : HomologicalComplex.homologyMap ((m787Chains.{u} R).map l0) 2 =
      HomologicalComplex.homologyMap ((m787Chains.{u} R).map l1) 2 :=
    H.congr_homologyMap_singularChainComplexFunctor R 2
  apply (cancel_mono ((actualSingularPair Y B).homologyδ R 3 2 rfl)).1
  calc
    HomologicalComplex.homologyMap (m787ActualPairChains.{u} X Y A B l0 f0 sq0 R) 3 ≫
        (actualSingularPair Y B).homologyδ R 3 2 =
      (actualSingularPair X A).homologyδ R 3 2 ≫
        HomologicalComplex.homologyMap ((m787Chains.{u} R).map l0) 2 :=
      m787ActualPairChains_delta_naturality.{u} X Y A B l0 f0 sq0 R
    _ = (actualSingularPair X A).homologyδ R 3 2 ≫
        HomologicalComplex.homologyMap ((m787Chains.{u} R).map l1) 2 := by rw [hleft]
    _ = HomologicalComplex.homologyMap (m787ActualPairChains.{u} X Y A B l1 f1 sq1 R) 3 ≫
        (actualSingularPair Y B).homologyδ R 3 2 :=
      (m787ActualPairChains_delta_naturality.{u} X Y A B l1 f1 sq1 R).symm

/-- Canonical J0/J1 with both actual ambient-map normalizations and relative H3
map equality. The caller discharges sq0/sq1/H/hY3 from the original geometry. -/
private theorem m787ActualPairH3Homotopy
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (R : ModuleCat.{u} ℚ)
    (l0 l1 : TopCat.of ↥A ⟶ TopCat.of ↥B)
    (f0 f1 : TopCat.of X ⟶ TopCat.of Y)
    (sq0 : l0 ≫ actualSubsetInclusion Y B = actualSubsetInclusion X A ≫ f0)
    (sq1 : l1 ≫ actualSubsetInclusion Y B = actualSubsetInclusion X A ≫ f1)
    (H : TopCat.Homotopy l0 l1)
    (hY3 : IsZero (((m787Chains.{u} R).obj (TopCat.of Y)).homology 3)) :
    ∃ J0 J1 : (actualSingularPair X A).chainComplex R ⟶
        (actualSingularPair Y B).chainComplex R,
      (actualSingularPair X A).chainComplexπ R ≫ J0 =
        (m787Chains.{u} R).map f0 ≫ (actualSingularPair Y B).chainComplexπ R ∧
      (actualSingularPair X A).chainComplexπ R ≫ J1 =
        (m787Chains.{u} R).map f1 ≫ (actualSingularPair Y B).chainComplexπ R ∧
      HomologicalComplex.homologyMap J0 3 = HomologicalComplex.homologyMap J1 3 :=
  ⟨m787ActualPairChains.{u} X Y A B l0 f0 sq0 R,
    m787ActualPairChains.{u} X Y A B l1 f1 sq1 R,
    m787ActualPairChains_projection.{u} X Y A B l0 f0 sq0 R,
    m787ActualPairChains_projection.{u} X Y A B l1 f1 sq1 R,
    m787CanonicalPairChains_H3_eq_of_leftHomotopy.{u} X Y A B R l0 l1 f0 f1 sq0 sq1 H hY3⟩

end M787PairHomologyHomotopyFragment


namespace M787BallSupportKernel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Y : Type u := ULift.{u} E3
private abbrev RQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj RQ.{u}
private def origin : Y.{u} := ULift.up (0 : E3)
private def pointRemoved (x : Y.{u}) : Set Y.{u} := Set.ofPred (fun y => y ≠ x)
private abbrev P (x : Y.{u}) : SSetPair.{u} := actualSingularPair Y.{u} (pointRemoved.{u} x)
private abbrev Q (x : Y.{u}) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (P.{u} x).chainComplex RQ.{u}
private def outside (r : ℝ) : Set Y.{u} := Set.ofPred (fun y => r < ‖y.down‖)
private abbrev PK (r : ℝ) : SSetPair.{u} := actualSingularPair Y.{u} (outside.{u} r)
private def tau (x : Y.{u}) : TopCat.of Y.{u} ⟶ TopCat.of Y.{u} :=
  TopCat.ofHom ⟨fun y => ULift.up (x.down + y.down),
    continuous_uliftUp.comp (continuous_const.add continuous_uliftDown)⟩

/-- ONE actual M687 tuple. Use its point map at literal origin; its separate
literal-cokernel FKRel/eta is never identified with this canonical Qorigin. -/
private theorem actualBallOriginIsoFamily :
    IsZero (((C.{u}).obj (TopCat.of Y.{u})).homology 3) ∧
    ∀ (r : ℝ), 0 < r →
      ∃ F0 : (PK.{u} r).chainComplex RQ.{u} ⟶ Q.{u} origin.{u},
        (PK.{u} r).chainComplexπ RQ.{u} ≫ F0 = (P.{u} origin.{u}).chainComplexπ RQ.{u} ∧
        IsIso (HomologicalComplex.homologyMap F0 3) := by
  have hParent :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanBallRelativeH3.actual_euclidean_ball_relative_h3_local_generators.{u}
  dsimp only at hParent
  obtain ⟨_hSE,_eta,_hetaPi,_hetaDelta,hY3,_hY2,_hDeltaIso,
    _rho,_hRhoFormula,_hRhoIso,_gSphere,_hgSphereNZ,_hgSphereSpan,
    _gPunctured,_hgPuncturedMap,_hgPuncturedNZ,_hgPuncturedSpan,
    _gRelative,_hgRelativeDelta,_hgRelativeNZ,_hgRelativeSpan,_hgRelativeSphere,hBalls⟩ := hParent
  refine ⟨hY3,?_⟩
  intro r hr
  obtain ⟨_hClosed,_hCompact,_FKRel,_hFKRelPi,_hFKRelIso,_gK,
    _hgKImage,_hgKNZ,_hgKSpan,hPoints⟩ := hBalls r hr
  have hOrigin : ‖(origin.{u}).down‖ ≤ r := by
    change ‖(0 : E3)‖ ≤ r
    simpa only [norm_zero] using (le_of_lt hr)
  obtain ⟨F0,hF0,hF0Iso,_hOriginImageNZ,_hOriginImageSpan⟩ := hPoints origin.{u} hOrigin
  exact ⟨F0,hF0,hF0Iso⟩

end M787BallSupportKernel

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualBallSupportTranslationField

open M787BallSupportKernel

theorem actual_ball_support_translation_field :
let E := EuclideanSpace ℝ (Fin 3)
let Y : Type u := ULift.{u} E
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
let origin : Y := ULift.up (0 : E)
let P : Y → SSetPair.{u} := fun x =>
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
    Y (Set.ofPred (fun y : Y => y ≠ x))
let Q : Y → ChainComplex (ModuleCat.{u} ℚ) ℕ := fun x =>
  (P x).chainComplex (C := ModuleCat.{u} ℚ) R
let H : Y → ModuleCat.{u} ℚ := fun x =>
  (Q x).homology (C := ModuleCat.{u} ℚ) 3
let tau : Y → (TopCat.of Y ⟶ TopCat.of Y) := fun x =>
  TopCat.ofHom
    ⟨fun y : Y => ULift.up (x.down + y.down),
      continuous_uliftUp.comp (continuous_const.add continuous_uliftDown)⟩
∀ (g0 : H origin) (T : ∀ x : Y, (Q origin ⟶ Q x)),
  (∀ x : Y,
    (P origin).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ T x =
      C.map (tau x) ≫ (P x).chainComplexπ (C := ModuleCat.{u} ℚ) R) →
  ∀ (r : ℝ), 0 < r →
    let K : Set Y := Set.ofPred (fun y : Y => ‖y.down‖ ≤ r)
    let AK : Set Y := Set.ofPred (fun y : Y => r < ‖y.down‖)
    let PK :=
      KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair Y AK
    ∃ gKr : (PK.chainComplex (C := ModuleCat.{u} ℚ) R).homology (C := ModuleCat.{u} ℚ) 3,
      ∀ (x : Y), x ∈ K →
        ∃ FKx : PK.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ Q x,
          PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FKx =
            (P x).chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
          (HomologicalComplex.homologyMap FKx 3).hom gKr =
            (HomologicalComplex.homologyMap (T x) 3).hom g0
 := by
  classical
  dsimp only
  intro g0 T hT r hr
  obtain ⟨hY3,hOrigins⟩ := M787BallSupportKernel.actualBallOriginIsoFamily.{u}
  obtain ⟨F0,hF0Pi,hF0Iso⟩ := hOrigins r hr
  letI : IsIso (HomologicalComplex.homologyMap F0 3) := hF0Iso
  let e0 := asIso (HomologicalComplex.homologyMap F0 3)
  let gKr : ((PK.{u} r).chainComplex RQ.{u}).homology 3 := e0.inv.hom g0
  have hOriginValue : (HomologicalComplex.homologyMap F0 3).hom gKr = g0 := by
    change (e0.inv ≫ e0.hom).hom g0 = g0
    rw [e0.inv_hom_id]
    rfl
  refine ⟨gKr,?_⟩
  intro x hx
  have hxNorm : ‖x.down‖ ≤ r := hx
  let l0 : TopCat.of ↥(outside.{u} r) ⟶ TopCat.of ↥(pointRemoved.{u} x) :=
    TopCat.ofHom (M787TranslationHomotopyFragment.m787IdAK.{u} r x hxNorm)
  let l1 : TopCat.of ↥(outside.{u} r) ⟶ TopCat.of ↥(pointRemoved.{u} x) :=
    TopCat.ofHom (M787TranslationHomotopyFragment.m787TransAK.{u} r x hxNorm)
  have sq0 : l0 ≫ actualSubsetInclusion Y.{u} (pointRemoved.{u} x) =
      actualSubsetInclusion Y.{u} (outside.{u} r) ≫ 𝟙 (TopCat.of Y.{u}) := by
    ext y
    rfl
  have sq1 : l1 ≫ actualSubsetInclusion Y.{u} (pointRemoved.{u} x) =
      actualSubsetInclusion Y.{u} (outside.{u} r) ≫ tau.{u} x := by
    ext y
    rfl
  have Hleft : TopCat.Homotopy l0 l1 :=
    M787TranslationHomotopyFragment.m787ActualH.{u} r x hxNorm
  obtain ⟨J0,J1,hJ0Pi,hJ1Pi,hMaps⟩ :=
    M787PairHomologyHomotopyFragment.m787ActualPairH3Homotopy.{u}
      Y.{u} Y.{u} (outside.{u} r) (pointRemoved.{u} x) RQ.{u}
      l0 l1 (𝟙 (TopCat.of Y.{u})) (tau.{u} x) sq0 sq1 Hleft hY3
  have hJ0Norm : (PK.{u} r).chainComplexπ RQ.{u} ≫ J0 =
      (P.{u} x).chainComplexπ RQ.{u} := by
    simpa only [CategoryTheory.Functor.map_id,Category.id_comp] using hJ0Pi
  have hJ1 : J1 = F0 ≫ T x := by
    apply (cancel_epi ((PK.{u} r).chainComplexπ RQ.{u})).1
    calc
      (PK.{u} r).chainComplexπ RQ.{u} ≫ J1 =
          (C.{u}).map (tau.{u} x) ≫ (P.{u} x).chainComplexπ RQ.{u} := hJ1Pi
      _ = (P.{u} origin.{u}).chainComplexπ RQ.{u} ≫ T x := (hT x).symm
      _ = ((PK.{u} r).chainComplexπ RQ.{u} ≫ F0) ≫ T x := by rw [hF0Pi]
      _ = (PK.{u} r).chainComplexπ RQ.{u} ≫ (F0 ≫ T x) := Category.assoc _ _ _
  have hMap : HomologicalComplex.homologyMap J0 3 =
      HomologicalComplex.homologyMap F0 3 ≫ HomologicalComplex.homologyMap (T x) 3 := by
    rw [hMaps,hJ1,HomologicalComplex.homologyMap_comp]
  refine ⟨J0,hJ0Norm,?_⟩
  calc
    (HomologicalComplex.homologyMap J0 3).hom gKr =
        (HomologicalComplex.homologyMap F0 3 ≫
          HomologicalComplex.homologyMap (T x) 3).hom gKr :=
      congrArg (fun f : ((PK.{u} r).chainComplex RQ.{u}).homology 3 ⟶
        (Q.{u} x).homology 3 => f.hom gKr) hMap
    _ = (HomologicalComplex.homologyMap (T x) 3).hom
        ((HomologicalComplex.homologyMap F0 3).hom gKr) := rfl
    _ = (HomologicalComplex.homologyMap (T x) 3).hom g0 :=
      congrArg (fun z => (HomologicalComplex.homologyMap (T x) 3).hom z) hOriginValue

end KnotHolonomy.ProofExecution20261021.Task0304ActualBallSupportTranslationField
