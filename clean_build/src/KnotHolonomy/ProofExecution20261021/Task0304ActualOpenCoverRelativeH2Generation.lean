import KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH2FiniteUnionLocalization
import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketFiniteRelativeH2
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Actual relative H2 generation for an arbitrary open cover

SOURCE_ONLY_NOT_LEAN_CHECKED: complete draft awaiting Root model/whole-type
registration and actual strict native verification. No kernel claim is made.

Every class first localizes to the union of a finite nonempty list from the
original family. The actual finite-cover theorem on that open union then
splits it. Literal nested-subtype homeomorphisms and actual pair triangles
transport the pieces to the SAME original family members and original maps.
No connectedness, Nonempty X, compactness of X/K, H1-zero provider, desired
H2 decomposition, or one-member simplex localization is assumed.

No global Thom functional, relative functional gluing, W/framing, fixed Gauss
result, or extra 03.04 core completion is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.Unknotting
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Geometry SurfaceLocalGeometry

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualOpenCoverRelativeH2Generation

open Task0304BallSafeDependentPacket
open Task0304ActualSingularRelativePair Task0304ActualSmallPairBridge
open Task0304ActualRelativeMayerVietoris Task0304ActualLocalPathReplacement
open Task0304ActualGeometricPathAvoidance Task0304ActualPacketFiniteRelativeH2
open Task0304ActualRelativeH2FiniteUnionLocalization

variable (X : Type u) [TopologicalSpace X]

private def actualHomeoIso {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
    (e : S ≃ₜ T) : TopCat.of S ≅ TopCat.of T :=
  TopCat.isoOfHomeo (X := TopCat.of S) (Y := TopCat.of T) e

private abbrev RH (A B : Set X) (n : ℕ) : ModuleCat.{u} ℤ :=
  (actualSubsetSourcePair X B A).homology integerCoefficient.{u} n

private abbrev GH (A : Set X) : ModuleCat.{u} ℤ :=
  (actualSingularPair X A).homology integerCoefficient.{u} 2

private def localMap (A B C : Set X) (h : B ⊆ C) : RH X A B 2 ⟶ RH X A C 2 :=
  SSetPair.homologyMap (actualRelativeSubsetMap X B C A h) integerCoefficient.{u} 2

private def globalMap (A B : Set X) : RH X A B 2 ⟶ GH X A :=
  SSetPair.homologyMap (actualSubsetPairMap X B A) integerCoefficient.{u} 2

private theorem pair_hom_ext_right {P Q : SSetPair.{u}} (f g : P ⟶ Q)
    (h : f.right = g.right) : f = g := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply (cancel_mono Q.hom).1
    have hf : f.left ≫ Q.hom = P.hom ≫ f.right := by simpa only [Functor.id_map] using f.w
    have hg : g.left ≫ Q.hom = P.hom ≫ g.right := by simpa only [Functor.id_map] using g.w
    rw [hf, hg, h]
  · exact h

private def nestedRightHomeomorph (W B : Set X) (h : B ⊆ W) :
    ↥((fun w : ↥W => (w : X)) ⁻¹' B) ≃ₜ ↥B where
  toFun b := ⟨b.val.val, b.property⟩
  invFun b := ⟨⟨b.val, h b.property⟩, b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def nestedLeftHomeomorph (W B A : Set X) (h : B ⊆ W) :
    ↥(actualIntersectionInU ↥W
      ((fun w : ↥W => (w : X)) ⁻¹' B)
      ((fun w : ↥W => (w : X)) ⁻¹' A)) ≃ₜ
      ↥(actualIntersectionInU X B A) where
  toFun a := ⟨⟨a.val.val.val, a.val.property⟩, a.property⟩
  invFun a := ⟨⟨⟨a.val.val, h a.val.property⟩, a.val.property⟩, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Flattening changes only nested membership proofs, not physical points. -/
private def nestedPairIso (W B A : Set X) (h : B ⊆ W) :
    actualSubsetSourcePair ↥W
      ((fun w : ↥W => (w : X)) ⁻¹' B)
      ((fun w : ↥W => (w : X)) ⁻¹' A) ≅ actualSubsetSourcePair X B A := by
  let l := TopCat.toSSet.mapIso (actualHomeoIso (nestedLeftHomeomorph X W B A h))
  let r := TopCat.toSSet.mapIso (actualHomeoIso (nestedRightHomeomorph X W B h))
  refine MorphismProperty.Arrow.isoMk l r ?_
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
    TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

private theorem nestedPairIso_triangle (W B A : Set X) (h : B ⊆ W) :
    (nestedPairIso X W B A h).hom ≫ actualRelativeSubsetMap X B W A h =
      actualSubsetPairMap ↥W
        ((fun w : ↥W => (w : X)) ⁻¹' B)
        ((fun w : ↥W => (w : X)) ⁻¹' A) := by
  apply pair_hom_ext_right
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _
  rw [← Functor.map_comp]
  congr 1

private theorem subset_to_global (A B C : Set X) (h : B ⊆ C) :
    actualRelativeSubsetMap X B C A h ≫ actualSubsetPairMap X C A =
      actualSubsetPairMap X B A := by
  apply pair_hom_ext_right
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _
  rw [← Functor.map_comp]
  congr 1

private theorem local_global_comp (A B C : Set X) (h : B ⊆ C) :
    localMap X A B C h ≫ globalMap X A C = globalMap X A B := by
  rw [localMap, globalMap, globalMap, ← SSetPair.homologyMap_comp,
    subset_to_global]

variable {X}

private def nestedSubsetHomeomorph (W B : Set X) (hBW : B ⊆ W) :
    ↥((fun w : ↥W => (w : X)) ⁻¹' B) ≃ₜ ↥B where
  toFun y := ⟨y.val.val, y.property⟩
  invFun y := ⟨⟨y.val, hBW y.property⟩, y.property⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- A genuine basis passes to an actual open subtype by literal inverse images.
Nonemptiness and actual puncture paths are transported with the same point. -/
private theorem puncturedBasis_open_subtype {A : Set X}
    (hB : PuncturedContractibleBasis A) (W : Set X) (hW : IsOpen W) :
    PuncturedContractibleBasis ((fun w : ↥W => (w : X)) ⁻¹' A) := by
  intro x O hO hxO
  let OX : Set X := (fun w : ↥W => (w : X)) '' O
  have hOX : IsOpen OX := hW.isOpenMap_subtype_val O hO
  have hxOX : (x : X) ∈ OX := ⟨x, hxO, rfl⟩
  obtain ⟨B, hBopen, hxB, hBOX, hBC, hBPC⟩ := hB x.val OX hOX hxOX
  have hBW : B ⊆ W := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hBOX hy
    exact w.property
  let U : Set ↥W := (fun w : ↥W => (w : X)) ⁻¹' B
  have hUO : U ⊆ O := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hBOX hy
    have hzy' : z = y := Subtype.ext hzy
    simpa only [hzy'] using hz
  letI : ContractibleSpace ↥B := hBC
  letI : PathConnectedSpace ↥(A ∩ B) := hBPC
  refine ⟨U, hBopen.preimage continuous_subtype_val, hxB, hUO, ?_, ?_⟩
  · exact (nestedSubsetHomeomorph W B hBW).contractibleSpace
  · change PathConnectedSpace ↥((fun w : ↥W => (w : X)) ⁻¹' (A ∩ B))
    exact (nestedSubsetHomeomorph W (A ∩ B)
      (fun y hy => hBW hy.2)).symm.pathConnectedSpace

variable (X)

private abbrev Piece (A : Set X) := Σ B : Set X, RH X A B 2

/-- Finite pointwise choices preserve a finite image sum and its membership.
No injectivity of the restricted-family map is required. -/
private theorem list_image_lift {α β γ : Type*} [AddMonoid γ]
    (l : List α) (f : α → γ) (g : β → γ) (P : β → Prop)
    (h : ∀ a ∈ l, ∃ b, P b ∧ g b = f a) :
    ∃ k : List β, (∀ b ∈ k, P b) ∧ (k.map g).sum = (l.map f).sum := by
  revert h
  induction l with
  | nil => intro h; exact ⟨[], by simp, by simp⟩
  | cons a l ih =>
    intro h
    obtain ⟨b,hb,hbf⟩ := h a (by simp)
    obtain ⟨k,hk,hks⟩ := ih (fun c hc => h c (List.mem_cons_of_mem a hc))
    refine ⟨b :: k, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with hc | hc
      · simpa only [hc] using hb
      · exact hk c hc
    · simp only [List.map_cons, List.sum_cons, hbf, hks]

private theorem map_image_sum {α : Type*} (M N : ModuleCat.{u} ℤ)
    (f : M ⟶ N) (l : List α) (g : α → M) :
    (l.map (fun a => f.hom (g a))).sum = f.hom ((l.map g).sum) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, map_add, ih]

/-- The finite family inside its SAME open union generates the original
localized class, and every resulting piece is transported to its original B.
The whole family may contain repeated restricted sets. -/
private theorem finite_localized_generation (A : Set X)
    (hA : IsOpen A) (hB : PuncturedContractibleBasis A)
    (W : Set X) (hW : IsOpen W)
    (L : List (Set X)) (hne : L ≠ [])
    (hopen : ∀ B ∈ L, IsOpen B)
    (hBW : ∀ B ∈ L, B ⊆ W)
    (hcoverW : (⋃₀ (fun B : Set X => B ∈ L)) = W)
    (w : RH X A W 2) :
    ∃ k : List (Piece X A), (∀ p ∈ k, p.1 ∈ L) ∧
      (k.map (fun p => (globalMap X A p.1).hom p.2)).sum =
        (globalMap X A W).hom w := by
  classical
  let restrict : Set X → Set ↥W := fun B => (fun y : ↥W => (y : X)) ⁻¹' B
  let A' : Set ↥W := (fun y : ↥W => (y : X)) ⁻¹' A
  let L' : List (Set ↥W) := L.map restrict
  have hne' : L' ≠ [] := by
    intro h
    apply hne
    exact List.eq_nil_of_map_eq_nil h
  have hopen' : ∀ U ∈ L', IsOpen U := by
    intro U hU
    obtain ⟨B,hBL,rfl⟩ := List.mem_map.mp hU
    exact (hopen B hBL).preimage continuous_subtype_val
  have hcover' : (⋃₀ (fun U : Set ↥W => U ∈ L')) = Set.univ := by
    ext y
    constructor
    · intro _; exact Set.mem_univ y
    · intro _
      have hy : (y : X) ∈ ⋃₀ (fun B : Set X => B ∈ L) := by
        rw [hcoverW]
        exact y.property
      obtain ⟨B,hBL,hyB⟩ := Set.mem_sUnion.mp hy
      exact Set.mem_sUnion.mpr ⟨restrict B, List.mem_map.mpr ⟨B,hBL,rfl⟩,hyB⟩
  obtain ⟨l,hl,hls⟩ := actual_finite_open_relative_h2_generation_of_basis
    ↥W A' (hA.preimage continuous_subtype_val)
    (puncturedBasis_open_subtype (X := X) hB W hW)
    L' hne' hopen' hcover' w
  let f : Piece ↥W A' → GH X A :=
    fun p => (globalMap X A W).hom ((globalMap ↥W A' p.1).hom p.2)
  have hLift : ∀ p ∈ l, ∃ q : Piece X A,
      q.1 ∈ L ∧ (globalMap X A q.1).hom q.2 = f p := by
    intro p hp
    rcases p with ⟨U,t⟩
    obtain ⟨B,hBL,hEq⟩ := List.mem_map.mp (hl ⟨U,t⟩ hp)
    change restrict B = U at hEq
    subst U
    let e := (SSetPair.homologyFunctor integerCoefficient.{u} 2).mapIso
      (nestedPairIso X W B A (hBW B hBL))
    refine ⟨⟨B,e.hom.hom t⟩,hBL,?_⟩
    have htriangle : e.hom ≫ localMap X A B W (hBW B hBL) =
        globalMap ↥W A' (restrict B) := by
      change SSetPair.homologyMap (nestedPairIso X W B A (hBW B hBL)).hom
          integerCoefficient.{u} 2 ≫
        SSetPair.homologyMap (actualRelativeSubsetMap X B W A (hBW B hBL))
          integerCoefficient.{u} 2 =
        SSetPair.homologyMap (actualSubsetPairMap ↥W (restrict B) A')
          integerCoefficient.{u} 2
      rw [← SSetPair.homologyMap_comp, nestedPairIso_triangle]
    have hcomp : e.hom ≫ globalMap X A B =
        globalMap ↥W A' (restrict B) ≫ globalMap X A W := by
      rw [← local_global_comp X A B W (hBW B hBL), ← Category.assoc, htriangle]
    change (globalMap X A B).hom (e.hom.hom t) =
      (globalMap X A W).hom ((globalMap ↥W A' (restrict B)).hom t)
    exact congrArg (fun g : RH ↥W A' (restrict B) 2 ⟶ GH X A => g.hom t) hcomp
  obtain ⟨k,hk,hks⟩ := list_image_lift l f
    (fun p : Piece X A => (globalMap X A p.1).hom p.2)
    (fun p : Piece X A => p.1 ∈ L) hLift
  refine ⟨k,hk,hks.trans ?_⟩
  calc
    (l.map f).sum = (globalMap X A W).hom
        ((l.map (fun p => (globalMap ↥W A' p.1).hom p.2)).sum) :=
      map_image_sum (GH ↥W A') (GH X A) (globalMap X A W) l
        (fun p => (globalMap ↥W A' p.1).hom p.2)
    _ = (globalMap X A W).hom w := by
      simpa only [globalMap] using congrArg (globalMap X A W).hom hls

/-- Every class is a finite sum from SAME original members of any nonempty
actual open cover. Its H1 hypotheses are derived from genuine neighborhood
geometry, and its finite support is supplied by the actual quotient chains. -/
theorem actual_open_cover_relative_h2_generation_of_basis :
    ∀ (X : Type u) [TopologicalSpace X] (A : Set X)
      (hA : IsOpen A)
      (hB : ∀ (x : X) (O : Set X), IsOpen O → x ∈ O →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
          ContractibleSpace ↥U ∧ PathConnectedSpace ↥(A ∩ U))
      (F : Set (Set X)) (hF : F.Nonempty)
      (hopen : ∀ B ∈ F, IsOpen B) (hcover : ⋃₀ F = Set.univ)
      (z : ((actualSingularPair X A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)),
      ∃ l : List (Σ B : Set X,
          ((actualSubsetSourcePair X B A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)),
        (∀ p ∈ l, p.1 ∈ F) ∧
        (l.map (fun p => (SSetPair.homologyMap (actualSubsetPairMap X p.1 A)
          integerCoefficient.{u} 2).hom p.2)).sum = z := by
  intro X _ A hA hB F hF hopen hcover z
  classical
  obtain ⟨L,hne,hLF,w,hw⟩ :=
    actual_relative_h2_finite_open_union_localization X A F hF hopen hcover z
  let W : Set X := ⋃₀ (fun B : Set X => B ∈ L)
  have hW : IsOpen W := isOpen_sUnion (fun B hBL => hopen B (hLF B hBL))
  have hBW : ∀ B ∈ L, B ⊆ W := by
    intro B hBL x hxB
    exact Set.mem_sUnion.mpr ⟨B,hBL,hxB⟩
  obtain ⟨l,hl,hls⟩ := finite_localized_generation X A hA hB W hW L hne
    (fun B hBL => hopen B (hLF B hBL)) hBW rfl w
  exact ⟨l,fun p hp => hLF p.1 (hl p hp),hls.trans hw⟩

/-- ALL original broad witnesses, SAME original P and every actual open V
supply the genuine basis. The output uses only original cover members,
original integer H2 classes and original inclusion-induced homology maps. -/
theorem ball_safe_packet_actual_open_cover_relative_h2_generation :
    ∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
      (c : Plane ≃L[ℝ] ℂ)
      (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w)
      (V : Set SphereChart.E4) (hV : IsOpen V)
      (F : Set (Set (ULift.{u} ↥V))) (hF : F.Nonempty)
      (hopen : ∀ B ∈ F, IsOpen B) (hcover : ⋃₀ F = Set.univ)
      (z : ((actualSingularPair (ULift.{u} ↥V)
        (fun v : ULift.{u} ↥V => v.down.val ∉ P.K)).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)),
      ∃ l : List (Σ B : Set (ULift.{u} ↥V),
          ((actualSubsetSourcePair (ULift.{u} ↥V) B
            (fun v : ULift.{u} ↥V => v.down.val ∉ P.K)).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)),
        (∀ p ∈ l, p.1 ∈ F) ∧
        (l.map (fun p => (SSetPair.homologyMap
          (actualSubsetPairMap (ULift.{u} ↥V) p.1
            (fun v : ULift.{u} ↥V => v.down.val ∉ P.K))
          integerCoefficient.{u} 2).hom p.2)).sum = z := by
  intro e c m hm h2 w P V hV F hF hopen hcover z
  have hK : IsClosed P.K := ball_safe_packet_actual_closed_K m hm h2 w P
  have hCharts := ball_safe_packet_actual_wholeK_normalCharts e m hm h2 w P
  exact actual_open_cover_relative_h2_generation_of_basis
    (ULift.{u} ↥V) (fun v : ULift.{u} ↥V => v.down.val ∉ P.K)
    (actual_liftedComplement_isOpen P.K hK V)
    (actualPuncturedContractibleBasisA c P.K hK hCharts V hV)
    F hF hopen hcover z

end KnotHolonomy.ProofExecution20261021.Task0304ActualOpenCoverRelativeH2Generation
