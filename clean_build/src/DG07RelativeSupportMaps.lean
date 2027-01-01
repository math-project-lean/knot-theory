import DG07SupportCochainLift

/-! Literal relative cochain maps for support pullback and enlargement.
All forget maps commute as chain maps, before passing to cohomology. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open SC20Actual SC22 SC24

def relativePullback {P Q : SSetPair.{0}} (f : P ⟶ Q) (k : ℕ)
    (a : RelativeCochain Q k) : RelativeCochain P k :=
  (SSetPair.chainComplexMap f rationalCoeff).f k ≫ a

theorem relativePullback_forget {P Q : SSetPair.{0}} (f : P ⟶ Q) (k : ℕ)
    (a : RelativeCochain Q k) :
    relativeForget P k (relativePullback f k a) =
      cochainPullback f.right k (relativeForget Q k a) := by
  have h := congrArg (fun t => t.f k)
    (SSetPair.chainComplexπ_naturality rationalCoeff f)
  change (SSet.chainComplexMap f.right rationalCoeff).f k ≫
      (Q.chainComplexπ rationalCoeff).f k =
    (P.chainComplexπ rationalCoeff).f k ≫
      (SSetPair.chainComplexMap f rationalCoeff).f k at h
  change (P.chainComplexπ rationalCoeff).f k ≫
    ((SSetPair.chainComplexMap f rationalCoeff).f k ≫ a) =
      (SSet.chainComplexMap f.right rationalCoeff).f k ≫
        ((Q.chainComplexπ rationalCoeff).f k ≫ a)
  rw [← Category.assoc,← h,Category.assoc]

theorem relativePullback_closed {P Q : SSetPair.{0}} (f : P ⟶ Q) (k : ℕ)
    (a : RelativeCochain Q k) (ha : relativeCochainD Q k a = 0) :
    relativeCochainD P k (relativePullback f k a) = 0 := by
  change (Q.chainComplex rationalCoeff).d (k+1) k ≫ a = 0 at ha
  change (P.chainComplex rationalCoeff).d (k+1) k ≫
    (SSetPair.chainComplexMap f rationalCoeff).f k ≫ a = 0
  rw [← Category.assoc,← (SSetPair.chainComplexMap f rationalCoeff).comm (k+1) k,
    Category.assoc,ha,comp_zero]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def supportPullbackPairMap (f : C(X,Y)) (U : Set Y) :
    ordinarySubsetPair (f ⁻¹' U) ⟶ ordinarySubsetPair U :=
  TopPair.toSSetPair.map (TopPair.ofSubsetMap (TopCat.ofHom f) (fun _ h => h))

theorem supportPullbackPairMap_right (f : C(X,Y)) (U : Set Y) :
    (supportPullbackPairMap f U).right = TopCat.toSSet.map (TopCat.ofHom f) := rfl

def supportEnlargePairMap (S T : Set Y) (hST : S ⊆ T) :
    ordinarySubsetPair Tᶜ ⟶ ordinarySubsetPair Sᶜ :=
  TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 (TopCat.of Y))
    (show Tᶜ ⊆ Sᶜ from Set.compl_subset_compl.mpr hST))

theorem supportEnlargePairMap_right (S T : Set Y) (hST : S ⊆ T) :
    (supportEnlargePairMap S T hST).right = 𝟙 _ := rfl

theorem supportEnlarge_forget (S T : Set Y) (hST : S ⊆ T) (k : ℕ)
    (a : RelativeCochain (ordinarySubsetPair Sᶜ) k) :
    relativeForget (ordinarySubsetPair Tᶜ) k
      (relativePullback (supportEnlargePairMap S T hST) k a) =
        relativeForget (ordinarySubsetPair Sᶜ) k a := by
  rw [relativePullback_forget,supportEnlargePairMap_right]
  change (((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map (𝟙 _)).f k ≫ _ = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

def supportSubsetPairMap (U V : Set Y) (hUV : U ⊆ V) :
    ordinarySubsetPair U ⟶ ordinarySubsetPair V :=
  TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 (TopCat.of Y)) hUV)

theorem supportSubset_forget (U V : Set Y) (hUV : U ⊆ V) (k : ℕ)
    (a : RelativeCochain (ordinarySubsetPair V) k) :
    relativeForget (ordinarySubsetPair U) k
      (relativePullback (supportSubsetPairMap U V hUV) k a) =
        relativeForget (ordinarySubsetPair V) k a := by
  rw [relativePullback_forget]
  change (((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map (𝟙 _)).f k ≫ _ = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
