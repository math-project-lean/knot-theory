import TE06OriginalShufflePureBoundary

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Convexity
open scoped TensorProduct Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE04.NormalizedProduct TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass

private theorem originalChainPush_identity_apply (X : TopCat.{0}) (k : ℕ)
    (a : (chainComplexQ X).X k) : (originalChainPush (𝟙 X)).f k a = a := by
  have hh : (originalChainPush (𝟙 X)).f k = 𝟙 ((chainComplexQ X).X k) := by
    apply shuffleOriginalChainHom_ext_units
    intro z
    have hz : mapOriginalSimplex (𝟙 X) z = z := by
      apply (TopCat.toSSetObjEquiv X (Opposite.op ⦋k⦌)).injective
      apply ContinuousMap.ext
      intro v
      rw [mapOriginalSimplex_coordinates_apply]
      rfl
    rw [originalChainPush_unit]
    change originalUnit X (mapOriginalSimplex (𝟙 X) z) = originalUnit X z
    exact congrArg (originalUnit X) hz
  exact congrArg (fun f : (chainComplexQ X).X k ⟶ (chainComplexQ X).X k => f a) hh

theorem originalShufflePure_natural {X Y U V : TopCat.{0}}
    (f : X ⟶ U) (g : Y ⟶ V) (r p q : ℕ) (h : p+q=r)
    (a : (chainComplexQ X).X p) (b : (chainComplexQ Y).X q) :
    (originalChainPush (actualProductMap f g)).f r (originalShufflePure X Y r p q h a b) =
      originalShufflePure U V r p q h ((originalChainPush f).f p a) ((originalChainPush g).f q b) := by
  let c : Bidegree r := ⟨(p,q),h⟩
  let z := tensorPureAt X Y r p q h a b
  have hy := congrArg (fun F : awTotal X Y r ⟶ (chainComplexQ (actualProduct U V)).X r => F z)
    (actualShuffleChainMap_chainPush f g r)
  change (originalChainPush (actualProductMap f g)).f r (originalShufflePure X Y r p q h a b) =
    (actualShuffleChainMap U V).f r (originalTotalTensorPush f g r z) at hy
  have hz : originalTotalTensorPush f g r z =
      tensorPureAt U V r p q h ((originalChainPush f).f p a) ((originalChainPush g).f q b) := by
    change originalTotalTensorPush f g r (awTotalInclusion X Y r c (a ⊗ₜ[ℚ] b)) =
      awTotalInclusion U V r c (((originalChainPush f).f p a) ⊗ₜ[ℚ] ((originalChainPush g).f q b))
    rw [originalTotalTensorPush_inclusion]
    change awTotalInclusion U V r c (TensorProduct.map ((originalChainPush f).f p).hom
      ((originalChainPush g).f q).hom (a ⊗ₜ[ℚ] b)) = _
    exact congrArg (awTotalInclusion U V r c) (TensorProduct.map_tmul _ _ _ _)
  exact hy.trans (congrArg (fun t : awTotal U V r => (actualShuffleChainMap U V).f r t) hz)

theorem originalShufflePure_left_puncture (X Y : TopCat.{0}) (x : X) (y : Y)
    (r p q : ℕ) (h : p+q=r) (a : (chainComplexQ X).X p)
    (b : (chainComplexQ Y).X q) (ha : a ∈ originalSubspaceChainSupport X (puncture X x) p) :
    originalShufflePure X Y r p q h a b ∈ originalSubspaceChainSupport
      (actualProduct X Y) (puncture (actualProduct X Y) (x,y)) r := by
  rcases ha with ⟨a',rfl⟩
  let f := originalSubspaceInclusion X (puncture X x)
  refine originalProductPieceSupport_le_productPuncture X Y x y r ?_
  apply le_sup_left (a := originalProductChainImage f (𝟙 Y) r) (b :=
    originalProductChainImage (𝟙 X) (originalSubspaceInclusion Y (puncture Y y)) r)
  refine ⟨originalShufflePure (originalSubspaceTop X (puncture X x)) Y r p q h a' b, ?_⟩
  have he := originalShufflePure_natural f (𝟙 Y) r p q h a' b
  rw [originalChainPush_identity_apply] at he
  exact he

theorem originalShufflePure_right_puncture (X Y : TopCat.{0}) (x : X) (y : Y)
    (r p q : ℕ) (h : p+q=r) (a : (chainComplexQ X).X p)
    (b : (chainComplexQ Y).X q) (hb : b ∈ originalSubspaceChainSupport Y (puncture Y y) q) :
    originalShufflePure X Y r p q h a b ∈ originalSubspaceChainSupport
      (actualProduct X Y) (puncture (actualProduct X Y) (x,y)) r := by
  rcases hb with ⟨b',rfl⟩
  let g := originalSubspaceInclusion Y (puncture Y y)
  refine originalProductPieceSupport_le_productPuncture X Y x y r ?_
  apply le_sup_right (a := originalProductChainImage (originalSubspaceInclusion X (puncture X x)) (𝟙 Y) r)
    (b := originalProductChainImage (𝟙 X) g r)
  refine ⟨originalShufflePure X (originalSubspaceTop Y (puncture Y y)) r p q h a b', ?_⟩
  have he := originalShufflePure_natural (𝟙 X) g r p q h a b'
  rw [originalChainPush_identity_apply] at he
  exact he

#print axioms originalShufflePure_natural
#print axioms originalShufflePure_left_puncture
#print axioms originalShufflePure_right_puncture

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
