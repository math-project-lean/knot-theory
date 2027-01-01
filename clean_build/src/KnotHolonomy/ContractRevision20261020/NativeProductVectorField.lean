import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! Literal product vector fields and their original manifold Lie brackets.
The proof uses the genuine product charts and their genuine invertible
derivatives. In particular the mixed bracket is supplied, rather than
assumed when restricting the original connection to an end slice. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeProductVectorField

section Linear
variable {E F E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

theorem inverse_prodMap_apply (A : E →L[ℝ] E') (B : F →L[ℝ] F')
    (hA : A.IsInvertible) (hB : B.IsInvertible) (x : E') (y : F') :
    (A.prodMap B).inverse (x,y) = (A.inverse x,B.inverse y) := by
  rcases hA with ⟨A,rfl⟩
  rcases hB with ⟨B,rfl⟩
  change (A.prodCongr B).toContinuousLinearMap.inverse (x,y) = _
  simp only [ContinuousLinearMap.inverse_equiv]
  rfl

/-- The Fréchet derivative of a literal product has no cross terms. -/
theorem lieBracket_prodMap (X Y : E → E) (U V : F → F) (p : E × F)
    (hX : DifferentiableAt ℝ X p.1) (hY : DifferentiableAt ℝ Y p.1)
    (hU : DifferentiableAt ℝ U p.2) (hV : DifferentiableAt ℝ V p.2) :
    VectorField.lieBracket ℝ (Prod.map X U) (Prod.map Y V) p =
      (VectorField.lieBracket ℝ X Y p.1,VectorField.lieBracket ℝ U V p.2) := by
  have hXU := hX.hasFDerivAt.prodMap (p := p) hU.hasFDerivAt
  have hYV := hY.hasFDerivAt.prodMap (p := p) hV.hasFDerivAt
  simp only [VectorField.lieBracket,hXU.fderiv,hYV.fderiv]
  rfl

end Linear

section Manifold
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold J ∞ N]

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- Pullback by an actual product map factors through the actual two
derivatives, when their invertibility has genuinely been supplied. -/
theorem mpullback_prodMap_from_models
    (f : E → M) (g : F → N)
    (X : (x : M) → TangentSpace I x) (U : (y : N) → TangentSpace J y)
    (p : E × F)
    (hf : MDifferentiableAt 𝓘(ℝ,E) I f p.1)
    (hg : MDifferentiableAt 𝓘(ℝ,F) J g p.2)
    (hfi : (mfderiv 𝓘(ℝ,E) I f p.1).IsInvertible)
    (hgi : (mfderiv 𝓘(ℝ,F) J g p.2).IsInvertible) :
    VectorField.mpullback 𝓘(ℝ,E × F) (I.prod J) (Prod.map f g)
        (fun q => (X q.1,U q.2)) p =
      (VectorField.mpullback 𝓘(ℝ,E) I f X p.1,
       VectorField.mpullback 𝓘(ℝ,F) J g U p.2) := by
  have hd : mfderiv 𝓘(ℝ,E × F) (I.prod J) (Prod.map f g) p =
      (mfderiv 𝓘(ℝ,E) I f p.1).prodMap (mfderiv 𝓘(ℝ,F) J g p.2) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact mfderiv_prodMap hf hg
  change (mfderiv 𝓘(ℝ,E × F) (I.prod J) (Prod.map f g) p).inverse
      (X (f p.1),U (g p.2)) =
    ((mfderiv 𝓘(ℝ,E) I f p.1).inverse (X (f p.1)),
     (mfderiv 𝓘(ℝ,F) J g p.2).inverse (U (g p.2)))
  rw [hd]
  exact inverse_prodMap_apply (E := E) (F := F) (E' := E) (F' := F) _ _ hfi hgi _ _

/-- The literal coordinate field used in mathlib's definition of the
original manifold bracket. -/
def nativeChartField (x : M) (X : (y : M) → TangentSpace I y) : E → E :=
  VectorField.mpullbackWithin 𝓘(ℝ,E) I (extChartAt I x).symm X (range I)

variable [I.Boundaryless] [J.Boundaryless]

theorem nativeChartField_differentiableAt (x : M)
    (X : (y : M) → TangentSpace I y)
    (hX : MDifferentiableAt I I.tangent
      (fun y => (⟨y,X y⟩ : TangentBundle I M)) x) :
    DifferentiableAt ℝ (nativeChartField I x X) (extChartAt I x x) := by
  have h : MDifferentiableWithinAt I I.tangent
      (fun y => (⟨y,X y⟩ : TangentBundle I M)) univ x := hX.mdifferentiableWithinAt
  simpa only [nativeChartField,ModelWithCorners.Boundaryless.range_eq_univ,
    preimage_univ,univ_inter,differentiableWithinAt_univ] using
    h.differentiableWithinAt_mpullbackWithin_vectorField

theorem mlieBracket_eq_nativeChartField (X Y : (x : M) → TangentSpace I x) (x : M) :
    VectorField.mlieBracket I X Y x =
      VectorField.lieBracket ℝ (nativeChartField I x X) (nativeChartField I x Y)
        (extChartAt I x x) := by
  rw [VectorField.mlieBracket,VectorField.mlieBracketWithin_apply,
    mfderiv_extChartAt_self,ContinuousLinearMap.inverse_id]
  simp only [preimage_univ,ModelWithCorners.Boundaryless.range_eq_univ,univ_inter,
    VectorField.lieBracketWithin_univ,nativeChartField]
  rfl

/-- On the actual product chart target, the actual coordinate field is
the literal product of the component coordinate fields. -/
theorem nativeChartField_prod_eventuallyEq
    (X : (x : M) → TangentSpace I x) (U : (y : N) → TangentSpace J y) (p : M × N) :
    nativeChartField (I.prod J) p (fun q => (X q.1,U q.2)) =ᶠ[
      𝓝 (extChartAt I p.1 p.1,extChartAt J p.2 p.2)]
      Prod.map (nativeChartField I p.1 X) (nativeChartField J p.2 U) := by
  filter_upwards [continuousAt_fst (extChartAt_target_mem_nhds (I := I) p.1),
    continuousAt_snd (extChartAt_target_mem_nhds (I := J) p.2)] with z hz hz'
  have hf : MDifferentiableAt 𝓘(ℝ,E) I (extChartAt I p.1).symm z.1 := by
    simpa only [ModelWithCorners.Boundaryless.range_eq_univ,
      mdifferentiableWithinAt_univ] using mdifferentiableWithinAt_extChartAt_symm hz
  have hg : MDifferentiableAt 𝓘(ℝ,F) J (extChartAt J p.2).symm z.2 := by
    simpa only [ModelWithCorners.Boundaryless.range_eq_univ,
      mdifferentiableWithinAt_univ] using mdifferentiableWithinAt_extChartAt_symm hz'
  have hfi : (mfderiv 𝓘(ℝ,E) I (extChartAt I p.1).symm z.1).IsInvertible := by
    simpa only [ModelWithCorners.Boundaryless.range_eq_univ,mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hz
  have hgi : (mfderiv 𝓘(ℝ,F) J (extChartAt J p.2).symm z.2).IsInvertible := by
    simpa only [ModelWithCorners.Boundaryless.range_eq_univ,mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hz'
  simp only [nativeChartField,ModelWithCorners.Boundaryless.range_eq_univ,
    VectorField.mpullbackWithin_univ]
  rw [extChartAt_prod]
  change VectorField.mpullback 𝓘(ℝ,E × F) (I.prod J)
      (Prod.map (extChartAt I p.1).symm (extChartAt J p.2).symm)
      (fun q => (X q.1,U q.2)) z = _
  exact mpullback_prodMap_from_models I J _ _ X U z hf hg hfi hgi

/-- The full original manifold bracket of literal product fields. This
includes both same-factor brackets and all mixed brackets. -/
theorem mlieBracket_product
    (X Y : (x : M) → TangentSpace I x)
    (U V : (y : N) → TangentSpace J y) (p : M × N)
    (hX : MDifferentiableAt I I.tangent
      (fun x => (⟨x,X x⟩ : TangentBundle I M)) p.1)
    (hY : MDifferentiableAt I I.tangent
      (fun x => (⟨x,Y x⟩ : TangentBundle I M)) p.1)
    (hU : MDifferentiableAt J J.tangent
      (fun y => (⟨y,U y⟩ : TangentBundle J N)) p.2)
    (hV : MDifferentiableAt J J.tangent
      (fun y => (⟨y,V y⟩ : TangentBundle J N)) p.2) :
    VectorField.mlieBracket (I.prod J) (fun q => (X q.1,U q.2))
        (fun q => (Y q.1,V q.2)) p =
      (VectorField.mlieBracket I X Y p.1,VectorField.mlieBracket J U V p.2) := by
  have hp : extChartAt (I.prod J) p p =
      (extChartAt I p.1 p.1,extChartAt J p.2 p.2) := by
    exact congrArg (fun e : PartialEquiv (M × N) (E × F) => e p)
      (extChartAt_prod (I := I) (I' := J) p)
  rw [mlieBracket_eq_nativeChartField,mlieBracket_eq_nativeChartField,
    mlieBracket_eq_nativeChartField,hp]
  rw [(nativeChartField_prod_eventuallyEq I J X U p).lieBracket_vectorField_eq
    (nativeChartField_prod_eventuallyEq I J Y V p)]
  exact lieBracket_prodMap _ _ _ _ _
    (nativeChartField_differentiableAt I p.1 X hX)
    (nativeChartField_differentiableAt I p.1 Y hY)
    (nativeChartField_differentiableAt J p.2 U hU)
    (nativeChartField_differentiableAt J p.2 V hV)

theorem mlieBracket_left_lift
    (X Y : (x : M) → TangentSpace I x) (p : M × N)
    (hX : MDifferentiableAt I I.tangent
      (fun x => (⟨x,X x⟩ : TangentBundle I M)) p.1)
    (hY : MDifferentiableAt I I.tangent
      (fun x => (⟨x,Y x⟩ : TangentBundle I M)) p.1) :
    VectorField.mlieBracket (I.prod J) (fun q => (X q.1,0))
        (fun q => (Y q.1,0)) p = (VectorField.mlieBracket I X Y p.1,0) := by
  have h0 : MDifferentiableAt J J.tangent
      (fun y => (⟨y,(0 : TangentSpace J y)⟩ : TangentBundle J N)) p.2 :=
    (Bundle.mdifferentiable_zeroSection (IB := J) ℝ (TangentSpace J)) p.2
  simpa only [VectorField.mlieBracket_zero_left,Pi.zero_apply] using
    mlieBracket_product I J X Y (0 : (y : N) → TangentSpace J y)
      (0 : (y : N) → TangentSpace J y) p hX hY h0 h0

theorem mlieBracket_mixed_lift
    (X : (x : M) → TangentSpace I x) (U : (y : N) → TangentSpace J y) (p : M × N)
    (hX : MDifferentiableAt I I.tangent
      (fun x => (⟨x,X x⟩ : TangentBundle I M)) p.1)
    (hU : MDifferentiableAt J J.tangent
      (fun y => (⟨y,U y⟩ : TangentBundle J N)) p.2) :
    VectorField.mlieBracket (I.prod J) (fun q => (X q.1,0))
        (fun q => (0,U q.2)) p = 0 := by
  have h0M : MDifferentiableAt I I.tangent
      (fun x => (⟨x,(0 : TangentSpace I x)⟩ : TangentBundle I M)) p.1 :=
    (Bundle.mdifferentiable_zeroSection (IB := I) ℝ (TangentSpace I)) p.1
  have h0N : MDifferentiableAt J J.tangent
      (fun y => (⟨y,(0 : TangentSpace J y)⟩ : TangentBundle J N)) p.2 :=
    (Bundle.mdifferentiable_zeroSection (IB := J) ℝ (TangentSpace J)) p.2
  change VectorField.mlieBracket (I.prod J) (fun q => (X q.1,0))
    (fun q => (0,U q.2)) p = ((0 : TangentSpace I p.1),(0 : TangentSpace J p.2))
  simpa only [VectorField.mlieBracket_zero_right,VectorField.mlieBracket_zero_left,
    Pi.zero_apply] using
    mlieBracket_product I J X (0 : (x : M) → TangentSpace I x)
      (0 : (y : N) → TangentSpace J y) U p hX h0M h0N hU

end Manifold

#print axioms mlieBracket_product
#print axioms mlieBracket_left_lift
#print axioms mlieBracket_mixed_lift

end KnotHolonomy.ContractRevision20261020.NativeProductVectorField
