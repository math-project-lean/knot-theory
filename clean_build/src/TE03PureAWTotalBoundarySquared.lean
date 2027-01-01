import TE03PureAWTotalBoundaryMap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped DirectSum TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

private abbrev factorDifferential (X : TopCat.{0}) (p : ℕ) :
    (chainComplexQ X).X (p + 1) →ₗ[ℚ] (chainComplexQ X).X p :=
  ((chainComplexQ X).d (p + 1) p).hom

private theorem factorDifferential_sq (X : TopCat.{0}) (p : ℕ) :
    (factorDifferential X p).comp (factorDifferential X (p + 1)) = 0 :=
  congrArg
    (fun f : (chainComplexQ X).X (p + 2) ⟶ (chainComplexQ X).X p => f.hom)
    ((chainComplexQ X).d_comp_d (p + 2) (p + 1) p)

private theorem tensorMap_comp_aux {A B C U V W : Type}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    [Module ℚ A] [Module ℚ B] [Module ℚ C] [Module ℚ U] [Module ℚ V] [Module ℚ W]
    (f₁ : A →ₗ[ℚ] B) (f₂ : B →ₗ[ℚ] C) (g₁ : U →ₗ[ℚ] V) (g₂ : V →ₗ[ℚ] W) :
    (TensorProduct.map f₂ g₂).comp (TensorProduct.map f₁ g₁) =
      TensorProduct.map (f₂.comp f₁) (g₂.comp g₁) := by
  rw [TensorProduct.map_comp]

private theorem leftLeftAt (X Y : TopCat.{0}) (p q : ℕ)
    (z : awTarget X Y (p + 2) q) :
    (leftTensorBoundary X Y p q).hom ((leftTensorBoundary X Y (p + 1) q).hom z) = 0 := by
  let I : (chainComplexQ Y).X q →ₗ[ℚ] (chainComplexQ Y).X q := LinearMap.id
  change ((TensorProduct.map (factorDifferential X p) I).comp
    (TensorProduct.map (factorDifferential X (p + 1)) I)) z = 0
  simp only [tensorMap_comp_aux, factorDifferential_sq, TensorProduct.map_zero_left,
    LinearMap.zero_apply]

private theorem rightRightAt (X Y : TopCat.{0}) (p q : ℕ)
    (z : awTarget X Y p (q + 2)) :
    (rightTensorBoundary X Y p q).hom ((rightTensorBoundary X Y p (q + 1)).hom z) = 0 := by
  let I : (chainComplexQ X).X p →ₗ[ℚ] (chainComplexQ X).X p := LinearMap.id
  change ((TensorProduct.map I (factorDifferential Y q)).comp
    (TensorProduct.map I (factorDifferential Y (q + 1)))) z = 0
  simp only [tensorMap_comp_aux, factorDifferential_sq, TensorProduct.map_zero_right,
    LinearMap.zero_apply]

private theorem mixedTensorAt (X Y : TopCat.{0}) (p q : ℕ)
    (z : awTarget X Y (p + 1) (q + 1)) :
    (leftTensorBoundary X Y p q).hom ((rightTensorBoundary X Y (p + 1) q).hom z) =
      (rightTensorBoundary X Y p q).hom ((leftTensorBoundary X Y p (q + 1)).hom z) := by
  change ((TensorProduct.map (factorDifferential X p)
        (LinearMap.id : (chainComplexQ Y).X q →ₗ[ℚ] (chainComplexQ Y).X q)).comp
      (TensorProduct.map
        (LinearMap.id : (chainComplexQ X).X (p + 1) →ₗ[ℚ] (chainComplexQ X).X (p + 1))
        (factorDifferential Y q))) z =
    ((TensorProduct.map
        (LinearMap.id : (chainComplexQ X).X p →ₗ[ℚ] (chainComplexQ X).X p)
        (factorDifferential Y q)).comp
      (TensorProduct.map (factorDifferential X p)
        (LinearMap.id : (chainComplexQ Y).X (q + 1) →ₗ[ℚ] (chainComplexQ Y).X (q + 1)))) z
  simp only [tensorMap_comp_aux, LinearMap.comp_id, LinearMap.id_comp]

private theorem mixedSourceIndex {n : ℕ} (b : Bidegree n) :
    rightSourceIndex (leftSourceIndex b) = leftSourceIndex (rightSourceIndex b) := by
  apply Subtype.ext
  rfl

private theorem componentHEq (X Y : TopCat.{0}) (n : ℕ) {i j : Bidegree n}
    (h : i = j) (z : awTotal X Y n) :
    HEq (awTotalComponent X Y n i z) (awTotalComponent X Y n j z) := by
  subst j
  exact HEq.rfl

/-- The actual double boundary in each target coordinate vanishes.
The pure terms are zero by the original factor differentials, and the
mixed terms come from one source with opposite Koszul signs. -/
theorem awTotalBoundary_sq_component (X Y : TopCat.{0}) (n : ℕ)
    (b : Bidegree n) (z : awTotal X Y (n + 2)) :
    awTotalComponent X Y n b (awTotalBoundary X Y n (awTotalBoundary X Y (n + 1) z)) = 0 := by
  have component (m : ℕ) (i : Bidegree m) (w : awTotal X Y (m + 1)) :
      awTotalComponent X Y m i (awTotalBoundary X Y m w) =
        (leftTensorBoundary X Y i.1.1 i.1.2).hom
            (awTotalComponent X Y (m + 1) (leftSourceIndex i) w) +
          ((-1 : ℤ)^i.1.1) • (rightTensorBoundary X Y i.1.1 i.1.2).hom
            (awTotalComponent X Y (m + 1) (rightSourceIndex i) w) :=
    awTotalBoundary_component X Y m i w
  rw [component n b (awTotalBoundary X Y (n + 1) z),
    component (n + 1) (leftSourceIndex b) z, component (n + 1) (rightSourceIndex b) z]
  let p := b.1.1
  let q := b.1.2
  let zLL : awTarget X Y (p + 2) q :=
    awTotalComponent X Y (n + 2) (leftSourceIndex (leftSourceIndex b)) z
  let zLR : awTarget X Y (p + 1) (q + 1) :=
    awTotalComponent X Y (n + 2) (rightSourceIndex (leftSourceIndex b)) z
  let zRL : awTarget X Y (p + 1) (q + 1) :=
    awTotalComponent X Y (n + 2) (leftSourceIndex (rightSourceIndex b)) z
  let zRR : awTarget X Y p (q + 2) :=
    awTotalComponent X Y (n + 2) (rightSourceIndex (rightSourceIndex b)) z
  have hm : zLR = zRL :=
    eq_of_heq (componentHEq X Y (n + 2) (mixedSourceIndex b) z)
  change (leftTensorBoundary X Y p q).hom
      ((leftTensorBoundary X Y (p + 1) q).hom zLL +
        ((-1 : ℤ)^(p + 1)) • (rightTensorBoundary X Y (p + 1) q).hom zLR) +
    ((-1 : ℤ)^p) • (rightTensorBoundary X Y p q).hom
      ((leftTensorBoundary X Y p (q + 1)).hom zRL +
        ((-1 : ℤ)^p) • (rightTensorBoundary X Y p (q + 1)).hom zRR) = 0
  simp only [map_add, map_zsmul]
  rw [leftLeftAt X Y p q zLL, rightRightAt X Y p q zRR]
  have hmix :
      (rightTensorBoundary X Y p q).hom ((leftTensorBoundary X Y p (q + 1)).hom zRL) =
      (leftTensorBoundary X Y p q).hom ((rightTensorBoundary X Y (p + 1) q).hom zLR) :=
    (congrArg (fun u : awTarget X Y (p + 1) (q + 1) =>
      (rightTensorBoundary X Y p q).hom ((leftTensorBoundary X Y p (q + 1)).hom u))
        hm.symm).trans (mixedTensorAt X Y p q zLR).symm
  rw [hmix]
  simp only [smul_zero, add_zero, zero_add, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

/-- The two consecutive original total tensor boundaries compose to zero. -/
theorem awTotalBoundary_sq (X Y : TopCat.{0}) (n : ℕ) :
    awTotalBoundary X Y (n + 1) ≫ awTotalBoundary X Y n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply DFinsupp.ext
  intro b
  change awTotalComponent X Y n b (awTotalBoundary X Y n (awTotalBoundary X Y (n + 1) z)) = 0
  exact awTotalBoundary_sq_component X Y n b z

#print axioms awTotalBoundary_sq_component
#print axioms awTotalBoundary_sq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
