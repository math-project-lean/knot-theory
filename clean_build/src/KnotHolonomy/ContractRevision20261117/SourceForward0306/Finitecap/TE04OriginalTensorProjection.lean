import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalAD07Kernel

/-! Exact source-only CP016: actual p⊗p on TE03's existing graded direct
sum with the literal signed differential. No new tensor model. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct DirectSum

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

def originalTensorPBlock (X Y : TopCat.{0}) (p q : ℕ) :
    awTarget X Y p q →ₗ[ℚ] awTarget X Y p q :=
  TensorProduct.map ((originalAD07P X).f p).hom ((originalAD07P Y).f q).hom

def originalTensorPTotal (X Y : TopCat.{0}) (n : ℕ) :
    awTotal X Y n ⟶ awTotal X Y n :=
  ModuleCat.ofHom (DirectSum.toModule ℚ (Bidegree n) (awTotal X Y n)
    (fun b : Bidegree n => (awTotalInclusion X Y n b).comp
      (originalTensorPBlock X Y b.1.1 b.1.2)))

theorem originalTensorPTotal_inclusion (X Y : TopCat.{0}) (n : ℕ)
    (b : Bidegree n) (z : awSummand X Y b) :
    originalTensorPTotal X Y n (awTotalInclusion X Y n b z) =
      awTotalInclusion X Y n b (originalTensorPBlock X Y b.1.1 b.1.2 z) := by
  exact DirectSum.toModule_lof ℚ b z

theorem originalTensorPTotal_component (X Y : TopCat.{0}) (n : ℕ)
    (b : Bidegree n) (z : awTotal X Y n) :
    awTotalComponent X Y n b (originalTensorPTotal X Y n z) =
      originalTensorPBlock X Y b.1.1 b.1.2 (awTotalComponent X Y n b z) := by
  have h :
      (awTotalComponent X Y n b).comp (originalTensorPTotal X Y n).hom =
        (originalTensorPBlock X Y b.1.1 b.1.2).comp (awTotalComponent X Y n b) := by
    apply DirectSum.linearMap_ext ℚ
    intro c
    apply LinearMap.ext
    intro u
    change awTotalComponent X Y n b
      (originalTensorPTotal X Y n (awTotalInclusion X Y n c u)) =
        originalTensorPBlock X Y b.1.1 b.1.2 (awTotalComponent X Y n b (awTotalInclusion X Y n c u))
    rw [originalTensorPTotal_inclusion]
    by_cases hcb : c = b
    · subst c
      rw [awTotalComponent_inclusion_same, awTotalComponent_inclusion_same]
    · rw [awTotalComponent_inclusion_other X Y n c b hcb,
        awTotalComponent_inclusion_other X Y n c b hcb, map_zero]
  exact congrArg (fun M : awTotal X Y n →ₗ[ℚ] awSummand X Y b => M z) h

private theorem originalAD07P_boundary (X : TopCat.{0}) (n : ℕ)
    (z : (chainComplexQ X).X (n + 1)) :
    (chainComplexQ X).d (n + 1) n ((originalAD07P X).f (n + 1) z) =
      (originalAD07P X).f n ((chainComplexQ X).d (n + 1) n z) :=
  congrArg (fun M : (chainComplexQ X).X (n + 1) ⟶ (chainComplexQ X).X n => M z)
    ((originalAD07P X).comm (n + 1) n)

private theorem originalTensorPBlock_left (X Y : TopCat.{0}) (p q : ℕ)
    (z : awTarget X Y (p + 1) q) :
    leftTensorBoundary X Y p q (originalTensorPBlock X Y (p + 1) q z) =
      originalTensorPBlock X Y p q (leftTensorBoundary X Y p q z) := by
  have h : (leftTensorBoundary X Y p q).hom.comp (originalTensorPBlock X Y (p + 1) q) =
      (originalTensorPBlock X Y p q).comp (leftTensorBoundary X Y p q).hom := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, originalTensorPBlock, leftTensorBoundary,
      ModuleCat.hom_ofHom, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [originalAD07P_boundary]
  exact congrArg (fun M : awTarget X Y (p + 1) q →ₗ[ℚ] awTarget X Y p q => M z) h

private theorem originalTensorPBlock_right (X Y : TopCat.{0}) (p q : ℕ)
    (z : awTarget X Y p (q + 1)) :
    rightTensorBoundary X Y p q (originalTensorPBlock X Y p (q + 1) z) =
      originalTensorPBlock X Y p q (rightTensorBoundary X Y p q z) := by
  have h : (rightTensorBoundary X Y p q).hom.comp (originalTensorPBlock X Y p (q + 1)) =
      (originalTensorPBlock X Y p q).comp (rightTensorBoundary X Y p q).hom := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, originalTensorPBlock, rightTensorBoundary,
      ModuleCat.hom_ofHom, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [originalAD07P_boundary]
  exact congrArg (fun M : awTarget X Y p (q + 1) →ₗ[ℚ] awTarget X Y p q => M z) h

set_option maxHeartbeats 360000 in
theorem originalTensorPTotal_commutes (X Y : TopCat.{0}) (n : ℕ) :
    originalTensorPTotal X Y (n + 1) ≫ awTotalBoundary X Y n =
      awTotalBoundary X Y n ≫ originalTensorPTotal X Y n := by
  apply ModuleCat.hom_ext
  change (awTotalBoundary X Y n).hom.comp (originalTensorPTotal X Y (n + 1)).hom =
    (originalTensorPTotal X Y n).hom.comp (awTotalBoundary X Y n).hom
  apply DirectSum.linearMap_ext ℚ
  intro b
  apply LinearMap.ext
  intro z
  change awTotalBoundary X Y n (originalTensorPTotal X Y (n + 1)
      (awTotalInclusion X Y (n + 1) b z)) =
    originalTensorPTotal X Y n (awTotalBoundary X Y n (awTotalInclusion X Y (n + 1) b z))
  rw [originalTensorPTotal_inclusion]
  obtain ⟨⟨p,q⟩, h⟩ := b
  change p + q = n + 1 at h
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      have hn : n = q := by omega
      subst n
      erw [awTotalBoundary_inclusion_rightOnly, awTotalBoundary_inclusion_rightOnly]
      erw [originalTensorPTotal_inclusion, originalTensorPBlock_right]
  | succ p =>
    cases q with
    | zero =>
      have hn : n = p := by omega
      subst n
      erw [awTotalBoundary_inclusion_leftOnly, awTotalBoundary_inclusion_leftOnly]
      let b : Bidegree p := ⟨(p,0), rfl⟩
      let I := awTotalInclusion X Y p b
      let D := leftTensorBoundary X Y p 0
      change I (D (originalTensorPBlock X Y (p + 1) 0 z)) =
        originalTensorPTotal X Y p (I (D z))
      exact (congrArg I (originalTensorPBlock_left X Y p 0 z)).trans
        (originalTensorPTotal_inclusion X Y p b (D z)).symm
    | succ q =>
      have hn : n = p + q + 1 := by omega
      subst n
      erw [awTotalBoundary_inclusion_both, awTotalBoundary_inclusion_both]
      let bL : Bidegree (p + q + 1) := ⟨(p,q + 1), rfl⟩
      let bR : Bidegree (p + q + 1) := ⟨(p + 1,q), by omega⟩
      let I := awTotalInclusion X Y (p + q + 1) bL
      let J := awTotalInclusion X Y (p + q + 1) bR
      let D := leftTensorBoundary X Y p (q + 1)
      let E := rightTensorBoundary X Y (p + 1) q
      let sgn := (-1 : ℤ)^(p + 1)
      let P := originalTensorPTotal X Y (p + q + 1)
      change I (D (originalTensorPBlock X Y (p + 1) (q + 1) z)) +
        sgn • J (E (originalTensorPBlock X Y (p + 1) (q + 1) z)) =
        P (I (D z) + sgn • J (E z))
      calc
        _ = I (originalTensorPBlock X Y p (q + 1) (D z)) +
            sgn • J (originalTensorPBlock X Y (p + 1) q (E z)) :=
          congrArg₂ (· + ·) (congrArg I (originalTensorPBlock_left X Y p (q + 1) z))
            (congrArg (fun u => sgn • J u) (originalTensorPBlock_right X Y (p + 1) q z))
        _ = P (I (D z)) + sgn • P (J (E z)) :=
          congrArg₂ (· + ·) (originalTensorPTotal_inclusion X Y (p + q + 1) bL (D z)).symm
            (congrArg (fun v : awTotal X Y (p + q + 1) => sgn • v)
              (originalTensorPTotal_inclusion X Y (p + q + 1) bR (E z)).symm)
        _ = _ := by exact ((P.hom.map_add _ _).trans
          (congrArg (fun v : awTotal X Y (p + q + 1) => P (I (D z)) + v)
            (map_zsmul P.hom sgn (J (E z))))).symm

def originalTensorP (X Y : TopCat.{0}) : awTotalComplex X Y ⟶ awTotalComplex X Y :=
  ChainComplex.ofHom (originalTensorPTotal X Y) (by
    intro n
    rw [awTotalComplex_d]
    exact originalTensorPTotal_commutes X Y n)

private theorem originalTensorPBlock_idempotent (X Y : TopCat.{0}) (p q : ℕ)
    (z : awTarget X Y p q) :
    originalTensorPBlock X Y p q (originalTensorPBlock X Y p q z) =
      originalTensorPBlock X Y p q z := by
  have hf (Z : TopCat.{0}) (j : ℕ) (a : (chainComplexQ Z).X j) :
      (originalAD07P Z).f j ((originalAD07P Z).f j a) = (originalAD07P Z).f j a :=
    congrArg (fun M : chainComplexQ Z ⟶ chainComplexQ Z => M.f j a)
      (AD07.actual.p_idempotent (TopCat.toSSet.obj Z))
  have h : (originalTensorPBlock X Y p q).comp (originalTensorPBlock X Y p q) =
      originalTensorPBlock X Y p q := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, originalTensorPBlock, TensorProduct.map_tmul, hf]
  exact congrArg (fun M : awTarget X Y p q →ₗ[ℚ] awTarget X Y p q => M z) h

theorem originalTensorP_idempotent (X Y : TopCat.{0}) :
    originalTensorP X Y ≫ originalTensorP X Y = originalTensorP X Y := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply DFinsupp.ext
  intro b
  change awTotalComponent X Y n b
    (originalTensorPTotal X Y n (originalTensorPTotal X Y n z)) =
    awTotalComponent X Y n b (originalTensorPTotal X Y n z)
  let B := originalTensorPBlock X Y b.1.1 b.1.2
  let c := awTotalComponent X Y n b
  let P := originalTensorPTotal X Y n
  have h (v : awTotal X Y n) : c (P v) = B (c v) :=
    originalTensorPTotal_component X Y n b v
  change c (P (P z)) = c (P z)
  calc
    _ = B (c (P z)) := h (P z)
    _ = B (B (c z)) := congrArg B (h z)
    _ = B (c z) := originalTensorPBlock_idempotent X Y b.1.1 b.1.2 (c z)
    _ = _ := (h z).symm

#print axioms originalTensorP
#print axioms originalTensorP_idempotent
#print axioms originalTensorPTotal_inclusion

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
