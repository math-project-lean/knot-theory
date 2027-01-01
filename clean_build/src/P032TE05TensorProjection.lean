import P032TE05Contraction
import TE03PureAWTotalChain
import TE03PureShuffleTensorBoundaryInclusion

/-! Homology representative projection on the unchanged signed TE03 tensor total. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct DirectSum

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

abbrev originalHomologyP (X : TopCat.{0}) := homologyP (chainComplexQ X)

def homologyTensorPBlock (X Y : TopCat.{0}) (p q : ℕ) :
    awTarget X Y p q →ₗ[ℚ] awTarget X Y p q :=
  TensorProduct.map ((originalHomologyP X).f p).hom ((originalHomologyP Y).f q).hom

def homologyTensorPTotal (X Y : TopCat.{0}) (n : ℕ) :
    awTotal X Y n ⟶ awTotal X Y n :=
  ModuleCat.ofHom (DirectSum.toModule ℚ (Bidegree n) (awTotal X Y n)
    (fun b : Bidegree n => (awTotalInclusion X Y n b).comp
      (homologyTensorPBlock X Y b.1.1 b.1.2)))

theorem homologyTensorPTotal_inclusion (X Y : TopCat.{0}) (n : ℕ)
    (b : Bidegree n) (z : awSummand X Y b) :
    homologyTensorPTotal X Y n (awTotalInclusion X Y n b z) =
      awTotalInclusion X Y n b (homologyTensorPBlock X Y b.1.1 b.1.2 z) := by
  exact DirectSum.toModule_lof ℚ b z

theorem homologyTensorPTotal_component (X Y : TopCat.{0}) (n : ℕ)
    (b : Bidegree n) (z : awTotal X Y n) :
    awTotalComponent X Y n b (homologyTensorPTotal X Y n z) =
      homologyTensorPBlock X Y b.1.1 b.1.2 (awTotalComponent X Y n b z) := by
  have h :
      (awTotalComponent X Y n b).comp (homologyTensorPTotal X Y n).hom =
        (homologyTensorPBlock X Y b.1.1 b.1.2).comp (awTotalComponent X Y n b) := by
    apply DirectSum.linearMap_ext ℚ
    intro c
    apply LinearMap.ext
    intro u
    change awTotalComponent X Y n b
      (homologyTensorPTotal X Y n (awTotalInclusion X Y n c u)) =
        homologyTensorPBlock X Y b.1.1 b.1.2 (awTotalComponent X Y n b (awTotalInclusion X Y n c u))
    rw [homologyTensorPTotal_inclusion]
    by_cases hcb : c = b
    · subst c
      rw [awTotalComponent_inclusion_same, awTotalComponent_inclusion_same]
    · rw [awTotalComponent_inclusion_other X Y n c b hcb,
        awTotalComponent_inclusion_other X Y n c b hcb, map_zero]
  exact congrArg (fun M : awTotal X Y n →ₗ[ℚ] awSummand X Y b => M z) h

private theorem originalHomologyP_boundary (X : TopCat.{0}) (n : ℕ)
    (z : (chainComplexQ X).X (n + 1)) :
    (chainComplexQ X).d (n + 1) n ((originalHomologyP X).f (n + 1) z) =
      (originalHomologyP X).f n ((chainComplexQ X).d (n + 1) n z) :=
  congrArg (fun M : (chainComplexQ X).X (n + 1) ⟶ (chainComplexQ X).X n => M z)
    ((originalHomologyP X).comm (n + 1) n)

private theorem homologyTensorPBlock_left (X Y : TopCat.{0}) (p q : ℕ)
    (z : awTarget X Y (p + 1) q) :
    leftTensorBoundary X Y p q (homologyTensorPBlock X Y (p + 1) q z) =
      homologyTensorPBlock X Y p q (leftTensorBoundary X Y p q z) := by
  have h : (leftTensorBoundary X Y p q).hom.comp (homologyTensorPBlock X Y (p + 1) q) =
      (homologyTensorPBlock X Y p q).comp (leftTensorBoundary X Y p q).hom := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, homologyTensorPBlock, leftTensorBoundary,
      ModuleCat.hom_ofHom, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [originalHomologyP_boundary]
  exact congrArg (fun M : awTarget X Y (p + 1) q →ₗ[ℚ] awTarget X Y p q => M z) h

private theorem homologyTensorPBlock_right (X Y : TopCat.{0}) (p q : ℕ)
    (z : awTarget X Y p (q + 1)) :
    rightTensorBoundary X Y p q (homologyTensorPBlock X Y p (q + 1) z) =
      homologyTensorPBlock X Y p q (rightTensorBoundary X Y p q z) := by
  have h : (rightTensorBoundary X Y p q).hom.comp (homologyTensorPBlock X Y p (q + 1)) =
      (homologyTensorPBlock X Y p q).comp (rightTensorBoundary X Y p q).hom := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, homologyTensorPBlock, rightTensorBoundary,
      ModuleCat.hom_ofHom, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [originalHomologyP_boundary]
  exact congrArg (fun M : awTarget X Y p (q + 1) →ₗ[ℚ] awTarget X Y p q => M z) h

set_option maxHeartbeats 360000 in
theorem homologyTensorPTotal_commutes (X Y : TopCat.{0}) (n : ℕ) :
    homologyTensorPTotal X Y (n + 1) ≫ awTotalBoundary X Y n =
      awTotalBoundary X Y n ≫ homologyTensorPTotal X Y n := by
  apply ModuleCat.hom_ext
  change (awTotalBoundary X Y n).hom.comp (homologyTensorPTotal X Y (n + 1)).hom =
    (homologyTensorPTotal X Y n).hom.comp (awTotalBoundary X Y n).hom
  apply DirectSum.linearMap_ext ℚ
  intro b
  apply LinearMap.ext
  intro z
  change awTotalBoundary X Y n (homologyTensorPTotal X Y (n + 1)
      (awTotalInclusion X Y (n + 1) b z)) =
    homologyTensorPTotal X Y n (awTotalBoundary X Y n (awTotalInclusion X Y (n + 1) b z))
  rw [homologyTensorPTotal_inclusion]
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
      erw [homologyTensorPTotal_inclusion, homologyTensorPBlock_right]
  | succ p =>
    cases q with
    | zero =>
      have hn : n = p := by omega
      subst n
      erw [awTotalBoundary_inclusion_leftOnly, awTotalBoundary_inclusion_leftOnly]
      let b : Bidegree p := ⟨(p,0), rfl⟩
      let I := awTotalInclusion X Y p b
      let D := leftTensorBoundary X Y p 0
      change I (D (homologyTensorPBlock X Y (p + 1) 0 z)) =
        homologyTensorPTotal X Y p (I (D z))
      exact (congrArg I (homologyTensorPBlock_left X Y p 0 z)).trans
        (homologyTensorPTotal_inclusion X Y p b (D z)).symm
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
      let P := homologyTensorPTotal X Y (p + q + 1)
      change I (D (homologyTensorPBlock X Y (p + 1) (q + 1) z)) +
        sgn • J (E (homologyTensorPBlock X Y (p + 1) (q + 1) z)) =
        P (I (D z) + sgn • J (E z))
      calc
        _ = I (homologyTensorPBlock X Y p (q + 1) (D z)) +
            sgn • J (homologyTensorPBlock X Y (p + 1) q (E z)) :=
          congrArg₂ (· + ·) (congrArg I (homologyTensorPBlock_left X Y p (q + 1) z))
            (congrArg (fun u => sgn • J u) (homologyTensorPBlock_right X Y (p + 1) q z))
        _ = P (I (D z)) + sgn • P (J (E z)) :=
          congrArg₂ (· + ·) (homologyTensorPTotal_inclusion X Y (p + q + 1) bL (D z)).symm
            (congrArg (fun v : awTotal X Y (p + q + 1) => sgn • v)
              (homologyTensorPTotal_inclusion X Y (p + q + 1) bR (E z)).symm)
        _ = _ := by exact ((P.hom.map_add _ _).trans
          (congrArg (fun v : awTotal X Y (p + q + 1) => P (I (D z)) + v)
            (map_zsmul P.hom sgn (J (E z))))).symm

def homologyTensorP (X Y : TopCat.{0}) : awTotalComplex X Y ⟶ awTotalComplex X Y :=
  ChainComplex.ofHom (homologyTensorPTotal X Y) (by
    intro n
    rw [awTotalComplex_d]
    exact homologyTensorPTotal_commutes X Y n)

private theorem homologyTensorPBlock_idempotent (X Y : TopCat.{0}) (p q : ℕ)
    (z : awTarget X Y p q) :
    homologyTensorPBlock X Y p q (homologyTensorPBlock X Y p q z) =
      homologyTensorPBlock X Y p q z := by
  have hf (Z : TopCat.{0}) (j : ℕ) (a : (chainComplexQ Z).X j) :
      (originalHomologyP Z).f j ((originalHomologyP Z).f j a) = (originalHomologyP Z).f j a :=
    congrArg (fun M : chainComplexQ Z ⟶ chainComplexQ Z => M.f j a)
      (homologyP_idempotent (chainComplexQ Z))
  have h : (homologyTensorPBlock X Y p q).comp (homologyTensorPBlock X Y p q) =
      homologyTensorPBlock X Y p q := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, homologyTensorPBlock, TensorProduct.map_tmul, hf]
  exact congrArg (fun M : awTarget X Y p q →ₗ[ℚ] awTarget X Y p q => M z) h

theorem homologyTensorP_idempotent (X Y : TopCat.{0}) :
    homologyTensorP X Y ≫ homologyTensorP X Y = homologyTensorP X Y := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply DFinsupp.ext
  intro b
  change awTotalComponent X Y n b
    (homologyTensorPTotal X Y n (homologyTensorPTotal X Y n z)) =
    awTotalComponent X Y n b (homologyTensorPTotal X Y n z)
  let B := homologyTensorPBlock X Y b.1.1 b.1.2
  let c := awTotalComponent X Y n b
  let P := homologyTensorPTotal X Y n
  have h (v : awTotal X Y n) : c (P v) = B (c v) :=
    homologyTensorPTotal_component X Y n b v
  change c (P (P z)) = c (P z)
  calc
    _ = B (c (P z)) := h (P z)
    _ = B (B (c z)) := congrArg B (h z)
    _ = B (c z) := homologyTensorPBlock_idempotent X Y b.1.1 b.1.2 (c z)
    _ = _ := (h z).symm

#print axioms homologyTensorP
#print axioms homologyTensorP_idempotent
#print axioms homologyTensorPTotal_inclusion

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
