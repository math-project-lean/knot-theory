import P040DG11KroneckerClass

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open Coefficient DG01 DG01.RationalCap DG07 P040DG03
variable (Y : TopCat.{0}) [T2Space Y]
variable (T : Set (Y×Y)) (Topen : IsOpen T) (diagonal : ∀ p : Y, (p,p) ∈ T)

/-- The literal inclusion of the diagonal tube in the original ambient
relative diagonal-complement pair. -/
def tubeInclude : tubeDiagonalPair T ⟶ PD05.supportPair (actualDiagonal (X:=Y)) :=
  TopPair.excisionMap (X:=TopCat.of (Y×Y)) T (actualDiagonal (X:=Y))ᶜ

theorem actualDiagonal_closed : IsClosed (actualDiagonal (X:=Y)) :=
  isClosed_eq continuous_fst continuous_snd

include diagonal in
theorem actualDiagonal_in_tube : actualDiagonal (X:=Y) ⊆ T := by
  rintro ⟨a,b⟩ hab
  change a = b at hab
  subst b
  exact diagonal a

/-- Excision for this actual open tube, with its fixed ambient support. -/
def tubeHomologyIso (k : ℕ) :
    (tubeDiagonalPair T).singularHomology (C:=ModuleCat ℚ) coeff k ≅
      (PD05.supportPair (actualDiagonal (X:=Y))).singularHomology (C:=ModuleCat ℚ) coeff k := by
  letI : IsIso (TopPair.singularHomologyMap (tubeInclude Y T) coeff k) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
    coeff (X:=TopCat.of (Y×Y)) (U:=T) (K:=actualDiagonal (X:=Y)) Topen
      (actualDiagonal_closed Y) (actualDiagonal_in_tube Y T diagonal) k
  exact asIso (TopPair.singularHomologyMap (tubeInclude Y T) coeff k)

def tubeCohomologyIso (k : ℕ) :
    (PD05.supportPair (actualDiagonal (X:=Y))).singularCohomology coeff ℚ coeff k ≅
      (tubeDiagonalPair T).singularCohomology coeff ℚ coeff k := by
  letI : IsIso (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) (tubeInclude Y T) k) :=
    DG01.RationalCap.relativeCohomologyMap_isIso_of_rationalHomology (tubeInclude Y T)
    (fun j => TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
      coeff (X:=TopCat.of (Y×Y)) (U:=T) (K:=actualDiagonal (X:=Y)) Topen
        (actualDiagonal_closed Y) (actualDiagonal_in_tube Y T diagonal) j) k
  exact asIso (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) (tubeInclude Y T) k)

/-- The ambient relative Thom class is the unique excision extension of
the fixed tube class; no evaluation or signed-count premise is supplied. -/
def ambientThomClass (u : (tubeDiagonalPair T).singularCohomology coeff ℚ coeff 4) :
    (PD05.supportPair (actualDiagonal (X:=Y))).singularCohomology coeff ℚ coeff 4 :=
  (tubeCohomologyIso Y T Topen diagonal 4).inv.hom u

theorem ambientThomClass_restrict (u : (tubeDiagonalPair T).singularCohomology coeff ℚ coeff 4) :
    (TopPair.singularCohomologyMap (tubeInclude Y T) 4).hom
      (ambientThomClass Y T Topen diagonal u) = u :=
  ConcreteCategory.congr_hom (tubeCohomologyIso Y T Topen diagonal 4).inv_hom_id u

/-- Evaluation of the fixed tube cocycle through the same excision inverse. -/
def ambientThomEvaluation (τ : (dualQ (tubeDiagonalPair T)).X 4)
    (closed : ((dualQ (tubeDiagonalPair T)).d 4 5).hom τ = 0) :
    supportH coeff 4 (actualDiagonal (X:=Y)) →ₗ[ℚ] ℚ :=
  (rationalPairEvaluation (tubeDiagonalPair T) τ closed).comp
    (tubeHomologyIso Y T Topen diagonal 4).inv.hom

theorem ambientThomEvaluation_tube (τ : (dualQ (tubeDiagonalPair T)).X 4)
    (closed : ((dualQ (tubeDiagonalPair T)).d 4 5).hom τ = 0)
    (c : (tubeDiagonalPair T).singularHomology (C:=ModuleCat ℚ) coeff 4) :
    ambientThomEvaluation Y T Topen diagonal τ closed
      ((TopPair.singularHomologyMap (tubeInclude Y T) coeff 4).hom c) =
        rationalPairEvaluation (tubeDiagonalPair T) τ closed c := by
  have h := ConcreteCategory.congr_hom (tubeHomologyIso Y T Topen diagonal 4).hom_inv_id c
  exact congrArg (rationalPairEvaluation (tubeDiagonalPair T) τ closed) h

/-- The excision-defined evaluator equals the literal Kronecker evaluation
of any cochain representing the actual ambient relative Thom class. -/
theorem ambientThomEvaluation_kronecker
    (τ : (dualQ (tubeDiagonalPair T)).X 4)
    (closed : ((dualQ (tubeDiagonalPair T)).d 4 5).hom τ = 0)
    (a : (dualQ (PD05.supportPair (actualDiagonal (X:=Y)))).X 4)
    (ha : ((dualQ (PD05.supportPair (actualDiagonal (X:=Y)))).d 4 5).hom a = 0)
    (represented : cohomologyClass4 _ a ha =
      ambientThomClass Y T Topen diagonal (cohomologyClass4 _ τ closed)) :
    ambientThomEvaluation Y T Topen diagonal τ closed = rationalPairEvaluation _ a ha := by
  let i := tubeInclude Y T
  have same : cohomologyClass4 _ ((pairChainMap i).f 4 ≫ a)
      (pullbackCochain4_closed i a ha) = cohomologyClass4 _ τ closed := by
    rw [pullbackCochain4_class i a ha,represented]
    exact ambientThomClass_restrict Y T Topen diagonal _
  have evalSame := rationalPairEvaluation_cohomologous _ _ _
    (pullbackCochain4_closed i a ha) closed same
  ext c
  let v := (tubeHomologyIso Y T Topen diagonal 4).inv.hom c
  have iv : (TopPair.singularHomologyMap i coeff 4).hom v = c :=
    ConcreteCategory.congr_hom (tubeHomologyIso Y T Topen diagonal 4).inv_hom_id c
  have hn := rationalPairEvaluation_natural i a ha v
  rw [iv,evalSame] at hn
  exact hn.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
