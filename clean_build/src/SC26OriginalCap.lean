import P029SC28ActualRelativeTerm

/-! P035 / SC26: the fixed original front cap and its two quotient relations.
The imported P029 proofs are the supplied, verified original physical cap
construction.  This file binds that construction to SC26's original input
carriers.  No duality or pairing assertion is accepted as a parameter. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC26
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 CurrentCoefficients P029SC28.ComplexCap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- SC26's map is the actual original cap on the original ordinary relative
cohomology, including the original coefficient adjunction. -/
def D_F : SC28.RelativeSingularCohomology x d n hn →ₗ[ℂ] SC28.OriginalHomology x d n :=
  SC28.D_Z x d n hn

theorem D_F_original_cap (A : SC28.RelativeSingularCohomology x d n hn) :
    D_F x d n hn A = capH24 (actualCapPair x d n hn)
      ((P029SC28.CoefficientBridge.originalRelativeCohomologyIso x d n hn 2).hom.hom A)
      (P029SC28.Actual.originalFundamental x d n hn) := rfl

theorem D_F_SC28_same_map : D_F x d n hn = SC28.D_Z x d n hn := rfl

/-- The fundamental input has scalar one and is the original rational PD
fundamental class under the already proved PD12 coefficient isomorphism. -/
theorem original_fundamental_scalar_one :
    P029SC28.Actual.originalFundamental x d n hn =
      (PD12.originalRelativeHomologyIso x d n hn 4).hom.hom
        (1 ⊗ₜ[ℚ] PD11.originalRelativeFundamentalClass x d n hn) :=
  P029SC28.Actual.originalFundamental_scalar x d n hn

/-- Relative-left/absolute-right AW uses the literal original front face;
the quotient map is the original boundary quotient. -/
theorem original_front_convention (P : TopPair.{0}) (p q : ℕ)
    (A : (relC P).X p ⟶ ccCoeff) :
    pairπ P (p+q) ≫ relativeAW P p q A =
      complexAW P.right p q (pairπ P p ≫ A) :=
  relativeAW_π P p q A

/-- A cochain coboundary changes the capped cycle by the actual cap boundary. -/
theorem original_cochain_change (P : TopPair.{0})
    (b : (relC P).X 1 ⟶ ccCoeff) (z : (relC P).X 4)
    (hz : (relC P).d 4 3 z = 0) :
    (awCChains P.right).d 3 2 (relativeAW P 1 3 b z) =
      relativeAW P 2 2 ((relC P).d 2 1 ≫ b) z :=
  cap22_cohomologous P b z hz

/-- A relative-chain boundary changes the capped cycle by its explicit
original AW boundary; no alternative representative is fixed. -/
theorem original_chain_change (P : TopPair.{0})
    (a : (relC P).X 2 ⟶ ccCoeff) (ha : (relC P).d 3 2 ≫ a = 0)
    (c : (relC P).X 5) :
    (awCChains P.right).d 3 2 (relativeAW P 2 3 a c) =
      relativeAW P 2 2 a ((relC P).d 5 4 c) :=
  cap22_homologous P a ha c

theorem original_representative_independence (P : TopPair.{0})
    (a b : (dualC P).X 2)
    (ha : ((dualC P).d 2 3).hom a = 0) (hb : ((dualC P).d 2 3).hom b = 0)
    (z w : (relC P).X 4)
    (hz : ((relC P).d 4 3).hom z = 0) (hw : ((relC P).d 4 3).hom w = 0)
    (hco : relCoclass P a ha = relCoclass P b hb)
    (hcy : relCy4 P z hz = relCy4 P w hw) :
    capped P a ha z hz = capped P b hb w hw :=
  capped_eq P a b ha hb z w hz hw hco hcy

theorem original_pair_naturality {P Q : TopPair.{0}} (f : P ⟶ Q)
    (A : (dualC Q).homology 2) (Z : (relC P).homology 4) :
    capH24 Q A ((HomologicalComplex.homologyMap (pairChainMap f) 4).hom Z) =
      (HomologicalComplex.homologyMap (cPush (f.right : P.right ⟶ Q.right)) 2).hom
        (capH24 P ((HomologicalComplex.homologyMap (relCochainMap f) 2).hom A) Z) :=
  capH24_natural f A Z

/-- The source of the scalar cap is the proved PD11 physical duality, via
PD12's literal scalar extension.  Bijectivity is not a field of SC26. -/
theorem original_PD11_scalar_cap
    (a : (DG01.RationalCap.relQ (actualCapPair x d n hn)).X 2 ⟶ DG01.coeff)
    (ha : (DG01.RationalCap.relQ (actualCapPair x d n hn)).d 3 2 ≫ a = 0) :
    P029SC28.Actual.complexD_Z x d n hn
      (relCoclass (actualCapPair x d n hn) (PD12.extendRelativeRationalCochain _ 2 a)
        (P029SC28.Actual.extended_rational_closed _ a ha)) =
      P029SC28.D_Z x d n hn
        (1 ⊗ₜ[ℚ] DG01.RationalCap.relCoclass (actualCapPair x d n hn) a ha) :=
  P029SC28.Actual.complexD_Z_agrees_original_PD x d n hn a ha

theorem D_F_smul (c : ℂ) (A : SC28.RelativeSingularCohomology x d n hn) :
    D_F x d n hn (c • A) = c • D_F x d n hn A := map_smul _ c A

/-- FIRST convention after the actual PD12 transport.  Conjugation is on
the first scalar only; the underlying cap map itself stays complex linear. -/
theorem cap_pairing_first_conjugation (c : ℂ)
    (A B : SC28.RelativeSingularCohomology x d n hn) :
    SC28.Q_Z x d n hn (D_F x d n hn (c • A)) (D_F x d n hn B) =
      star c * SC28.Q_Z x d n hn (D_F x d n hn A) (D_F x d n hn B) := by
  rw [D_F_smul]
  exact P029SC28.Q_Z_first_conjugation x d n hn c _ _

theorem cap_pairing_second_linearity (c : ℂ)
    (A B : SC28.RelativeSingularCohomology x d n hn) :
    SC28.Q_Z x d n hn (D_F x d n hn A) (D_F x d n hn (c • B)) =
      c * SC28.Q_Z x d n hn (D_F x d n hn A) (D_F x d n hn B) := by
  rw [D_F_smul]
  exact P029SC28.Q_Z_second_linearity x d n hn c _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC26
