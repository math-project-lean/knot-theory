import SC26OriginalCap
import SC25Fundamental

/-! The original SC26 material constructor. Its map, fundamental class,
front convention and coefficient transport are all fixed original objects.
There is no field postulating a cap isomorphism or a pairing theorem. -/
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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 CurrentCoefficients P029SC28.ComplexCap

structure SC26Data : Prop where
  same_fundamental (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    SC25.fundamentalClass x d n hn =
      (PD12.originalRelativeHomologyIso x d n hn 4).hom.hom
        (1 ⊗ₜ[ℚ] PD11.originalRelativeFundamentalClass x d n hn)
  physical_cap (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
      (A : SC28.RelativeSingularCohomology x d n hn) :
    SC26.D_F x d n hn A = capH24 (actualCapPair x d n hn)
      ((P029SC28.CoefficientBridge.originalRelativeCohomologyIso x d n hn 2).hom.hom A)
      (SC25.fundamentalClass x d n hn)
  front (P : TopPair.{0}) (p q : ℕ) (A : (relC P).X p ⟶ ccCoeff) :
    pairπ P (p+q) ≫ relativeAW P p q A =
      complexAW P.right p q (pairπ P p ≫ A)
  cochain_change (P : TopPair.{0}) (b : (relC P).X 1 ⟶ ccCoeff)
      (z : (relC P).X 4) (hz : (relC P).d 4 3 z = 0) :
    (awCChains P.right).d 3 2 (relativeAW P 1 3 b z) =
      relativeAW P 2 2 ((relC P).d 2 1 ≫ b) z
  chain_change (P : TopPair.{0}) (a : (relC P).X 2 ⟶ ccCoeff)
      (ha : (relC P).d 3 2 ≫ a = 0) (c : (relC P).X 5) :
    (awCChains P.right).d 3 2 (relativeAW P 2 3 a c) =
      relativeAW P 2 2 a ((relC P).d 5 4 c)
  representatives (P : TopPair.{0}) (a b : (dualC P).X 2)
      (ha : ((dualC P).d 2 3).hom a = 0) (hb : ((dualC P).d 2 3).hom b = 0)
      (z w : (relC P).X 4)
      (hz : ((relC P).d 4 3).hom z = 0) (hw : ((relC P).d 4 3).hom w = 0)
      (hco : relCoclass P a ha = relCoclass P b hb)
      (hcy : relCy4 P z hz = relCy4 P w hw) :
    capped P a ha z hz = capped P b hb w hw
  natural {P Q : TopPair.{0}} (f : P ⟶ Q)
      (A : (dualC Q).homology 2) (Z : (relC P).homology 4) :
    capH24 Q A ((HomologicalComplex.homologyMap (pairChainMap f) 4).hom Z) =
      (HomologicalComplex.homologyMap (cPush (f.right : P.right ⟶ Q.right)) 2).hom
        (capH24 P ((HomologicalComplex.homologyMap (relCochainMap f) 2).hom A) Z)
  PD11_scalar (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
      (a : (DG01.RationalCap.relQ (actualCapPair x d n hn)).X 2 ⟶ DG01.coeff)
      (ha : (DG01.RationalCap.relQ (actualCapPair x d n hn)).d 3 2 ≫ a = 0) :
    P029SC28.Actual.complexD_Z x d n hn
      (relCoclass (actualCapPair x d n hn) (PD12.extendRelativeRationalCochain _ 2 a)
        (P029SC28.Actual.extended_rational_closed _ a ha)) =
      P029SC28.D_Z x d n hn
        (1 ⊗ₜ[ℚ] DG01.RationalCap.relCoclass (actualCapPair x d n hn) a ha)
  first_conjugation (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
      (c : ℂ) (A B : SC28.RelativeSingularCohomology x d n hn) :
    SC28.Q_Z x d n hn (SC26.D_F x d n hn (c • A)) (SC26.D_F x d n hn B) =
      star c * SC28.Q_Z x d n hn (SC26.D_F x d n hn A) (SC26.D_F x d n hn B)
  second_linearity (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
      (c : ℂ) (A B : SC28.RelativeSingularCohomology x d n hn) :
    SC28.Q_Z x d n hn (SC26.D_F x d n hn A) (SC26.D_F x d n hn (c • B)) =
      c * SC28.Q_Z x d n hn (SC26.D_F x d n hn A) (SC26.D_F x d n hn B)

theorem actualSC26Data : SC26Data where
  same_fundamental := SC25.fundamentalClass_scalar
  physical_cap := SC26.D_F_original_cap
  front := SC26.original_front_convention
  cochain_change := SC26.original_cochain_change
  chain_change := SC26.original_chain_change
  representatives := SC26.original_representative_independence
  natural := SC26.original_pair_naturality
  PD11_scalar := SC26.original_PD11_scalar_cap
  first_conjugation := SC26.cap_pairing_first_conjugation
  second_linearity := SC26.cap_pairing_second_linearity

namespace SC26

/-- SC28 consumes the map proved in the original SC26 constructor. -/
theorem actual_SC28_cap_call (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (A : SC28.RelativeSingularCohomology x d n hn) :
    SC28.D_Z x d n hn A = capH24 (actualCapPair x d n hn)
      ((P029SC28.CoefficientBridge.originalRelativeCohomologyIso x d n hn 2).hom.hom A)
      (SC25.fundamentalClass x d n hn) :=
  actualSC26Data.physical_cap x d n hn A

/-- The inverse is the already proved original PD11 inverse, never a new
assumption supplied to the SC26 constructor. -/
theorem inverse_from_original_PD11 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) :
    Function.LeftInverse (PD11.originalPhysicalDuality x d n hn).symm
        (PD11.originalPhysicalCap x d n hn) ∧
      Function.RightInverse (PD11.originalPhysicalDuality x d n hn).symm
        (PD11.originalPhysicalCap x d n hn) :=
  PD11.actual.physical_inverse x d n hn

end SC26
end KnotHolonomy.ContractRevision20261117.SourceForward0306
