import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12PhysicalPairing

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap CurrentCoefficients

def complexRelativeCup22 (P : TopPair.{0}) (a b : (relQ P).X 2 ⟶ coeff) :
    (complexPairChains P).X 4 ⟶ ccCoeff :=
  complexRelativeAWChains P 2 2 (extendRelativeRationalCochain P 2 a) ≫
    complexPairπ P 2 ≫ extendRelativeRationalCochain P 2 b

theorem relativeCup_scalar_cochain (P : TopPair.{0}) (a b : (relQ P).X 2 ⟶ coeff) :
    complexRelativeCup22 P a b = extendRelativeRationalCochain P 4 (relativeCup22 P a b) := by
  apply (cancel_epi ((tensorPairChainIso (complexPair P)).hom.f 4)).mp
  exact (actualTensor_relativeCup22 P a b).trans
    (extendRelativeRationalCochain_comparison P 4 (relativeCup22 P a b)).symm

theorem relativeCup_cast_closed (P : TopPair.{0}) (a b : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) (hb : (relQ P).d 3 2 ≫ b = 0) :
    ((relQ P).sc 4).f ≫ (relativeCup22 P a b ≫ coefficientCast) = 0 := by
  change (relQ P).d ((ComplexShape.down ℕ).prev 4) 4 ≫ (relativeCup22 P a b ≫ coefficientCast) = 0
  have hprev : (ComplexShape.down ℕ).prev 4 = 5 := by simp
  rw [hprev,←Category.assoc,relativeCup22_closed P a b ha hb,zero_comp]

theorem rational_tensor_cochain (P : TopPair.{0}) (q : ℕ) (a : (relQ P).X q ⟶ coeff) :
    tensorCochain (tensorPairChainIso (TopPair.toSSetPair.obj P)) q (a ≫ coefficientCast) =
      extendRelativeRationalCochain P q a := by
  have h := originalValue_tensor_cochain P q a
  rw [originalRationalValueCast_exact] at h
  exact h

theorem relativeCup_tensor_cochain (P : TopPair.{0}) (a b : (relQ P).X 2 ⟶ coeff) :
    tensorCochain (tensorPairChainIso (TopPair.toSSetPair.obj P)) 4
      (relativeCup22 P a b ≫ coefficientCast) = complexRelativeCup22 P a b :=
  (rational_tensor_cochain P 4 (relativeCup22 P a b)).trans (relativeCup_scalar_cochain P a b).symm

theorem complexRelativeCup22_closed (P : TopPair.{0}) (a b : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) (hb : (relQ P).d 3 2 ≫ b = 0) :
    ((complexPairChains P).sc 4).f ≫ complexRelativeCup22 P a b = 0 := by
  rw [←relativeCup_tensor_cochain]
  exact tensorCochain_closed (tensorPairChainIso (TopPair.toSSetPair.obj P)) 4 _
    (relativeCup_cast_closed P a b ha hb)

theorem chainKronecker_congr {k : Type} [Field k]
    (S : ShortComplex (ModuleCat.{0} k)) {A : ModuleCat.{0} k}
    (a b : S.X₂ ⟶ A) (ha : S.f ≫ a = 0) (hb : S.f ≫ b = 0) (h : a = b) :
    chainKronecker S a ha = chainKronecker S b hb := by
  subst b
  rfl

theorem chainKronecker_representative
    (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ)
    (a : QComplexCochain K q) (ha : (K.sc q).f ≫ a = 0) (z : K.cycles q) :
    (chainKronecker (K.sc q) a ha).hom ((K.homologyπ q).hom z) =
      a.hom ((K.iCycles q).hom z) :=
  ConcreteCategory.congr_hom (chainKronecker_π (K.sc q) a ha) z

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem originalPhysicalCupKronecker
    (a b : (relQ (actualCapPair x d n hn)).X 2 ⟶ coeff)
    (ha : (relQ (actualCapPair x d n hn)).d 3 2 ≫ a = 0)
    (hb : (relQ (actualCapPair x d n hn)).d 3 2 ≫ b = 0) :
    (chainKronecker ((relQ (actualCapPair x d n hn)).sc 4)
      (relativeCup22 (actualCapPair x d n hn) a b ≫ coefficientCast)
      (relativeCup_cast_closed _ a b ha hb)).hom
        (PD11.originalRelativeFundamentalClass x d n hn) =
      ULift.up (originalPhysicalCupPairing x d n hn
        (relCoclass (actualCapPair x d n hn) a ha)
        (relCoclass (actualCapPair x d n hn) b hb) : ℂ) := by
  let P := actualCapPair x d n hn
  let z := (relQ P).moduleCatCyclesMk (originalPhysicalCycle x d n hn) 3 (by simp)
    (originalPhysicalCycle_closed x d n hn)
  have hz : ((relQ P).homologyπ 4).hom z = PD11.originalRelativeFundamentalClass x d n hn :=
    originalPhysicalCycle_class x d n hn
  have h := chainKronecker_representative (relQ P) 4
    (relativeCup22 P a b ≫ coefficientCast) (relativeCup_cast_closed P a b ha hb) z
  have hzv : ((relQ P).iCycles 4).hom z = originalPhysicalCycle x d n hn := by
    exact HomologicalComplex.iCycles_moduleCatCyclesMk (relQ P) 4
      (originalPhysicalCycle x d n hn) 3 (by simp) (originalPhysicalCycle_closed x d n hn)
  rw [hz,hzv] at h
  have hp := originalPhysicalCupPairing_representatives x d n hn a b ha hb
  exact h.trans (congrArg (fun r : ℚ => (ULift.up (r : ℂ) : complexCoefficient)) hp.symm)

/-- Cup/Kronecker naturality on the retained singular quotient and the
original physical class.  Both cochains and the cycle class are the
actual coefficient extensions, not a dimension comparison. -/
theorem originalPhysicalCupScalar
    (a b : (relQ (actualCapPair x d n hn)).X 2 ⟶ coeff)
    (ha : (relQ (actualCapPair x d n hn)).d 3 2 ≫ a = 0)
    (hb : (relQ (actualCapPair x d n hn)).d 3 2 ≫ b = 0) (c : ℂ) :
    (chainKronecker ((complexPairChains (actualCapPair x d n hn)).sc 4)
      (complexRelativeCup22 (actualCapPair x d n hn) a b)
      (complexRelativeCup22_closed _ a b ha hb)).hom
        ((originalRelativeHomologyIso x d n hn 4).hom.hom
          (c ⊗ₜ[ℚ] PD11.originalRelativeFundamentalClass x d n hn)) =
      c • (ULift.up (originalPhysicalCupPairing x d n hn
        (relCoclass (actualCapPair x d n hn) a ha)
        (relCoclass (actualCapPair x d n hn) b hb) : ℂ) : complexCoefficient) := by
  have h := originalKroneckerScalar x d n hn 4
    (relativeCup22 (actualCapPair x d n hn) a b ≫ coefficientCast)
    (relativeCup_cast_closed _ a b ha hb) c (PD11.originalRelativeFundamentalClass x d n hn)
  change (chainKronecker ((complexPairChains (actualCapPair x d n hn)).sc 4)
    (tensorCochain (tensorPairChainIso (TopPair.toSSetPair.obj (actualCapPair x d n hn))) 4
      (relativeCup22 (actualCapPair x d n hn) a b ≫ coefficientCast)) _).hom _ = _ at h
  have he := chainKronecker_congr ((complexPairChains (actualCapPair x d n hn)).sc 4)
    (tensorCochain (tensorPairChainIso (TopPair.toSSetPair.obj (actualCapPair x d n hn))) 4
      (relativeCup22 (actualCapPair x d n hn) a b ≫ coefficientCast))
    (complexRelativeCup22 (actualCapPair x d n hn) a b)
    (tensorCochain_closed _ _ _ (relativeCup_cast_closed _ a b ha hb))
    (complexRelativeCup22_closed _ a b ha hb) (relativeCup_tensor_cochain _ a b)
  have he' := ConcreteCategory.congr_hom he
    ((originalRelativeHomologyIso x d n hn 4).hom.hom
      (c ⊗ₜ[ℚ] PD11.originalRelativeFundamentalClass x d n hn))
  exact he'.symm.trans (h.trans (congrArg (fun v : complexCoefficient => c • v)
    (originalPhysicalCupKronecker x d n hn a b ha hb)))

#print axioms originalPhysicalCupKronecker
#print axioms originalPhysicalCupScalar
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
