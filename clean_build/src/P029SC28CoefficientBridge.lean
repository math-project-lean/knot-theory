import P029SC28ComplexCap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD06

/-! The exact scalar adjunction on arbitrary relative complex-valued cochains.
The source is the original AD06/P022 coefficient dual; the target is the
original PD12 complex relative chain dual.  No finite-dimensionality or
tensor-span assertion about cohomology is used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.CoefficientBridge
open CurrentCoefficients

variable {K : ChainComplex (ModuleCat.{0} ℚ) ℕ}
variable {J : ChainComplex (ModuleCat.{0} ℂ) ℕ}
variable (e : complexifyChain.obj K ≅ J)

def scalarCochainLinear (q : ℕ) :
    (K.X q ⟶ SC20Actual.complexCoeff) →ₗ[ℂ] (J.X q ⟶ ccCoeff) where
  toFun a := tensorCochain e q (a ≫ PD12.originalValueLift)
  map_add' a b := by
    apply (cancel_epi (e.hom.f q)).mp
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change ℂ ⊗[ℚ] (K.X q) at t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c v =>
        change tensorCochain e q ((a+b) ≫ PD12.originalValueLift)
          ((e.hom.f q).hom (c ⊗ₜ[ℚ] v)) =
          tensorCochain e q (a ≫ PD12.originalValueLift) ((e.hom.f q).hom (c ⊗ₜ[ℚ] v)) +
          tensorCochain e q (b ≫ PD12.originalValueLift) ((e.hom.f q).hom (c ⊗ₜ[ℚ] v))
        calc
          _ = c • (show ccCoeff from ((a+b) ≫ PD12.originalValueLift).hom v) :=
            tensorCochain_on_pure_tensor e q _ c v
          _ = c • (show ccCoeff from (a ≫ PD12.originalValueLift).hom v) +
              c • (show ccCoeff from (b ≫ PD12.originalValueLift).hom v) :=
            smul_add c (ULift.up (a.hom v) : ccCoeff) (ULift.up (b.hom v))
          _ = _ := congrArg₂ (fun u v : ccCoeff => u+v)
            (tensorCochain_on_pure_tensor e q (a ≫ PD12.originalValueLift) c v).symm
            (tensorCochain_on_pure_tensor e q (b ≫ PD12.originalValueLift) c v).symm
    | add u v hu hv =>
        simp only [map_add] at *
        rw [hu, hv]
  map_smul' c a := by
    apply (cancel_epi (e.hom.f q)).mp
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change ℂ ⊗[ℚ] (K.X q) at t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s v =>
        change tensorCochain e q ((c • a) ≫ PD12.originalValueLift)
          ((e.hom.f q).hom (s ⊗ₜ[ℚ] v)) =
          c • tensorCochain e q (a ≫ PD12.originalValueLift) ((e.hom.f q).hom (s ⊗ₜ[ℚ] v))
        calc
          _ = s • (show ccCoeff from ((c • a) ≫ PD12.originalValueLift).hom v) :=
            tensorCochain_on_pure_tensor e q _ s v
          _ = c • (s • (show ccCoeff from (a ≫ PD12.originalValueLift).hom v)) :=
            smul_comm s c (ULift.up (a.hom v) : ccCoeff)
          _ = _ := congrArg (fun u : ccCoeff => c • u)
            (tensorCochain_on_pure_tensor e q (a ≫ PD12.originalValueLift) s v).symm
    | add u v hu hv =>
        simp only [map_add] at *
        rw [hu, hv]

theorem scalarCochainLinear_original (q : ℕ) (a : K.X q ⟶ SC20Actual.complexCoeff) :
    scalarCochainLinear e q a = tensorCochain e q (a ≫ PD12.originalValueLift) := rfl

def scalarCochainEquiv (q : ℕ) :
    (K.X q ⟶ SC20Actual.complexCoeff) ≃ₗ[ℂ] (J.X q ⟶ ccCoeff) :=
  { scalarCochainLinear e q with
    invFun := fun b => (tensorCochainEquiv e q).symm b ≫ PD12.originalValueUnlift
    left_inv := by
      intro a
      change (tensorCochainEquiv e q).symm
        (tensorCochainEquiv e q (a ≫ PD12.originalValueLift)) ≫ PD12.originalValueUnlift = a
      rw [Equiv.symm_apply_apply]
      ext v
      rfl
    right_inv := by
      intro b
      change tensorCochainEquiv e q
        (((tensorCochainEquiv e q).symm b ≫ PD12.originalValueUnlift) ≫ PD12.originalValueLift) = b
      have h : ((tensorCochainEquiv e q).symm b ≫ PD12.originalValueUnlift) ≫
          PD12.originalValueLift = (tensorCochainEquiv e q).symm b := by
        ext v
        rfl
      rw [h, Equiv.apply_symm_apply] }

theorem scalarCochain_d (q : ℕ) (a : K.X q ⟶ SC20Actual.complexCoeff) :
    scalarCochainEquiv e (q+1) (K.d (q+1) q ≫ a) =
      J.d (q+1) q ≫ scalarCochainEquiv e q a := by
  change tensorCochain e (q+1) ((K.d (q+1) q ≫ a) ≫ PD12.originalValueLift) = _
  rw [Category.assoc, tensorCochain_coboundary]
  rfl

def scalarDualIso : P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff K ≅
    J.linearYonedaObj ℂ ccCoeff :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (scalarCochainEquiv e q).toModuleIso) (by
      intro i j hij
      obtain rfl : i+1=j := hij
      ext a
      exact (scalarCochain_d e i a).symm)

def scalarCohomologyIso (q : ℕ) :
    (P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff K).homology q ≅
      (J.linearYonedaObj ℂ ccCoeff).homology q :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) q).mapIso (scalarDualIso e)

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

/-- Exact original P029 ordinary relative complex, with no selectable
coefficient comparison left as an input. -/
def originalRelativeDualIso (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) :
    P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff
        (AD06.relativeOrdinary x d n hn) ≅
      ComplexCap.dualC (DG01.actualCapPair x d n hn) :=
  scalarDualIso (PD12.originalRelativeChainIso x d n hn)

def originalRelativeCohomologyIso (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (q : ℕ) :
    (P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff
      (AD06.relativeOrdinary x d n hn)).homology q ≅
      (ComplexCap.dualC (DG01.actualCapPair x d n hn)).homology q :=
  scalarCohomologyIso (PD12.originalRelativeChainIso x d n hn) q

theorem originalRelativeDualIso_f (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (q : ℕ)
    (a : (AD06.relativeOrdinary x d n hn).X q ⟶ SC20Actual.complexCoeff) :
    ((originalRelativeDualIso x d n hn).hom.f q).hom a =
      PD12.originalRelativeCochainEquiv x d n hn q (a ≫ PD12.originalValueLift) := rfl

theorem scalarCochain_pullback
    {L : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    {M : ChainComplex (ModuleCat.{0} ℂ) ℕ}
    (e' : complexifyChain.obj L ≅ M) (f : K ⟶ L) (g : J ⟶ M)
    (h : g ≫ e'.inv = e.inv ≫ complexifyChain.map f)
    (q : ℕ) (a : L.X q ⟶ SC20Actual.complexCoeff) :
    scalarCochainEquiv e q (f.f q ≫ a) =
      g.f q ≫ scalarCochainEquiv e' q a := by
  change tensorCochain e q ((f.f q ≫ a) ≫ PD12.originalValueLift) = _
  rw [Category.assoc]
  exact tensorCochain_pullback e e' f g h q (a ≫ PD12.originalValueLift)

theorem scalarDualIso_natural
    {L : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    {M : ChainComplex (ModuleCat.{0} ℂ) ℕ}
    (e' : complexifyChain.obj L ≅ M) (f : K ⟶ L) (g : J ⟶ M)
    (h : g ≫ e'.inv = e.inv ≫ complexifyChain.map f) :
    P022Homological.coefficientDualMap ℂ SC20Actual.complexCoeff f ≫ (scalarDualIso e).hom =
      (scalarDualIso e').hom ≫ (TauCeti.ChainComplex.linearYonedaFunctor ℂ ccCoeff).map g.op := by
  ext q a
  exact scalarCochain_pullback e e' f g h q a

theorem originalRelativeCohomologyIso_class
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (q : ℕ)
    (a : (P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff
      (AD06.relativeOrdinary x d n hn)).X q)
    (ha : ((P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff
      (AD06.relativeOrdinary x d n hn)).d q (q+1)).hom a = 0) :
    (originalRelativeCohomologyIso x d n hn q).hom.hom
      (P022Homological.cochainClass _ q a ha) =
      P022Homological.cochainClass (ComplexCap.dualC (DG01.actualCapPair x d n hn)) q
        (((originalRelativeDualIso x d n hn).hom.f q).hom a)
        (by
          have h := ConcreteCategory.congr_hom
            ((originalRelativeDualIso x d n hn).hom.comm q (q+1)) a
          change ((ComplexCap.dualC (DG01.actualCapPair x d n hn)).d q (q+1)).hom
            (((originalRelativeDualIso x d n hn).hom.f q).hom a) =
            ((originalRelativeDualIso x d n hn).hom.f (q+1)).hom
              (((P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff
                (AD06.relativeOrdinary x d n hn)).d q (q+1)).hom a) at h
          simpa only [ha, map_zero] using h) :=
  P022Homological.cochainClass_natural (originalRelativeDualIso x d n hn).hom q a ha

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.CoefficientBridge

