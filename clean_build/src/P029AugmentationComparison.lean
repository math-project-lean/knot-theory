import P029AD05Augmentation
import P029ComparisonAlgebra

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Augmentation
open SC20Actual P022Homological P029FiniteFiltration

def differential (K : ChainComplex (ModuleCat ℚ) ℕ) (q : ℕ) :
    (K.X q ⟶ complexCoeff) →ₗ[ℂ] (K.X (q+1) ⟶ complexCoeff) :=
  coefficientPrecompose ℂ complexCoeff (K.d (q+1) q)

def pullback {K L : ChainComplex (ModuleCat ℚ) ℕ} (f : K ⟶ L) (q : ℕ) :
    (L.X q ⟶ complexCoeff) →ₗ[ℂ] (K.X q ⟶ complexCoeff) :=
  coefficientPrecompose ℂ complexCoeff (f.f q)

theorem pullback_chain {K L : ChainComplex (ModuleCat ℚ) ℕ} (f : K ⟶ L)
    (q : ℕ) (a : L.X q ⟶ complexCoeff) :
    differential K q (pullback f q a) = pullback f (q+1) (differential L q a) := by
  change K.d (q+1) q ≫ (f.f q ≫ a) = f.f (q+1) ≫ (L.d (q+1) q ≫ a)
  rw [← Category.assoc, ← f.comm (q+1) q, Category.assoc]

/-- The exact original split-cone inverse supplies all four representative
conditions for any already-proved AD05/AD06 augmentation. -/
theorem comparison {K L : ChainComplex (ModuleCat ℚ) ℕ} (f : K ⟶ L) [QuasiIso f] :
    ComparisonWitness (fun q => L.X q ⟶ complexCoeff) (fun q => K.X q ⟶ complexCoeff)
      (fun q => (differential L q).toAddMonoidHom)
      (fun q => (differential K q).toAddMonoidHom)
      (fun q => (pullback f q).toAddMonoidHom) where
  lift_zero a ha := by
    refine ⟨inverseCochainFromSplitCone f complexCoeff 0 a,
      inverseCochainFromSplitCone_closed f complexCoeff 0 a ha,
      (inverseCochainFromSplitCone_zero f complexCoeff a ha).symm⟩
  lift_succ q a ha := by
    refine ⟨inverseCochainFromSplitCone f complexCoeff (q+1) a,
      (equivalenceFromSplitCone f).homotopyHomInvId.symm.hom q (q+1) ≫ a,
      inverseCochainFromSplitCone_closed f complexCoeff (q+1) a ha,
      inverseCochainFromSplitCone_coboundary f complexCoeff q a ha⟩
  kernel_zero b hb hf := by
    have he := pullback_inverseCochainFromSplitCone_zero f complexCoeff b hb
    change f.f 0 ≫ b = 0 at hf
    rw [hf] at he
    change b = (equivalenceFromSplitCone f).inv.f 0 ≫ 0 at he
    simpa only [comp_zero] using he
  kernel_succ q b a hb ha := by
    let g := (HomologicalComplex.shortComplexFunctor' (ModuleCat ℚ)
      (ComplexShape.down ℕ) (q+2) (q+1) q).map f
    haveI : ShortComplex.QuasiIso g :=
      (quasiIsoAt_iff' f (q+2) (q+1) q (by simp) (by simp)).mp inferInstance
    exact dual_short_filling_lift_of_quasiIso g complexCoeff b hb a ha.symm

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

attribute [local instance] P029AD05Dual.absoluteAugmentation_quasiIso
  P029AD05Dual.relativeAugmentation_quasiIso

theorem absolute_comparison : ComparisonWitness
    (fun q => (P029AD05Dual.absoluteGlobal x d n hn).X q ⟶ complexCoeff)
    (fun q => (P029AD05Dual.absoluteTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (differential (P029AD05Dual.absoluteGlobal x d n hn) q).toAddMonoidHom)
    (fun q => (differential (P029AD05Dual.absoluteTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (pullback (P029AD05Dual.absoluteAugmentation x d n hn raw) q).toAddMonoidHom) :=
  comparison (P029AD05Dual.absoluteAugmentation x d n hn raw)

theorem relative_comparison : ComparisonWitness
    (fun q => (P029AD05Dual.relativeGlobal x d n hn).X q ⟶ complexCoeff)
    (fun q => (P029AD05Dual.relativeTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (differential (P029AD05Dual.relativeGlobal x d n hn) q).toAddMonoidHom)
    (fun q => (differential (P029AD05Dual.relativeTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (pullback (P029AD05Dual.relativeAugmentation x d n hn raw) q).toAddMonoidHom) :=
  comparison (P029AD05Dual.relativeAugmentation x d n hn raw)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Augmentation
