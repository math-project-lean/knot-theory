import CT01OriginalOuterBoundaryClockSign
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory AlgebraicTopology Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceIntegralAnnulusStrip
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus
open CT01OutgoingSameSeamSupportedChain

variable {K : Representative} (d : ImmersedDisk K)
local notation "M" => PuncturedSource d

def sourceAnnulusSlice (t : unitInterval) : C(Circle,M) :=
  ⟨fun θ => (actualSourceAnnulusHomeomorph d).symm (θ,t),
    (actualSourceAnnulusHomeomorph d).symm.continuous.comp
      (continuous_id.prodMk continuous_const)⟩

/-- Increasing annular time describes the original source, with no
completed-surface chart or rational coefficients. -/
def originalSourceAnnulusSweep :
    TopCat.Homotopy (TopCat.ofHom (sourceAnnulusSlice d 0)) (TopCat.ofHom (sourceAnnulusSlice d 1)) :=
  { toContinuousMap := ⟨fun p => (actualSourceAnnulusHomeomorph d).symm (p.2,p.1),
      (actualSourceAnnulusHomeomorph d).symm.continuous.comp
        (continuous_snd.prodMk continuous_fst)⟩
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }

/-- The oriented integral reference strip, with clock first: outer
slice minus inner slice. The sign is the negative of Mathlib's
zero-end minus one-end chain homotopy. -/
def originalIntegralAnnulusStrip (b : (chains Circle).X 1) : (chains M).X 2 :=
  -(((originalSourceAnnulusSweep d).singularChainComplexFunctorObjMap
    (ModuleCat.of ℤ (ULift.{0} ℤ))).hom 1 2 b)

theorem originalIntegralAnnulusStrip_boundary (b : (chains Circle).X 1)
    (hb : (chains Circle).d 1 0 b = 0) :
    (chains M).d 2 1 (originalIntegralAnnulusStrip d b) =
      (push (sourceAnnulusSlice d 1)).f 1 b - (push (sourceAnnulusSlice d 0)).f 1 b := by
  let L := (originalSourceAnnulusSweep d).singularChainComplexFunctorObjMap
    (ModuleCat.of ℤ (ULift.{0} ℤ))
  have h := L.comm 1
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at h
  have hh := ConcreteCategory.congr_hom h b
  change (push (sourceAnnulusSlice d 0)).f 1 b =
    (L.hom 0 1) ((chains Circle).d 1 0 b) +
      (chains M).d 2 1 ((L.hom 1 2) b) + (push (sourceAnnulusSlice d 1)).f 1 b at hh
  rw [hb] at hh
  change (push (sourceAnnulusSlice d 0)).f 1 b =
    (L.hom 0 1).hom 0 + (chains M).d 2 1 ((L.hom 1 2) b) +
      (push (sourceAnnulusSlice d 1)).f 1 b at hh
  rw [map_zero, zero_add] at hh
  change ((chains M).d 2 1).hom (-((L.hom 1 2) b)) = _
  rw [map_neg,hh]
  abel

#print axioms originalIntegralAnnulusStrip_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceIntegralAnnulusStrip
