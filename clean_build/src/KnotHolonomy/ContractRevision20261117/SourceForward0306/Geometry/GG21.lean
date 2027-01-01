import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20IntegerCharacterFactor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20CharacterUniqueness
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG18 Geometry.GG19 Geometry.GG20
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass IntegralHurewiczEquiv IntegralHurewiczBackward

local instance actualExteriorPathConnected (K : Representative) : PathConnectedSpace (ExteriorOpen K) :=
  KnotHolonomy.Family.KnotComplementPathConnected.complement_pathConnected K

/-- Public integral Hurewicz, specialized to the ORIGINAL knot exterior.
Its path connectedness is constructed by the retained original-complement
proof, not supplied as a new premise or substituted target. -/
def actualExteriorHurewicz (K : Representative) (b : ExteriorOpen K) :
    AbelianLoopModuleZ b ≃ₗ[ℤ] H1Z (ExteriorOpen K) := degreeOneHurewiczZ b

/-- The signed integer coordinate on the actual abelianized based loops. -/
def actualExteriorAbelianInteger (K : Representative) (anchor : Circle)
    (D : GG19Data K anchor) (b : ExteriorOpen K) : AbelianLoopModuleZ b ≃+ ℤ :=
  (actualExteriorHurewicz K b).toAddEquiv.trans (originalExteriorIntegerEquiv K anchor D)

def actualLoopLinking (K : Representative) (anchor : Circle)
    (D : GG19Data K anchor) {b : ExteriorOpen K} (γ : Path b b) : ℤ :=
  originalExteriorIntegerEquiv K anchor D (loopClassZ γ)

theorem actualExteriorAbelianInteger_loop (K : Representative) (anchor : Circle)
    (D : GG19Data K anchor) (b : ExteriorOpen K) (γ : Path b b) :
    actualExteriorAbelianInteger K anchor D b
      (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))) =
      actualLoopLinking K anchor D γ := by
  change originalExteriorIntegerEquiv K anchor D
    (degreeOneHurewiczZ b (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧)))) = _
  rw [degreeOneHurewiczZ_loop]
  rfl

theorem actualExterior_positive_abelian_class (K : Representative) (anchor : Circle)
    (D : GG19Data K anchor) (b : ExteriorOpen K) :
    actualExteriorAbelianInteger K anchor D b
      ((actualExteriorHurewicz K b).symm (originalExteriorPositiveMeridianClass K anchor))=1 := by
  change originalExteriorIntegerEquiv K anchor D
    ((actualExteriorHurewicz K b) ((actualExteriorHurewicz K b).symm _))=1
  rw [LinearEquiv.apply_symm_apply]
  exact originalExteriorInteger_positive_meridian K anchor D

/-- Algebraic receiver for an ALREADY CONSTRUCTED physical SO2 character.
This does not construct or postulate that physical character; the separate
local-frame/path transport construction must supply it before full GG21. -/
def exteriorCircleCharacterOnH1 (K : Representative) (b : ExteriorOpen K)
    (chi : FundamentalGroup (ExteriorOpen K) b →* Circle) : H1Z (ExteriorOpen K) →+ Additive Circle :=
  (MonoidHom.toAdditive (Abelianization.lift chi)).comp
    (actualExteriorHurewicz K b).symm.toAddEquiv.toAddMonoidHom

theorem exteriorCircleCharacterOnH1_loop (K : Representative) (b : ExteriorOpen K)
    (chi : FundamentalGroup (ExteriorOpen K) b →* Circle) (γ : Path b b) :
    exteriorCircleCharacterOnH1 K b chi (loopClassZ γ) =
      Additive.ofMul (chi (FundamentalGroup.fromPath ⟦γ⟧)) := by
  rw [←degreeOneHurewiczZ_loop b γ]
  change (MonoidHom.toAdditive (Abelianization.lift chi))
    ((actualExteriorHurewicz K b).symm ((actualExteriorHurewicz K b)
      (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))))) = _
  rw [LinearEquiv.symm_apply_apply]
  simp

theorem exteriorCircleCharacter_factor (K : Representative) (anchor : Circle)
    (D : GG19Data K anchor) (b : ExteriorOpen K)
    (chi : FundamentalGroup (ExteriorOpen K) b →* Circle) (γ : Path b b) :
    chi (FundamentalGroup.fromPath ⟦γ⟧) =
      Additive.toMul (exteriorCircleCharacterOnH1 K b chi
        (originalExteriorPositiveMeridianClass K anchor)) ^ actualLoopLinking K anchor D γ := by
  have hs := originalExterior_positive_meridian_spans K anchor D (loopClassZ γ)
  have hc := congrArg (exteriorCircleCharacterOnH1 K b chi) hs
  rw [map_zsmul,exteriorCircleCharacterOnH1_loop] at hc
  exact congrArg Additive.toMul hc

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21.actualExteriorHurewicz
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21.actualExterior_positive_abelian_class
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21.exteriorCircleCharacter_factor
