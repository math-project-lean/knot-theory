import KnotHolonomy.ContractRevision20261109.SourceOriginalRelativeRational001
import KnotHolonomy.ContractRevision20261109.SourceCapSmallConePair
import KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycleBundle

/-! The unchanged original signed 24-simplex cube class, with the actual
integer-to-rational comparison. C² uses the explicit ordered coordinates
(Re z, Im z, Re w, Im w). No inverse Mayer map defines either generator,
and no boundary sign or nonzero-generator claim is assumed here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalCubeFourClass001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SurfaceHomology
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open SourceCapSmallConePair SourceOriginalRelativeRational001

def complexStandardCoordinates : (ℂ × ℂ) ≃ₜ E4 where
  toFun q:=WithLp.toLp 2 ![q.1.re,q.1.im,q.2.re,q.2.im]
  invFun v:=(⟨v 0,v 1⟩,⟨v 2,v 3⟩)
  left_inv q:=by
    apply Prod.ext <;> apply Complex.ext <;> rfl
  right_inv v:=by
    ext i
    fin_cases i <;> rfl
  continuous_toFun:=by
    apply (PiLp.continuous_toLp 2 (fun _:Fin 4=>ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  continuous_invFun:=by
    have h1:Continuous (fun v:E4=>(v 0:ℂ)+(v 1:ℂ)*Complex.I):=by fun_prop
    have h2:Continuous (fun v:E4=>(v 2:ℂ)+(v 3:ℂ)*Complex.I):=by fun_prop
    convert h1.prodMk h2 using 1
    funext v
    apply Prod.ext <;> apply Complex.ext <;> simp

theorem complexStandardCoordinates_value (z w:ℂ) :
    complexStandardCoordinates (z,w)=WithLp.toLp 2 ![z.re,z.im,w.re,w.im] := rfl

theorem complexStandardCoordinates_zero : complexStandardCoordinates 0=0 := by
  ext i
  fin_cases i <;> rfl

theorem complexStandardCoordinates_puncture (q:ℂ × ℂ) :
    q∈({0}ᶜ:Set (ℂ × ℂ)) ↔ complexStandardCoordinates q∈({0}ᶜ:Set E4) := by
  change q≠0 ↔ complexStandardCoordinates q≠0
  rw [←complexStandardCoordinates_zero,complexStandardCoordinates.injective.ne_iff]

def complexStandardPairIso : coneProductPuncturedPair ≅ ambientFourPuncturedPair :=
  TopPair.ofSubsetIso complexStandardCoordinates complexStandardCoordinates_puncture

theorem complexStandardInverse_puncture :
    MapsTo complexStandardCoordinates.symm ({0}ᶜ:Set E4) ({0}ᶜ:Set (ℂ × ℂ)) := by
  intro v hv
  apply (complexStandardCoordinates_puncture _).mpr
  simpa only [Homeomorph.apply_symm_apply] using hv

def complexStandardInverse : C(E4,ℂ × ℂ) :=
  ⟨complexStandardCoordinates.symm,complexStandardCoordinates.symm.continuous⟩

def originalAmbientCubeFourClassQ :
    ambientFourPuncturedPair.singularHomology (C:=ModuleCat ℚ) rationalCoefficient 4 :=
  originalRelativeRationalHomologyMap ({0}ᶜ:Set E4) 4 actualOriginalCubeFourLocalClass

theorem originalAmbientCubeFourClassQ_original :
    originalAmbientCubeFourClassQ=
      originalRelativeRationalHomologyMap ({0}ᶜ:Set E4) 4 actualOriginalCubeFourLocalClass := rfl

def originalComplexCubeFourClassZ : integralRelativeHomology 4 ({0}ᶜ:Set (ℂ × ℂ)) :=
  integralRelativeHomologyMap 4 complexStandardInverse
    complexStandardInverse_puncture actualOriginalCubeFourLocalClass

def originalComplexCubeFourClassQ :
    coneProductPuncturedPair.singularHomology (C:=ModuleCat ℚ) rationalCoefficient 4 :=
  TopPair.singularHomologyMap complexStandardPairIso.inv rationalCoefficient 4 originalAmbientCubeFourClassQ

theorem originalComplexCubeFourClassQ_original :
    originalRelativeRationalHomologyMap ({0}ᶜ:Set (ℂ × ℂ)) 4 originalComplexCubeFourClassZ=
      originalComplexCubeFourClassQ := by
  have h:=originalRelativeRationalHomologyMap_naturality
    complexStandardInverse complexStandardInverse_puncture 4
  exact congrArg (fun f:integralRelativeHomology 4 ({0}ᶜ:Set E4) ⟶
    SourceIntegerRationalChain001.rationalRestriction.obj
      (coneProductPuncturedPair.singularHomology rationalCoefficient 4)=>f actualOriginalCubeFourLocalClass) h

theorem originalComplexCubeFourClassQ_to_ambient :
    TopPair.singularHomologyMap complexStandardPairIso.hom rationalCoefficient 4
      originalComplexCubeFourClassQ=originalAmbientCubeFourClassQ := by
  change (TopPair.singularHomologyMap complexStandardPairIso.inv rationalCoefficient 4 ≫
    TopPair.singularHomologyMap complexStandardPairIso.hom rationalCoefficient 4)
      originalAmbientCubeFourClassQ=originalAmbientCubeFourClassQ
  rw [←TopPair.singularHomologyMap_comp,Iso.inv_hom_id,TopPair.singularHomologyMap_id]
  rfl

#print axioms originalComplexCubeFourClassQ_original
#print axioms originalComplexCubeFourClassQ_to_ambient
end KnotHolonomy.ContractRevision20261109.SourceOriginalCubeFourClass001
