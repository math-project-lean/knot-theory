import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24HurewiczFreeLoop
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass IntegralHurewiczBackward
open IntegralHurewiczLeftInverse IntegralHurewiczEquiv
open KnotHolonomy.Topology SingularLoopClass SingularPathOpcycles SingularTrianglePi1
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapPositiveMeridian
open KnotHolonomy.Family KnotComplement
open GG19 GG20 GG21

theorem originalHurewicz_closed_arbitraryLoop {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (a : X) {b : X} (gamma : Path b b) :
    degreeOneHurewiczZ a (Additive.ofMul (Abelianization.of
      (closePathClass (endpointPathsZ a) gamma))) = loopClassZ gamma := by
  have h := originalInverseH1_arbitraryLoop (endpointPathsZ a) gamma
  have hi : (degreeOneHurewiczZ a).symm (loopClassZ gamma) =
      Additive.ofMul (Abelianization.of (closePathClass (endpointPathsZ a) gamma)) := h
  rw [←hi,LinearEquiv.apply_symm_apply]

theorem originalClosing_basechange {X : Type} [TopologicalSpace X]
    {a b : X} (eta : (y : X) → Path a y) (gamma : Path b b) :
    closePathClass eta gamma =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (eta b).symm
        (FundamentalGroup.fromPath ⟦gamma⟧) := by
  simp [closePathClass,FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  simp only [FundamentalGroupoid.comp_eq]
  simp only [CategoryTheory.Groupoid.inv,FundamentalGroupoid.instGroupoid,FundamentalGroup.fromPath,FundamentalGroup.fromArrow,CategoryTheory.End.of,CategoryTheory.End.asHom]
  rw [← CategoryTheory.Groupoid.inv_eq_inv]
  rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (anchor : Circle)
  (D19 : GG19Data d.representative anchor)

/-- The SAME original integer character agrees at every basepoint, not only
at the distinguished cap meridian. The actual integral chain inverse gives
its basepoint transport, with no desired equality among the hypotheses. -/
theorem actualLoopLinking_eq_capInteger {b : Complement d.representative} (gamma : Path b b) :
    actualLoopLinking d.representative anchor D19 gamma =
      Multiplicative.toAdd (originalBoundaryCapInteger x d b
        (FundamentalGroup.fromPath ⟦gamma⟧)) := by
  let a : Complement d.representative := capNativeMeridian x d 1 1
  let g : FundamentalGroup (Complement d.representative) a :=
    closePathClass (endpointPathsZ a) gamma
  have hH := originalHurewicz_closed_arbitraryLoop a gamma
  have he : originalExteriorIntegerEquiv d.representative anchor D19 (loopClassZ gamma) =
      actualBoundaryCapH1 x d (loopClassZ gamma) :=
    (congrArg (fun f => f (loopClassZ gamma))
      (actualBoundaryCapH1_eq_original_integer x d anchor D19)).symm
  change originalExteriorIntegerEquiv d.representative anchor D19 (loopClassZ gamma) = _
  rw [he,←hH]
  have hv : actualBoundaryCapH1 x d
      (degreeOneHurewiczZ a (Additive.ofMul (Abelianization.of g))) =
      Multiplicative.toAdd (originalBoundaryCapInteger x d a g) := by
    change (MonoidHom.toAdditiveLeft (Abelianization.lift (originalBoundaryCapInteger x d a)))
      ((degreeOneHurewiczZ a).symm ((degreeOneHurewiczZ a)
        (Additive.ofMul (Abelianization.of g)))) = _
    rw [LinearEquiv.symm_apply_apply]
    simp
  change actualBoundaryCapH1 x d (degreeOneHurewiczZ a
    (Additive.ofMul (Abelianization.of g))) = _
  rw [hv]
  unfold g
  rw [originalClosing_basechange,originalBoundaryCapInteger_basechange]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualLoopLinking_eq_capInteger
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.originalHurewicz_closed_arbitraryLoop

#check CategoryTheory.Groupoid.inv_eq_inv
