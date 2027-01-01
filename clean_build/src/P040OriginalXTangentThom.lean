import P040OriginalXPhysicalOrientation
import P040DG03DoubleThom

universe uRaw36

/-! The exact original-X tangent Thom class, using its GP02 physical
orientation and the unchanged AD08 normalized positive model class. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open DG01 DG01.RationalCap P040DG03
attribute [local instance] GP031045V2.quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "XX" => ActualTwoCapAttachment x d raw.completion
local notation "I4" => 𝓘(ℝ,E4)
local instance : ChartedSpace E4 XX := (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold I4 ∞ XX := (actualGP02 x d n raw).ordinaryManifold
local instance : CompactSpace XX := (actualGP02 x d n raw).compact

abbrev originalXTangentPair := TauCeti.thomPair E4 (TangentSpace I4 : XX → Type)

def originalXModelClassAtRank :
    SourceCapSmallConePair.ambientFourPuncturedPair.singularCohomology AD08.R ℚ AD08.R
      (Module.finrank ℝ E4) := by
  simpa [E4] using AD08.normalizedClass AD08.retainedCocycle

def originalXTangentClassAtRank :
    (originalXTangentPair x d n raw).singularCohomology AD08.R ℚ AD08.R
      (Module.finrank ℝ E4) :=
  SourceRationalCompactOrientedThom.compactOrientedClass (by simp [E4])
    (originalXPhysicalOrientation x d n raw).toVectorBundleOrientation
    SourceActualCapTangentThomOfModel.capModelOrientation originalXModelClassAtRank

def originalXTangentClass :
    (originalXTangentPair x d n raw).singularCohomology AD08.R ℚ AD08.R 4 := by
  simpa [E4] using originalXTangentClassAtRank x d n raw

private theorem cohomologyDegreeCastCompare {P Q Z : TopPair.{0}} (f : Z ⟶ P) (g : Z ⟶ Q)
    {r s : ℕ} (hrs : r=s)
    (a : P.singularCohomology coeff ℚ coeff r) (b : Q.singularCohomology coeff ℚ coeff s)
    (h : (TopPair.singularCohomologyMap f r).hom a =
      (TopPair.singularCohomologyMap g r).hom
        (cast (congrArg (fun j => (Q.singularCohomology coeff ℚ coeff j : Type)) hrs.symm) b)) :
    (TopPair.singularCohomologyMap f s).hom
      (cast (congrArg (fun j => (P.singularCohomology coeff ℚ coeff j : Type)) hrs) a) =
      (TopPair.singularCohomologyMap g s).hom b := by
  subst s
  exact h

theorem originalXTangentClass_positive_coordinates (p : XX)
    (a : TangentSpace I4 p ≃L[ℝ] E4)
    (ha : Orientation.map (Fin 4) a.toLinearEquiv
      ((originalXPhysicalOrientation x d n raw).toVectorBundleOrientation p) =
      SourceActualCapTangentThomOfModel.capModelOrientation) :
    (TopPair.singularCohomologyMap
      (TauCeti.fiberThomPairMap E4 (TangentSpace I4) p) 4).hom
        (originalXTangentClass x d n raw) =
      (TopPair.singularCohomologyMap a.complZeroPairIso.hom 4).hom
        (AD08.normalizedClass AD08.retainedCocycle) := by
  have h := SourceRationalCompactOrientedThom.compactOrientedClass_positive_coordinates
    (by simp [E4]) (originalXPhysicalOrientation x d n raw).toVectorBundleOrientation
    SourceActualCapTangentThomOfModel.capModelOrientation originalXModelClassAtRank p a ha
  exact cohomologyDegreeCastCompare _ _ (by simp [E4])
    (originalXTangentClassAtRank x d n raw) (AD08.normalizedClass AD08.retainedCocycle) h

#print axioms originalXTangentClass
#print axioms originalXTangentClass_positive_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
