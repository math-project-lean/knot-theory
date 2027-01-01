import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16Data
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17FrameInput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z : Model 4) (hz : z ∈ actualStrictTail S p)

def radius : ℝ := actualFlatMetricRadius S hS hAb p z hz

theorem radius_positive : 0 < radius S hS hAb p z hz :=
  (GG16Data.ofActual S hS hAb p z hz).radius_positive

/-- The actual GG17 frame input e, constructed from GG16's produced frame,
not an arbitrary isometry with the desired covariance supplied. -/
def actualFrame (x : Model 4)
    (hx : x ∈ fixedNativeBox z (radius S hS hAb p z hz)) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (GG16Data.ofActual S hS hAb p z hz).frame x hx

theorem actualFrame_coefficient (x : Model 4)
    (hx : x ∈ fixedNativeBox z (radius S hS hAb p z hz)) (a : AdjointModel) :
    actualFrame S hS hAb p z hz x hx a =
    nativeFourCoordinateFrame S hS p z (x,ContinuousLinearMap.id ℝ AdjointModel) a := rfl

def transportedH (x : Model 4)
    (hx : x ∈ fixedNativeBox z (radius S hS hAb p z hz)) : AdjointModel :=
  actualFrame S hS hAb p z hz x hx originalNativeH

def transportedUnitRoot (x : Model 4)
    (hx : x ∈ fixedNativeBox z (radius S hS hAb p z hz)) : AdjointModel :=
  actualFrame S hS hAb p z hz x hx originalNativeUnitRoot

theorem transportedUnitRoot_unit (x : Model 4)
    (hx : x ∈ fixedNativeBox z (radius S hS hAb p z hz)) :
    ‖transportedUnitRoot S hS hAb p z hz x hx‖ = 1 :=
  (GG16Data.ofActual S hS hAb p z hz).root_unit_transport x hx

theorem actualFrame_Jroot (x : Model 4)
    (hx : x ∈ fixedNativeBox z (radius S hS hAb p z hz)) (a : AdjointModel) :
    (-1/2 : ℝ) • actualModelBracket (transportedH S hS hAb p z hz x hx)
      (actualFrame S hS hAb p z hz x hx a) =
    actualFrame S hS hAb p z hz x hx (originalNativeJroot a) :=
  (GG16Data.ofActual S hS hAb p z hz).J_intertwines x hx a

theorem actualFrame_volume (x : Model 4)
    (hx : x ∈ fixedNativeBox z (radius S hS hAb p z hz)) (a b c : AdjointModel) :
    originalNativeVolume (actualFrame S hS hAb p z hz x hx a)
      (actualFrame S hS hAb p z hz x hx b) (actualFrame S hS hAb p z hz x hx c) =
    originalNativeVolume a b c :=
  (GG16Data.ofActual S hS hAb p z hz).volume x hx a b c

theorem actualFrame_parallel (x : Model 4)
    (hx : x ∈ fixedNativeBox z (radius S hS hAb p z hz)) (v : Model 4) (a : AdjointModel) :
    fderiv ℝ (fun y => nativeFourCoordinateFrame S hS p z
      (y,ContinuousLinearMap.id ℝ AdjointModel) a) x v +
    actualReferenceCoverCoefficients S hS p x v (actualFrame S hS hAb p z hz x hx a) = 0 :=
  (GG16Data.ofActual S hS hAb p z hz).parallel x hx v a

/-- Actual coefficient recovery for the future equation e(g y) rho=Gg e(y):
applying e(y)^{-1} to a transported original coefficient recovers that coefficient. -/
theorem actualFrame_inverse_coefficient (x : Model 4)
    (hx : x ∈ fixedNativeBox z (radius S hS hAb p z hz)) (a : AdjointModel) :
    (actualFrame S hS hAb p z hz x hx).symm
      (nativeFourCoordinateFrame S hS p z (x,ContinuousLinearMap.id ℝ AdjointModel) a) = a :=
  (actualFrame S hS hAb p z hz x hx).symm_apply_apply a

/-- Every actual coefficient splits in the transported ORIGINAL Cartan/root
coordinates, using the actual inverse frame rather than another chosen fibre. -/
theorem actualFrame_CartanRoot_decomposition (x : Model 4)
    (hx : x ∈ fixedNativeBox z (radius S hS hAb p z hz)) (a : AdjointModel) :
    ∃ t : ℝ, ∃ c : ℂ, a = t • transportedH S hS hAb p z hz x hx +
      actualFrame S hS hAb p z hz x hx (originalNativeLowerRoot c) := by
  let E := actualFrame S hS hAb p z hz x hx
  have h := congrArg E (originalNative_Cartan_root_decomposition (E.symm a))
  rw [LinearIsometryEquiv.apply_symm_apply,map_add,map_smul] at h
  exact ⟨_,_,h⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17FrameInput
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17FrameInput.actualFrame_coefficient
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17FrameInput.transportedUnitRoot_unit
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17FrameInput.actualFrame_Jroot
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17FrameInput.actualFrame_parallel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17FrameInput.actualFrame_volume

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17FrameInput.actualFrame_CartanRoot_decomposition
