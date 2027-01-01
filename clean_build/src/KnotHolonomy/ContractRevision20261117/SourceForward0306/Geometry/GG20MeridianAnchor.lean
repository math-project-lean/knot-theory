import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20PrimitiveKernel
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.Unknotting.KnotType
open DifferentialGeometry.Topology

def actualMeridianAnchorHomotopy (a b : Circle) : (meridianCircle a).Homotopy (meridianCircle b) := by
  let p : Path a b := (PathConnectedSpace.joined a b).somePath
  exact {
    toFun := fun tz => (p tz.1,tz.2)
    continuous_toFun := (p.continuous.comp continuous_fst).prodMk continuous_snd
    map_zero_left := fun z => by simp [meridianCircle]
    map_one_left := fun z => by simp [meridianCircle] }

theorem originalPositiveMeridian_anchor_independent (K : Representative) (a b : Circle) :
    originalExteriorPositiveMeridianClass K a = originalExteriorPositiveMeridianClass K b := by
  have hm := integralSingularHomologyMap_homotopic 1 ⟨actualMeridianAnchorHomotopy a b⟩
  exact congrArg (fun L => torusExteriorMap K (L positiveCircleClass)) hm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.originalPositiveMeridian_anchor_independent
