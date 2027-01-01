import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartPosting
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinGlobalReturn
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNormalCoefficient
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceNativePositiveMeridianLift SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GG13 GG14 GG17 GG21PositiveAxisPoint GG21PositiveNormalWinding GG21FullChartPosting GG21WithinPacket

def originalNormalCoefficient (nu : ℕ) (v : E2) : ℂ := complexToNative.symm (coverMap nu v)

theorem originalNormalCoefficient_norm (nu : ℕ) (v : E2) : ‖originalNormalCoefficient nu v‖=‖v‖ := by
  change ‖Complex.orthonormalBasisOneI.repr.symm (coverMap nu v)‖=‖v‖
  rw [Complex.orthonormalBasisOneI.repr.symm.norm_map,coverMap_norm]

theorem originalNormalCoefficient_nonzero (nu : ℕ) (v : E2) (hv : v≠0) :
    originalNormalCoefficient nu v≠0 := by
  intro h
  have hn := originalNormalCoefficient_norm nu v
  rw [h,norm_zero] at hn
  exact hv (norm_eq_zero.mp hn.symm)

theorem native_loop_coefficient_readback (nu : ℕ) (v : E2) (t : unitInterval) :
    complexToNative (originalNormalCoefficient nu v * (Circle.exp (2*Real.pi*(t:ℝ)) : ℂ)) =
      nativePositiveNormalLoop (coverMap nu v) t := by
  change Complex.orthonormalBasisOneI.repr
    (originalNormalCoefficient nu v * Complex.exp (((2*Real.pi*(t:ℝ)):ℝ)*Complex.I)) =
    Complex.orthonormalBasisOneI.repr
      (Complex.exp (((2*Real.pi*(t:ℝ)):ℝ)*Complex.I) * originalNormalCoefficient nu v)
  rw [mul_comm]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (anchor : Circle) (ε : ℝ) (hε : 0<ε)

def postingSize : ℝ := min ε (chartRadius S anchor)
include hε in
theorem postingSize_pos : 0<postingSize S anchor ε := lt_min hε (chartRadius_pos S anchor)

def postedPacket := withinPacket S hS hAb anchor (postingSize S anchor ε) (postingSize_pos S anchor ε hε)

theorem postedPacket_coefficient_bound :
    ‖originalNormalCoefficient nu (postedPacket S hS hAb anchor ε hε).normal‖ < chartRadius S anchor := by
  rw [originalNormalCoefficient_norm]
  exact (withinPacket_small S hS hAb anchor (postingSize S anchor ε)
    (postingSize_pos S anchor ε hε)).1.trans_le (min_le_right _ _)

theorem postedPacket_coefficient_nonzero :
    originalNormalCoefficient nu (postedPacket S hS hAb anchor ε hε).normal≠0 :=
  originalNormalCoefficient_nonzero nu _ (postedPacket S hS hAb anchor ε hε).normal_ne
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNormalCoefficient
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNormalCoefficient.native_loop_coefficient_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNormalCoefficient.postedPacket_coefficient_bound
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNormalCoefficient.postedPacket_coefficient_nonzero
