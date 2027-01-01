import KnotHolonomy.ContractRevision20261028.Task0306
import KnotHolonomy.ContractRevision20261020.FullRealLTReuse
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff unitInterval

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryRootCharacter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts FloerObjects
open KnotHolonomy.ProofPlan.W03_06.FullRealLTAlgebra
/-- Nonresonance is an output of the ORIGINAL strict spectral interval.
The existing real sine bound and exact chord identity are reused. -/
theorem targetSpectralUnit_ne_one (x : TargetSpectralPoint) :
    spectralUnit (x.omega : ℝ)≠1 := by
  have hs : 1<2*(x.m : ℝ)*Real.sin (2*Real.pi*(x.omega : ℝ)) :=
    full_real_sine_inequality (x.m : ℝ) (x.omega : ℝ) (by exact_mod_cast x.hm)
      (by simpa [TargetSpectralPoint.omega,KnotHolonomy.Dots.Interface.parameterHolonomy,
        KnotHolonomy.birthFrequency] using x.spectral.1)
      x.parameter.property.2
  have hsin : Real.sin (2*Real.pi*(x.omega : ℝ))≠0 := by
    intro hzero
    rw [hzero,mul_zero] at hs
    norm_num at hs
  intro hphase
  have hre : (spectralUnit (x.omega : ℝ)).re=1 := by
    simpa only [Complex.one_re] using congrArg Complex.re hphase
  have hc := spectral_chord (x.omega : ℝ)
  change 2-2*(spectralUnit (x.omega : ℝ)).re=
    4*Real.sin (2*Real.pi*(x.omega : ℝ))^2 at hc
  rw [hre] at hc
  nlinarith [sq_pos_of_ne_zero hsin]
end KnotHolonomy.ContractRevision20261031.ActualBoundaryRootCharacter
end
