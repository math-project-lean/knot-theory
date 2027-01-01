import P037NativeFlatCoefficient
import I17OriginalNativeParallelCovariant
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
open Geometry Geometry.GG26CanonicalFibre Geometry.GG17
open GG28Construction GG29Construction I17FlatCapCoreInternal
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
variable {M : Type v} [TopologicalSpace M] [T2Space M] (A : NativeAtlasData M)


/-- The actual compactly supported native covariant exterior derivative. -/
def nativeFlatD :
    NativeCovariantD A (nativeFibres x d S hS hAb anchor A)
      (nativeAlternating x d S hS hAb anchor A) :=
  parallelCovariantCore A (nativeFibres x d S hS hAb anchor A)
    (nativeAlternating x d S hS hAb anchor A)
    (nativeCoefficients_parallel x d S hS hAb anchor A)

theorem nativeFlatD_literal (k : ℕ)
    (s : EntireDegreeCore A (nativeFibres x d S hS hAb anchor A)
      (nativeAlternating x d S hS hAb anchor A) k)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    ((nativeFlatD x d S hS hAb anchor A) k s).val i z = extDeriv (s.val i) z :=
  parallelCovariantCore_readback A _ _ (nativeCoefficients_parallel x d S hS hAb anchor A)
    k s i z hz

theorem nativeFlatD_square (k : ℕ) :
    ((nativeFlatD x d S hS hAb anchor A) (k+1)).comp
      ((nativeFlatD x d S hS hAb anchor A) k) = 0 :=
  parallelCovariantCore_square A _ _ (nativeCoefficients_parallel x d S hS hAb anchor A) k

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
