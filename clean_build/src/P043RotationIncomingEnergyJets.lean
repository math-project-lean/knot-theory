import P043RotationIncomingEnergyBase


/-! Every rank and order of the actual incoming physical finite-quotient
core has its literal old auxiliary native energy. The common augmented
atlas reads the unchanged original metric and connection, including the
cap tip, ramification axis and complete attached tail. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original Geometry.GG26CanonicalFibre
open P037OriginalFlat P037ActualNative P037IncomingAuxiliary P037IncomingGeometry
open P043RotationNativeCoordinates P043RotationAugmentedMetric P043RotationAugmentedCore
open NativeFiniteJets P039FlatSignedSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local notation "cs" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cov0" => P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cov" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal cov0
local notation "g" => P037IncomingOriented.nativeMetric x d n hn S anchor B hS
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "D" => P043IncomingPhysicalAtlas.cover x d n
local notation "Aq" => P043IncomingPhysicalAtlas.atlas x d n
local notation "gq" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "V" => InitialFibre x d S hS hAb anchor
local instance incomingEnergyJetsFibreNormed : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance incomingEnergyJetsFibreInner : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "Bc" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 D
local notation "R" q => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 D q
local notation "ConnQ" => coefficients x d S hS hAb anchor Aq gq

local notation "Aa" => atlas (𝓡 4) C L
local notation "ga" => metric (𝓡 4) C cov g L
local notation "ConnA" => coefficients x d S hS hAb anchor Aa ga

theorem new_jet {q : ℕ} (s : QuotientCore x d n S hS hAb anchor D26 q)
    (a : ℕ) (z : NativeE 4) :
    letI := cs
    orderedCovariantTensorJet ConnA (augmentedCore x d n hn S hS hAb anchor B D26 s)
      a (.inr ()) z = orderedCovariantTensorJet ConnQ s a () z := by
  letI := cs
  induction a generalizing z with
  | zero=>
    exact (core_new x d S hS hAb anchor (𝓡 4) C cov L
      (oldCore x d n hn S hS hAb anchor B D26 s) z).trans
      (oldCore_global x d n hn S hS hAb anchor B D26 s z)
  | succ a ih=>
    have ha := orderedCovariantTensorJet_succ
      (Rq:=P037OriginalFlat.nativeOrdered x d S hS hAb anchor Aa q) ConnA
      (augmentedCore x d n hn S hS hAb anchor B D26 s) a (.inr ()) z
    have hb := orderedCovariantTensorJet_succ (Rq:=R q) ConnQ s a () z
    have he := funext ih
    have hm := congrArg
      (fun T : NativeE 4→NativeOrdered 4 (q+a) V =>
        orderedCovariantTensor ConnA (.inr ()) T z) he
    have hs := new_step x d n hn S hS hAb anchor B
      (orderedCovariantTensorJet ConnQ s a ()) z
    exact ha.trans (hm.trans (hs.trans hb.symm))

#print axioms new_jet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingEnergy
end
