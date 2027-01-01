import P043RotationIncomingEnergyPairing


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
local instance incomingEnergyFinalFibreNormed : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance incomingEnergyFinalFibreInner : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "Bc" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 D
local notation "R" q => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 D q
local notation "ConnQ" => coefficients x d S hS hAb anchor Aq gq

local notation "Aa" => atlas (𝓡 4) C L
local notation "ga" => metric (𝓡 4) C cov g L
local notation "ConnA" => coefficients x d S hS hAb anchor Aa ga

/-! Literal, reducible names for the two unchanged native energy applications.
These abbreviations preserve the original quotient and old auxiliary data. -/
private abbrev incomingQuotientEnergyLiteral {q : ℕ} (s : QuotientCore x d n S hS hAb anchor D26 q)
    (a : ℕ) (y : NativeE 4) : ℝ :=
  letI := cs
  @nativeJetEnergy (ActualIncomingNativeCap x d) inferInstance Aq
    (nativeFibres x d S hS hAb anchor Aq)
    (fun _ => P043InitialFibreInstances.normed x d S hS hAb anchor)
    (fun _ => P043InitialFibreInstances.inner x d S hS hAb anchor)
    Bc q (R q) ConnQ gq s a () y

private abbrev incomingOldEnergyLiteral {q : ℕ} (s : QuotientCore x d n S hS hAb anchor D26 q)
    (a : ℕ) (i : P037IncomingGeometry.ChartIndex × Bool) (z : NativeE 4) : ℝ :=
  letI := cs
  @nativeJetEnergy (ActualIncomingNativeCap x d) inferInstance
    (P037NativeAtlas.ofDiffeomorphicCover (𝓡 4) C cov)
    (nativeFibres x d S hS hAb anchor
      (P037NativeAtlas.ofDiffeomorphicCover (𝓡 4) C cov))
    (fun _ => P043InitialFibreInstances.normed x d S hS hAb anchor)
    (fun _ => P043InitialFibreInstances.inner x d S hS hAb anchor)
    (nativeCoefficients x d S hS hAb anchor
      (P037NativeAtlas.ofDiffeomorphicCover (𝓡 4) C cov)) q
    (nativeOrdered x d S hS hAb anchor
      (P037NativeAtlas.ofDiffeomorphicCover (𝓡 4) C cov) q)
    (coefficients x d S hS hAb anchor
      (P037NativeAtlas.ofDiffeomorphicCover (𝓡 4) C cov) g) g
    (oldCore x d n hn S hS hAb anchor B D26 s) a i z

theorem original_energy {q : ℕ} (s : QuotientCore x d n S hS hAb anchor D26 q)
    (a : ℕ) (i : P037IncomingGeometry.ChartIndex × Bool) (z : NativeE 4) :
    letI := cs
    z∈(C i).target →
    incomingQuotientEnergyLiteral x d n hn S hS hAb anchor B D26 s a
      (L ((C i).symm z)) =
    incomingOldEnergyLiteral x d n hn S hS hAb anchor B D26 s a i z := by
  letI := cs
  intro hz
  unfold incomingQuotientEnergyLiteral incomingOldEnergyLiteral
  let y := L ((C i).symm z)
  have hL : (L).symm y = (C i).symm z :=
    (L).symm_apply_apply ((C i).symm z)
  have hy : y∈(globalChart (𝓡 4) C L i).source := by
    refine ⟨mem_univ _, ?_⟩
    change (L).symm y∈(C i).source
    exact Eq.mpr
      (congrArg (fun p : ActualIncomingNativeCap x d => p∈(C i).source) hL)
      ((C i).map_target hz)
  have he : globalChart (𝓡 4) C L i y=z := by
    change C i ((L).symm y)=z
    exact (congrArg (fun p : ActualIncomingNativeCap x d => (C i) p) hL).trans
      ((C i).right_inv hz)
  have hcross := P043RotationAugmentedJets.actual_pairing_cross x d S hS hAb anchor
    (𝓡 4) C cov g L (oldCore x d n hn S hS hAb anchor B D26 s)
    (oldCore x d n hn S hS hAb anchor B D26 s) a i y hy
  have hnew := new_pairing x d n hn S hS hAb anchor B D26 s s a y
  have hz' : globalChart (𝓡 4) C L i y∈(C i).target :=
    Eq.mpr (congrArg (fun v : NativeE 4 => v∈(C i).target) he) hz
  have hq := nativeJetPairing_self_eq_energy (Rq := R q)
    ConnQ gq s a () y (mem_univ y)
  have hold := nativeJetPairing_self_eq_energy
    (Rq := nativeOrdered x d S hS hAb anchor
      (P037NativeAtlas.ofDiffeomorphicCover (𝓡 4) C cov) q)
    (coefficients x d S hS hAb anchor
      (P037NativeAtlas.ofDiffeomorphicCover (𝓡 4) C cov) g) g
    (oldCore x d n hn S hS hAb anchor B D26 s) a i
    (globalChart (𝓡 4) C L i y) hz'
  have hpoint := congrArg
    (incomingOldEnergyLiteral x d n hn S hS hAb anchor B D26 s a i) he
  exact hq.symm.trans (hnew.symm.trans (hcross.trans (hold.trans hpoint)))

#print axioms original_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingEnergy
end
