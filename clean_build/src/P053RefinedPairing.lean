import P053RefinedJets
import P053FlatConnectionArrow
import P053RefinedPhysicalCore
import P053RawAtlasScalarDescent
import P053SignedGlobalPairing

/-! The actual raw compact core and its original sign-refinement have
identical full finite-jet pairings on the same physical measure. No extra
normalization, auxiliary measure, or norm comparison is introduced. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Set Function Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedPairing
open P037NativeAtlas P037OrientedCharts P037OrientedGeometry P037OriginalFlat
open P053RefinedCore NativeFiniteJets NativeTargetJets
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
local notation "V" => InitialFibre x d S hS hAb anchor


variable {M ι : Type v} [TopologicalSpace M] [T2Space M]
  {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type r} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM) {m : ℕ} [NeZero m]
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source)
  (cal : CalibrationData I C)
local notation "Raw" => ofDiffeomorphicCover I C cover
local notation "PlusC" => P037OrientedGeometry.charts I C cal
local notation "PlusCover" => P037OrientedGeometry.charts_cover I C cal cover
local notation "Plus" => P037OrientedGeometry.atlas I C cal cover
local notation "Core" q => AtlasCore x d S hS hAb anchor I C cover q
local notation "RawR" q => nativeOrdered x d S hS hAb anchor Raw q
local notation "PlusR" q => nativeOrdered x d S hS hAb anchor Plus q

def rawOrdered (q : ℕ) (s : Core q) :=
  alternatingCoreToOrdered (nativeAlternating x d S hS hAb anchor Raw q) (RawR q) s

def plusOrdered (q : ℕ) (s : Core q) :=
  alternatingCoreToOrdered (nativeAlternating x d S hS hAb anchor Plus q) (PlusR q)
    (refineCore x d S hS hAb anchor I C cover cal q s)

variable (g : NativeMetricData (ofDiffeomorphicCover I C cover))
local notation "G" => P037OrientedGeometry.metric I C cal cover g
local notation "RC" => P053.SignedGlobalJets.connection Raw g V
local notation "PC" => P053.SignedGlobalJets.connection Plus G V

theorem pairing_readback (q order : ℕ) (s t : Core q) (a : ι × Bool)
    (z : NativeE m) (hz : z ∈ (Plus).domain a) :
    nativeJetPairing PC G (plusOrdered x d S hS hAb anchor I C cover cal q s)
      (plusOrdered x d S hS hAb anchor I C cover cal q t) order a z =
    nativeJetPairing RC g (rawOrdered x d S hS hAb anchor I C cover q s)
      (rawOrdered x d S hS hAb anchor I C cover q t) order a.1 ((signEquiv (m:=m) a.2).symm z) := by
  refine (P053RefinedJets.pairing I C cover cal g V a
    (nativeCoefficients x d S hS hAb anchor Raw) (nativeCoefficients x d S hS hAb anchor Plus)
    (RawR q) (PlusR q)
    (rawOrdered x d S hS hAb anchor I C cover q s) (rawOrdered x d S hS hAb anchor I C cover q t)
    (plusOrdered x d S hS hAb anchor I C cover cal q s) (plusOrdered x d S hS hAb anchor I C cover cal q t)
    ?_ ?_ order z hz).symm
  · intro y hy v
    change s.val a.1 ((signEquiv (m:=m) a.2).symm y)
      (fun j => (signEquiv (m:=m) a.2).symm (v j)) =
        (refineCore x d S hS hAb anchor I C cover cal q s).val a y v
    exact (refineCore_readback x d S hS hAb anchor I C cover cal q s a y hy v).symm
  · intro y hy v
    change t.val a.1 ((signEquiv (m:=m) a.2).symm y)
      (fun j => (signEquiv (m:=m) a.2).symm (v j)) =
        (refineCore x d S hS hAb anchor I C cover cal q t).val a y v
    exact (refineCore_readback x d S hS hAb anchor I C cover cal q t a y hy v).symm

variable [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
local notation "LR" => P053.RawAtlasScalarDescent.liftComplete_of_diffeomorphicCover I C cover
local notation "LP" => P053.RawAtlasScalarDescent.liftComplete_of_diffeomorphicCover I PlusC PlusCover
local notation "hRC" => P053.SignedGlobalJets.connection_smooth Raw g V
local notation "hPC" => P053.SignedGlobalJets.connection_smooth Plus G V
local notation "hRG" => P053.SignedGlobalJets.christoffel_smooth Raw g V
local notation "hPG" => P053.SignedGlobalJets.christoffel_smooth Plus G V
local notation "hR" => firstArrow x d S hS hAb anchor Raw g
local notation "hP" => firstArrow x d S hS hAb anchor Plus G

def rawPairingField (q order : ℕ) (s t : Core q) : M → ℝ :=
  P053.RawAtlasScalarDescent.globalJetPairingField (R := RawR q) LR RC g hRC hRG hR order μ
    (rawOrdered x d S hS hAb anchor I C cover q s) (rawOrdered x d S hS hAb anchor I C cover q t)

def plusPairingField (q order : ℕ) (s t : Core q) : M → ℝ :=
  P053.RawAtlasScalarDescent.globalJetPairingField (R := PlusR q) LP PC G hPC hPG hP order μ
    (plusOrdered x d S hS hAb anchor I C cover cal q s) (plusOrdered x d S hS hAb anchor I C cover cal q t)

theorem field_readback (q order : ℕ) (s t : Core q) :
    plusPairingField x d S hS hAb anchor I C cover cal g μ q order s t =
      rawPairingField x d S hS hAb anchor I C cover g μ q order s t := by
  funext p
  obtain ⟨a,ha⟩ := PlusCover p
  let z := PlusC a p
  have hz : z ∈ (Plus).domain a := (PlusC a).map_source ha
  have hp : (Plus).projection a z = p := (PlusC a).left_inv ha
  have hr : (Raw).projection a.1 ((signEquiv (m:=m) a.2).symm z) = p := hp
  have hzr : (signEquiv (m:=m) a.2).symm z ∈ (Raw).domain a.1 :=
    P037OrientedMetric.refined_target_raw I C cal.sign cal.locally_constant a z hz
  calc
    _ = nativeJetPairing PC G (plusOrdered x d S hS hAb anchor I C cover cal q s)
        (plusOrdered x d S hS hAb anchor I C cover cal q t) order a z :=
      ((congrArg (plusPairingField x d S hS hAb anchor I C cover cal g μ q order s t) hp).symm).trans
        (P053.RawAtlasScalarDescent.globalJetPairingField_read LP PC G hPC hPG hP order μ _ _ a z hz)
    _ = nativeJetPairing RC g (rawOrdered x d S hS hAb anchor I C cover q s)
        (rawOrdered x d S hS hAb anchor I C cover q t) order a.1 ((signEquiv (m:=m) a.2).symm z) :=
      pairing_readback x d S hS hAb anchor I C cover cal g q order s t a z hz
    _ = _ :=
      (P053.RawAtlasScalarDescent.globalJetPairingField_read LR RC g hRC hRG hR order μ _ _ a.1 _ hzr).symm.trans
        (congrArg (rawPairingField x d S hS hAb anchor I C cover g μ q order s t) hr)

def rawForm (q order : ℕ) :=
  P053.RawAtlasScalarDescent.globalFiniteJetPreInner (R := RawR q) LR RC g hRC hRG hR order μ

def plusForm (q order : ℕ) :=
  P053.RawAtlasScalarDescent.globalFiniteJetPreInner (R := PlusR q) LP PC G hPC hPG hP order μ

theorem inner_readback (q order : ℕ) (s t : Core q) :
    (plusForm x d S hS hAb anchor I C cover cal g μ q order).inner
      (plusOrdered x d S hS hAb anchor I C cover cal q s) (plusOrdered x d S hS hAb anchor I C cover cal q t) =
    (rawForm x d S hS hAb anchor I C cover g μ q order).inner
      (rawOrdered x d S hS hAb anchor I C cover q s) (rawOrdered x d S hS hAb anchor I C cover q t) := by
  change (∫ p,plusPairingField x d S hS hAb anchor I C cover cal g μ q order s t p ∂μ) =
    ∫ p,rawPairingField x d S hS hAb anchor I C cover g μ q order s t p ∂μ
  rw [field_readback x d S hS hAb anchor I C cover cal g μ q order s t]

#print axioms firstArrow
#print axioms pairing_readback
#print axioms field_readback
#print axioms inner_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedPairing
end
