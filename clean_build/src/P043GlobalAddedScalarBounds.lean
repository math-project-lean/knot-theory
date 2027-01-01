import P043OriginalScalarUniformBounds

set_option linter.unusedSectionVars false
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedScalarBounds
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open P043NativeScalarJets P043NativeTensorAlgebra NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
attribute [local instance] scalarBoundsTopology scalarBoundsHausdorff
local notation "J" => Normalized809Index x d n S
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "g" j => (P043GlobalAddedChartData.D8 x d n S hn anchor w hS j).metric
local notation "A0" => w.Q.D7.native
variable (rho : ActualTwoCapAttachment x d S.completion→ℝ)

theorem actual_bounds (m : ℕ) :
    ∃B : ℝ,0≤B ∧ ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (g j) i z)
        (field (D7 j).native (g j) (P043RotationPhysicalCutoff.fC x d n S hn anchor w.B) k i z)≤B ∧
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (g j) i z)
        (field (D7 j).native (g j) (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B) k i z)≤B := by
  have hFSupplier := P043CompactCutoffCovariantBounds.paired_f_covariant_bounds x d n S hn anchor w m
  have hGSupplier := P043CompactCutoffCovariantBounds.paired_g_covariant_bounds x d n S hn anchor w m
  let Bf : ℝ := Classical.choose hFSupplier
  have hBf : 0 ≤ Bf := (Classical.choose_spec hFSupplier).1
  have hf := (Classical.choose_spec hFSupplier).2
  let Bg : ℝ := Classical.choose hGSupplier
  have hBg : 0 ≤ Bg := (Classical.choose_spec hGSupplier).1
  have hg := (Classical.choose_spec hGSupplier).2
  let B := max Bf Bg
  have hB : 0≤B := hBf.trans (le_max_left _ _)
  have hdim : 0≤dimensionBudget 4 0 m := le_trans (by norm_num) (dimensionBudget_one_le 4 0 m)
  have hb : w.Q.D7.charts.beta=w.B.D.charts.beta :=
    congrArg (fun D : GG07Data x d n S hn=>D.charts.beta) w.chart_eq
  have hfs : ∀j,ContDiffOn ℝ ∞
      (fun z=>P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
        ((normalized809Family x d n S hn w.Q.D7.charts.beta j).projection z))
      (normalized809Family x d n S hn w.Q.D7.charts.beta j).domain := by
    intro j
    simpa only [hb,Function.comp_def] using
      P043RotationPhysicalCutoff.compact_f_smooth x d n S hn anchor w.B j
  have hgs : ∀j,ContDiffOn ℝ ∞
      (fun z=>P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
        ((normalized809Family x d n S hn w.Q.D7.charts.beta j).projection z))
      (normalized809Family x d n S hn w.Q.D7.charts.beta j).domain := by
    intro j
    simpa only [hb,Function.comp_def] using
      P043RotationPhysicalCutoff.compact_g_smooth x d n S hn anchor w.B j
  refine ⟨dimensionBudget 4 0 m*B,mul_nonneg hdim hB,?_⟩
  intro j k hk i z hz
  constructor
  · exact uniform_bounds x d n S hn anchor w hS _ hfs m B hB
      (fun k hk i z hz=>(hf k hk i z hz).trans (le_max_left _ _)) j k hk i z hz
  · exact uniform_bounds x d n S hn anchor w hS _ hgs m B hB
      (fun k hk i z hz=>(hg k hk i z hz).trans (le_max_right _ _)) j k hk i z hz

#print axioms uniform_bounds
#print axioms actual_bounds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedScalarBounds
