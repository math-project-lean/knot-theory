import P043OriginalScalarEnergy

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

theorem uniform_bounds
    (hrho : ∀ (j : J), ContDiffOn ℝ ∞
      (fun z : E4 => rho ((normalized809Family x d n S hn w.Q.D7.charts.beta j).projection z))
      (normalized809Family x d n S hn w.Q.D7.charts.beta j).domain)
    (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hbound : ∀ (k : ℕ), k≤m → ∀ (i : (A0).Chart) (z : E4), z∈(A0).domain i →
      coefficientL1 (E := E4) (V := ℝ) (ι := Fin (0+k)) (d := 4)
        (Geometry.GG37.nativeMetricFrame A0 w.Q.D8.metric i z)
        (field A0 w.Q.D8.metric rho k i z)≤B) :
    ∀ (j : J) (k : ℕ), k≤m → ∀ (i : (D7 j).native.Chart) (z : E4),
      z∈(D7 j).native.domain i →
      coefficientL1 (E := E4) (V := ℝ) (ι := Fin (0+k)) (d := 4)
        (Geometry.GG37.nativeMetricFrame (D7 j).native (g j) i z)
        (field (D7 j).native (g j) rho k i z)≤dimensionBudget 4 0 m*B := by
  intro j k hk i z hz
  have hCover := (A0).covers ((D7 j).native.projection i z)
  let i0 : (A0).Chart := Classical.choose hCover
  have hPointSupplier := Classical.choose_spec hCover
  let y : E4 := Classical.choose hPointSupplier
  have hPoint := Classical.choose_spec hPointSupplier
  have hy : y∈(A0).domain i0 := hPoint.1
  have hp : (A0).projection i0 y=(D7 j).native.projection i z := hPoint.2
  have hy' : y∈(D7 j).native.domain i0.succ := hy
  have hp' : (D7 j).native.projection i z=(D7 j).native.projection i0.succ y := hp.symm
  have hscalar : ∀ (v : (D7 j).native.Chart),ContDiffOn ℝ ∞
      (fun z : E4=>rho ((D7 j).native.projection v z)) ((D7 j).native.domain v) := by
    intro v
    exact hrho ((D7 j).charts.finite.index v)
  have hTransport :=
    P043NativeAtlasProjectionReadback.invariant_value_eq_of_projection_eq
      (D7 j).native (D7 j).laws
      (fun v u=>energy (D7 j).native (g j) rho k v u)
      (fun a u hu=>energy_arrow (D7 j).native (g j) rho hscalar k a u hu)
      i i0.succ z y hz hy' hp'
  have hOldEnergy := old_energy x d n S hn anchor w hS rho j k i0 y
  have he := hTransport.trans hOldEnergy
  have hOldCoefficients := energy_eq_coefficients A0 w.Q.D8.metric rho k i0 y hy
  have hsmall : energy (D7 j).native (g j) rho k i z≤B^2 := by
    exact (he.trans hOldCoefficients).le.trans
      ((coefficientEnergy_le_l1_sq _ _).trans
        (pow_le_pow_left₀ (coefficientL1_nonneg _ _) (hbound k hk i0 y hy) 2))
  have hsCoefficients := coefficientL1_sq_le_energy
    (Geometry.GG37.nativeMetricFrame (D7 j).native (g j) i z)
    (field (D7 j).native (g j) rho k i z)
  have hAddedCoefficients := energy_eq_coefficients (D7 j).native (g j) rho k i z hz
  have hs := hsCoefficients.trans
    (congrArg (fun e : ℝ => (4:ℝ)^(0+k)*e) hAddedCoefficients.symm).le
  let D := dimensionBudget 4 0 m
  have hD : 1≤D := dimensionBudget_one_le 4 0 m
  have hd : (4:ℝ)^(0+k)≤D := dimensionBudget_term 4 0 m k hk
  have henergy := energy_nonneg (D7 j).native (g j) rho k i z hz
  have hsq : (coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (g j) i z)
      (field (D7 j).native (g j) rho k i z))^2≤D*B^2 :=
    hs.trans ((mul_le_mul_of_nonneg_right hd henergy).trans
      (mul_le_mul_of_nonneg_left hsmall (le_trans (by norm_num) hD)))
  have hDD : D≤D^2 := by nlinarith
  apply (sq_le_sq₀ (coefficientL1_nonneg _ _) (mul_nonneg (le_trans (by norm_num) hD) hB)).mp
  calc
    _≤D*B^2 := hsq
    _≤D^2*B^2 := mul_le_mul_of_nonneg_right hDD (sq_nonneg B)
    _=(D*B)^2 := (mul_pow D B 2).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedScalarBounds
