import I07OriginalLocalAtlas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalCutoffs

abbrev Point := EuclideanSpace ℝ (Fin 4)

/-- A radius selected inside the actual original full uniformizer. -/
def radius {U : Set Point} (hU : IsOpen U) (x : U) : ℝ :=
  (Metric.isOpen_iff.mp hU x x.property).choose / 8

theorem radius_pos {U : Set Point} (hU : IsOpen U) (x : U) : 0 < radius hU x := by
  exact div_pos (Metric.isOpen_iff.mp hU x x.property).choose_spec.1 (by norm_num)

theorem closedBall_six_radius_subset {U : Set Point} (hU : IsOpen U) (x : U) :
    Metric.closedBall (x : Point) (6 * radius hU x) ⊆ U := by
  intro y hy
  apply (Metric.isOpen_iff.mp hU x x.property).choose_spec.2
  change dist y (x : Point) < (Metric.isOpen_iff.mp hU x x.property).choose
  have hp := (Metric.isOpen_iff.mp hU x x.property).choose_spec.1
  have hd : dist y (x : Point) ≤ 6 * radius hU x := hy
  dsimp [radius] at hd
  linarith

def chi0Bump {U : Set Point} (hU : IsOpen U) (x : U) : ContDiffBump (x : Point) where
  rIn := radius hU x
  rOut := 2 * radius hU x
  rIn_pos := radius_pos hU x
  rIn_lt_rOut := by have := radius_pos hU x; linarith

def chi1Bump {U : Set Point} (hU : IsOpen U) (x : U) : ContDiffBump (x : Point) where
  rIn := 3 * radius hU x
  rOut := 4 * radius hU x
  rIn_pos := by have := radius_pos hU x; linarith
  rIn_lt_rOut := by have := radius_pos hU x; linarith

def etaBump {U : Set Point} (hU : IsOpen U) (x : U) : ContDiffBump (x : Point) where
  rIn := 5 * radius hU x
  rOut := 6 * radius hU x
  rIn_pos := by have := radius_pos hU x; linarith
  rIn_lt_rOut := by have := radius_pos hU x; linarith

def chi0 {U : Set Point} (hU : IsOpen U) (x : U) : Point → ℝ := chi0Bump hU x

def chi1 {U : Set Point} (hU : IsOpen U) (x : U) : Point → ℝ := chi1Bump hU x

def eta {U : Set Point} (hU : IsOpen U) (x : U) : Point → ℝ := etaBump hU x

theorem cutoff_smooth {U : Set Point} (hU : IsOpen U) (x : U) :
    ContDiff ℝ ∞ (chi0 hU x) ∧ ContDiff ℝ ∞ (chi1 hU x) ∧ ContDiff ℝ ∞ (eta hU x) :=
  ⟨(chi0Bump hU x).contDiff, (chi1Bump hU x).contDiff, (etaBump hU x).contDiff⟩

theorem cutoff_compact {U : Set Point} (hU : IsOpen U) (x : U) :
    HasCompactSupport (chi0 hU x) ∧ HasCompactSupport (chi1 hU x) ∧ HasCompactSupport (eta hU x) :=
  ⟨(chi0Bump hU x).hasCompactSupport, (chi1Bump hU x).hasCompactSupport,
    (etaBump hU x).hasCompactSupport⟩

theorem cutoff_support_inside {U : Set Point} (hU : IsOpen U) (x : U) :
    tsupport (chi0 hU x) ⊆ U ∧ tsupport (chi1 hU x) ⊆ U ∧ tsupport (eta hU x) ⊆ U := by
  have hr := radius_pos hU x
  have h0 : tsupport (chi0 hU x) = Metric.closedBall (x : Point) (2 * radius hU x) :=
    (chi0Bump hU x).tsupport_eq
  have h1 : tsupport (chi1 hU x) = Metric.closedBall (x : Point) (4 * radius hU x) :=
    (chi1Bump hU x).tsupport_eq
  have he : tsupport (eta hU x) = Metric.closedBall (x : Point) (6 * radius hU x) :=
    (etaBump hU x).tsupport_eq
  rw [h0,h1,he]
  exact ⟨(Metric.closedBall_subset_closedBall (by linarith)).trans (closedBall_six_radius_subset hU x),
    (Metric.closedBall_subset_closedBall (by linarith)).trans (closedBall_six_radius_subset hU x),
    closedBall_six_radius_subset hU x⟩

theorem chi1_one_near_chi0 {U : Set Point} (hU : IsOpen U) (x : U)
    (y : Point) (hy : y ∈ tsupport (chi0 hU x)) : chi1 hU x =ᶠ[𝓝 y] 1 := by
  apply (chi1Bump hU x).eventuallyEq_one_of_mem_ball
  rw [(show tsupport (chi0 hU x) = Metric.closedBall (x : Point) (2 * radius hU x) from
    (chi0Bump hU x).tsupport_eq)] at hy
  change dist y (x : Point) < 3 * radius hU x
  have hd : dist y (x : Point) ≤ 2 * radius hU x := hy
  have hp := radius_pos hU x
  linarith

theorem eta_one_near_chi1 {U : Set Point} (hU : IsOpen U) (x : U)
    (y : Point) (hy : y ∈ tsupport (chi1 hU x)) : eta hU x =ᶠ[𝓝 y] 1 := by
  apply (etaBump hU x).eventuallyEq_one_of_mem_ball
  rw [(show tsupport (chi1 hU x) = Metric.closedBall (x : Point) (4 * radius hU x) from
    (chi1Bump hU x).tsupport_eq)] at hy
  change dist y (x : Point) < 5 * radius hU x
  have hd : dist y (x : Point) ≤ 4 * radius hU x := hy
  have hp := radius_pos hU x
  linarith

def lowFrequencyBump : ContDiffBump (0 : Point) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The same real even high-frequency cutoff used in q and b. -/
def highFrequency (ξ : Point) : ℝ := 1 - lowFrequencyBump ξ

theorem highFrequency_smooth : ContDiff ℝ ∞ highFrequency :=
  contDiff_const.sub lowFrequencyBump.contDiff

theorem highFrequency_even (ξ : Point) : highFrequency (-ξ) = highFrequency ξ := by
  simp only [highFrequency, lowFrequencyBump.neg]

theorem highFrequency_zero_near_zero : highFrequency =ᶠ[𝓝 (0 : Point)] 0 := by
  filter_upwards [lowFrequencyBump.eventuallyEq_one] with ξ hξ
  simp only [highFrequency, hξ, Pi.one_apply, sub_self, Pi.zero_apply]

theorem highFrequency_one_outside (ξ : Point) (hξ : 2 ≤ ‖ξ‖) : highFrequency ξ = 1 := by
  have hz : lowFrequencyBump ξ = 0 := lowFrequencyBump.zero_of_le_dist (by simpa [lowFrequencyBump] using hξ)
  simp [highFrequency, hz]

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)

def originalChi0 (x : I07OriginalLocalAtlas.domain S s) : Point → ℝ :=
  chi0 ((I07OriginalLocalAtlas.atlas S s).domain_open ()) x

def originalChi1 (x : I07OriginalLocalAtlas.domain S s) : Point → ℝ :=
  chi1 ((I07OriginalLocalAtlas.atlas S s).domain_open ()) x

def originalEta (x : I07OriginalLocalAtlas.domain S s) : Point → ℝ :=
  eta ((I07OriginalLocalAtlas.atlas S s).domain_open ()) x

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalCutoffs
