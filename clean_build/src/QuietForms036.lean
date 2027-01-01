import StripBound036
import CapSelectedZero
import TargetRealize
import DiagonalZero036
import OppositeExact036
import LocalDensity
import ClosedIntersection036
import LinearDefect036
import QuadraticDefect036
import ColourMass036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)

variable (R : ι → Plane → Frame4)

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

def cut_geometry (r : M → ℝ) : Prop :=
  energy_book C ρ R ∧ volume_charts C ρ μ ∧ Continuous r ∧
  (∀ t, IsCompact {p | r p ≤ t}) ∧ has_bands C R r ∧
  (∀ a : NForm M 0, bounded_oscillation C R μ r a) ∧
  μ univ = ⊤ ∧ PreconnectedSpace M

def exterior_solution (K : Set M) (a : NForm M 1) : Prop :=
  weak_div C R μ a ∧ ∃ b : NForm M 2, supportF b ⊆ K ∧ polar C R (b-dForm a) (-1)

def roll (H : M → ℝ) (q : ℝ) (a : NForm M 1) (s : ℝ) :=
  ∫ p, curtain (H p - (q+s))^2 * field_pair C R a a p ∂μ

def tilt_control (H : M → ℝ) : Prop :=
  ∀ K : Set M, IsCompact K → ∃ q : ℝ,
    ∀ a : NForm M 1, exterior_solution C R μ K a → ∀ c : ℝ, 0 < c →
      ConvexOn ℝ (Ici 0) (fun s => Real.exp (-c*s) * roll C R μ H q a s)

def sample_mass (n : ℕ) (H : M → ℝ) (q : ℝ) (m : M → ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, let v := fun p => curtain (H p - (q+i))^2 * m p
    Integrable v μ ∧ (∫ p, v p ∂μ) = (n:ℝ) * F i ^ 2

theorem sample_growth (r : M → ℝ) (h : cut_geometry C ρ R μ r)
    (n : ℕ) (H : M → ℝ) (he : ∀ p, 0 < r p → H p = r p)
    (q : ℝ) (m : M → ℝ) (F : ℕ → ℝ) (hs : sample_mass μ n H q m F)
    (hb : ∀ i, F i ^ 2 ≤ F 0 ^ 2)
    (a : NForm M 1) (ha : ∀ p, field_pair C R a a p ≤ m p) :
    linear_mass C R μ r a ∧ slab_bound C R μ r a := by
  exact strip_bounds μ r H (field_pair C R a a) m h.2.2.1 h.2.2.2.1 he
    (field_cont C ρ R h.1 a a) (field_nonneg C ρ R h.1 a) ha q (n*F 0^2)
      (fun j => (hs j).1)
      (fun j => (hs j).2.trans_le (mul_le_mul_of_nonneg_left (hb j) (Nat.cast_nonneg n)))

theorem quiet_one (r : M → ℝ) (h : cut_geometry C ρ R μ r)
    (a : NForm M 1) (hw : weak_div C R μ a) (hb : slab_bound C R μ r a)
    (hex : ∃ u : NForm M 0, dForm u = a) : a = 0 := by
  obtain ⟨u,rfl⟩ := hex
  exact signal_slab_zero C ρ R μ h.1 r h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    u hw hb (h.2.2.2.2.2.1 u)

theorem quiet_zero (r : M → ℝ) (h : cut_geometry C ρ R μ r)
    (a : NForm M 0) (hw : weak_div C R μ (dForm a))
    (hi : Integrable (fun p => ‖signal a p‖^2) μ) : a = 0 := by
  letI : PreconnectedSpace M := h.2.2.2.2.2.2.2
  exact signal_mass_zero C ρ R μ h.1 r h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 a hw hi h.2.2.2.2.2.2.1

theorem quiet_two (r : M → ℝ) (h : cut_geometry C ρ R μ r)
    (a : NForm M 2) (ha : polar C R a 1) (hi : Integrable (cross C ρ a a) μ)
    (hex : ∃ b : NForm M 1, dForm b = a ∧ quadratic_mass C R μ r b) : a = 0 := by
  obtain ⟨b,rfl,hb⟩ := hex
  exact quadratic_defect C ρ R μ h.1 h.2.1 r h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 b hb ha hi

#print axioms cut_geometry
#print axioms exterior_solution
#print axioms roll
#print axioms tilt_control
#print axioms sample_mass
#print axioms sample_growth
#print axioms quiet_one
#print axioms quiet_zero
#print axioms quiet_two
end Knot036.Tail
end
