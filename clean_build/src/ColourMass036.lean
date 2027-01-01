import ColourSquares036
import DualSheet036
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

variable {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
local notation "O" => NativeOrdered 4 1 W
local notation "AA" => NativeAlternating 4 2 W
local notation "TT" => W × NativeAlternating 4 2 W

variable (A B : W →L[ℝ] ℂ)
    (hh : ∀ v w, inner ℝ v w = inner ℝ (A v) (A w) + inner ℝ (B v) (B w))

def stream (a b : NForm M 1) (p : M) := field_pair C R a a p + field_pair C R b b p

def pool (u v : NForm M 0) (a b : NForm M 2) (p : M) :=
  ‖signal u p‖^2 + ‖signal v p‖^2 + cross C ρ a a p + cross C ρ b b p

include hh in
theorem stream_eq (h : energy_book C ρ R) (s : ι → Plane → O)
    (a b : NForm M 1)
    (ha : chart_field C a (fun i z => view1 A (s i z)))
    (hb : chart_field C b (fun i z => view1 B (s i z)))
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) :
    stream C R a b ((C i).symm z) = ∑ j, ‖s i z ![frameVector (R i z) j]‖^2 := by
  rw [stream,field_sq_chart C ρ R h a i z hz,field_sq_chart C ρ R h b i z hz,
    ha i z hz,hb i z hz,split_one A B hh (R i z) (s i z)]

include hh in
theorem pool_eq (h : energy_book C ρ R) (s : ι → Plane → TT)
    (u v : NForm M 0) (a b : NForm M 2)
    (hu : chart_field C u (fun i z => view0 A (s i z).1))
    (hv : chart_field C v (fun i z => view0 B (s i z).1))
    (ha : chart_field C a (fun i z => view2 A (s i z).2))
    (hb : chart_field C b (fun i z => view2 B (s i z).2))
    (hs : dual_data C ρ R s)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target)
    (H : Plane → AA →L[ℝ] AA) (P : (Plane → O) → Plane → TT)
    (T : Plane → TT →L[ℝ] Fibre) (Γ : TangentConn)
    (d : flat_patch (C i).target (ρ i) (R i) Γ H P T)
    (hf : H z (s i z).2 = (s i z).2) :
    pool C ρ u v a b ((C i).symm z) = ‖T z (s i z)‖^2 := by
  have he := (d.2 z hz).2.2.1.2.2.2 (s i z) (s i z) hf hf
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  have h1 := (two_forms C ρ R h s hs A a ha).1
  have h2 := (two_forms C ρ R h s hs B b hb).1
  rw [pool,chart_signal C s A u hu i z hz,chart_signal C s B v hv i z hz,
    cross_polar C ρ R h a h1 i z hz,cross_polar C ρ R h b h2 i z hz,he,split_two A B hh]
  unfold blocks
  rw [ha i z hz,hb i z hz]

#print axioms stream
#print axioms pool
#print axioms stream_eq
#print axioms pool_eq
end Knot036.Tail
end
