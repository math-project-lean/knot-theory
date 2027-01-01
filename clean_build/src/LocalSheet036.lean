import AddedCapsRead
import RetainedBackEnergy
import IncomingZone
import TargetMatch
import FlatTargetMatch036
import CochainOff036
import OrdinaryExtension036
import TopEval036
import PointMultiplicity036
import ClampedSeed036
import ActualCycle036
import RelativePeriod036
import ExactPole036
import PrimalPolar036
import DualGradient036
import PrimalGradient036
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

def chart_field (a : NForm M k) (s : ι → Plane → PE k) :=
  ∀ i z, z ∈ (C i).target → coord (C i) a.val z = s i z

def primal_data (s : ι → Plane → O) (t : ι → Plane → AA) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (s i) (C i).target ∧
    ∃ Γ H P T, flat_patch (W:=W) (C i).target (ρ i) (R i) Γ H P T ∧
      ∀ z ∈ (C i).target,
        P (s i) z = (0,Real.sqrt 2 • ((1/2:ℝ) • (t i z + H z (t i z))))

def dual_data (b : ι → Plane → TT) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (b i) (C i).target ∧
    ∃ Γ H P T, flat_patch (W:=W) (C i).target (ρ i) (R i) Γ H P T ∧
      (∀ z ∈ (C i).target, H z (b i z).2 = (b i z).2) ∧
      local_dual_eq (C i).target (ρ i) P T (b i)

theorem field_read_d (a : NForm M k) (s : ι → Plane → PE k)
    (h : chart_field C a s) (i : ι) (z : Plane) (hz : z ∈ (C i).target) :
    coord (C i) (dForm a).val z = extDeriv (s i) z := by
  rw [coord_d a _ z hz]
  have hh : coord (C i) a.val =ᶠ[𝓝 z] s i := by
    filter_upwards [(C i).open_target.mem_nhds hz] with y hy
    exact h i _ hy
  unfold extDeriv
  rw [hh.fderiv_eq]

theorem primal_forms (h : energy_book C ρ R) (hv : volume_charts C ρ μ)
    (s : ι → Plane → O) (t : ι → Plane → AA) (hs : primal_data C ρ R s t)
    (L : W →L[ℝ] ℂ) (a : NForm M 1) (b : NForm M 2)
    (ha : chart_field C a (fun i z => view1 L (s i z)))
    (hb : chart_field C b (fun i z => view2 L (t i z))) :
    weak_div C R μ a ∧ polar C R (b-dForm a) (-1) := by
  constructor
  · apply weak_of_gradient C ρ R μ h hv
    intro i f hf hk hu
    obtain ⟨hsm,Γ,H,P,T,d,he⟩ := hs i
    have hp (z) (hz : z ∈ (C i).target) := congrArg Prod.fst (he z hz)
    refine Eq.trans ?_ (primal_gradient d L (s i) hsm hp f hf hk hu)
    apply setIntegral_congr_fun (C i).open_target.measurableSet
    intro z hz
    dsimp only
    rw [ha i z hz]
  · intro i z hz k
    obtain ⟨hsm,Γ,H,P,T,d,he⟩ := hs i
    have hδ := (hsm.contDiffAt ((C i).open_target.mem_nhds hz)).differentiableAt (by simp)
    have hp := primal_polar d L (s i) z hz hδ (t i z) (congrArg Prod.snd (he z hz)) k
    rw [blocks_sub,neg_one_smul]
    unfold blocks
    rw [hb i z hz,field_read_d C a _ ha i z hz]
    exact hp

theorem scalar_forms [CompleteSpace W] (h : energy_book C ρ R) (hv : volume_charts C ρ μ)
    (b : ι → Plane → TT) (hs : dual_data C ρ R b)
    (L : W →L[ℝ] ℂ) (a : NForm M 0)
    (ha : chart_field C a (fun i z => view0 L (b i z).1)) :
    weak_div C R μ (dForm a) := by
  apply weak_of_gradient C ρ R μ h hv
  intro i f hf hk hu
  obtain ⟨hsm,Γ,H,P,T,d,hb,he⟩ := hs i
  refine Eq.trans ?_ (dual_gradient d (b i) hsm hb he L f hf hk hu)
  apply setIntegral_congr_fun (C i).open_target.measurableSet
  intro z hz
  have hn : signal a ∘ (C i).symm =ᶠ[𝓝 z] L ∘ (fun y => (b i y).1) := by
    filter_upwards [(C i).open_target.mem_nhds hz] with y hy
    have h0 := ha i y hy
    rw [signal_at] at h0
    exact congrArg (fun u : PE 0 => u 0) h0
  refine congrArg (ρ i z * ·) (Finset.sum_congr rfl (fun j _ => ?_))
  rw [signal_deriv a (C i) z hz,hn.fderiv_eq]
  rfl

#print axioms chart_field
#print axioms primal_data
#print axioms dual_data
#print axioms field_read_d
#print axioms primal_forms
#print axioms scalar_forms
end Knot036.Tail
end
