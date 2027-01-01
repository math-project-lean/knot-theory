import K036IncomingMassChart
import CylinderTargetInverse
import RightBackEnergy
import CapClosedSquare
import LocalGreen036
import InteriorClip036
import Coeval036
import TangentEvaluation036
import PureTerms036
import NativeCube036
import OpenComparison036
import ColourPrimitive036
import NormalAxis036
import PoleSign036
import TwoDisks036
import FieldTests036
import BlocksMultiply036
import StokesDefect036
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

local notation "rm" => 𝓘(ℝ,ℝ)

def band (r : M → ℝ) (t l B : ℝ) (f : M → ℝ) : Prop :=
  ∀ i z, z ∈ (C i).target →
    let p := (C i).symm z
    0 ≤ f p ∧
      (r p ≤ t → f p = 1 ∧ gradient C R f i z = 0) ∧
      (t+l ≤ r p → f p = 0 ∧ gradient C R f i z = 0) ∧
      (∑ j, (gradient C R f i z j)^2) ≤ B / l^2

def has_bands (r : M → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ t l : ℝ, 1 ≤ t → 0 < l →
    ∃ f : M → ℝ, ∃ _hf : ContMDiff (eu) (rm) ∞ f, HasCompactSupport f ∧ band C R r t l B f

theorem cut_compact {f : M → ℝ} (hf : ContMDiff (eu) (rm) ∞ f) (hk : HasCompactSupport f)
    (a : NForm M k) : IsCompact (supportF (scale_form hf a)) :=
  IsCompact.of_isClosed_subset hk isClosed_closure (fun _ hp => (cut_support hf a hp).1)

theorem band_inside {r f : M → ℝ} {t l B : ℝ} (hf : ContMDiff (eu) (rm) ∞ f)
    (hb : band C R r t l B f) (a : NForm M 1) (i : ι) (z : Plane) (hz : z ∈ (C i).target)
    (hi : r ((C i).symm z) ≤ t) :
    blocks C R (dForm (scale_form hf a)) i z = blocks C R (dForm a) i z := by
  have h := (hb i z hz).2.1 hi
  funext k
  rw [blocks_multiply C R hf a i z hz k,h.1,h.2]
  simp only [one_smul,Pi.zero_apply,zero_smul,sub_zero,add_zero]

theorem band_outside {r f : M → ℝ} {t l B : ℝ} (hf : ContMDiff (eu) (rm) ∞ f)
    (hb : band C R r t l B f) (a : NForm M 1) (i : ι) (z : Plane) (hz : z ∈ (C i).target)
    (hi : t+l ≤ r ((C i).symm z)) :
    blocks C R (dForm (scale_form hf a)) i z = 0 := by
  have h := (hb i z hz).2.2.1 hi
  funext k
  rw [blocks_multiply C R hf a i z hz k,h.1,h.2]
  simp only [Pi.zero_apply,zero_smul,sub_zero,add_zero]

#print axioms band
#print axioms has_bands
#print axioms cut_compact
#print axioms band_inside
#print axioms band_outside
end Knot036.Tail
end
