import DiffMultiply036
import RetainedClosedOutside
import PullPair036
import PolarBook036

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

universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)
variable (R : ι → Plane → Frame4)

def gradient (f : M → ℝ) (i : ι) (z : Plane) (l : Fin 4) : ℝ :=
  fderiv ℝ (f ∘ (C i).symm) z (frameVector (R i z) l)

def row (a : NForm M 1) (i : ι) (z : Plane) (l : Fin 4) : ℂ :=
  coord (C i) a.val z ![frameVector (R i z) l]

theorem blocks_multiply {f : M → ℝ} (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f)
    (a : NForm M 1) (i : ι) (z : Plane) (hz : z ∈ (C i).target) (k : Fin 6) :
    blocks C R (dForm (scale_form hf a)) i z k =
      f ((C i).symm z) • blocks C R (dForm a) i z k +
        (gradient C R f i z (pairFirst k) • row C R a i z (pairSecond k) -
          gradient C R f i z (pairSecond k) • row C R a i z (pairFirst k)) := by
  have hScalar : ContDiffOn ℝ ∞ (f ∘ (C i).symm) (C i).target :=
    (hf.comp_contMDiffOn (C i).symm.contMDiffOn).contDiffOn
  unfold blocks components gradient row
  rw [coord_d (scale_form hf a) (C i) z hz, scale_form_coord hf a (C i),
    coord_d a (C i) z hz]
  exact diff_multiply (C i).open_target (f ∘ (C i).symm) (coord (C i) a.val)
    hScalar (coord_smooth a (C i)) z hz (frameVector (R i z) (pairFirst k))
    (frameVector (R i z) (pairSecond k))

#print axioms gradient
#print axioms row
#print axioms blocks_multiply

end Knot036.Tail
end
