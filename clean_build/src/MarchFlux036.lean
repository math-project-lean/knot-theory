import CartanScalar036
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
import WeightBlend036
import CartanScale036
import PulseAxis036
import InnerCut036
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

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "tr" => 𝓘(ℝ,ℝ)

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
def march (H : M → ℝ) (A : NForm M 1) (X : NForm M 0)
    (i : ι) (z : Plane) (j : Fin 4) : ℂ :=
  coord (C i) (dForm X).val z ![frameVector (R i z) j] +
    coord (C i) (dForm A).val z ![axial C R H i z,frameVector (R i z) j]

def flux {w η : M → ℝ} (hw : ContMDiff (eu) (tr) ∞ w) (hη : ContMDiff (eu) (tr) ∞ η)
    (A B : NForm M 1) (X : NForm M 0) (p : M) : ℝ :=
  field_pair C R (dForm (scale_form hw X)) B p -
    cross C ρ (dForm (scale_form hη B)) (dForm A) p

theorem march_flux (hb : energy_book C ρ R)
    (H : M → ℝ) (hH : ContMDiff (eu) (tr) ∞ H)
    (w η : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (hη : ∀ t, HasDerivAt η (w t) t)
    (hw' : ContMDiff (eu) (tr) ∞ (w ∘ H)) (hη' : ContMDiff (eu) (tr) ∞ (η ∘ H))
    (A B : NForm M 1) (X Y' : NForm M 0) (i : ι) (z : Plane) (hz : z ∈ (C i).target)
    (hy : signal Y' ((C i).symm z) = coord (C i) B.val z ![axial C R H i z])
    (ha : ∀ k, blocks C R (dForm A) i z (complementaryPair k) =
      (-1:ℝ) • blocks C R (dForm A) i z k) :
    let p := (C i).symm z
    w (H p) * (∑ j, inner ℝ (march C R H A X i z j) (row C R B i z j)) =
      flux C ρ R hw' hη' A B X p + η (H p) * cross C ρ (dForm B) (dForm A) p -
        deriv w (H p) * inner ℝ (signal X p) (signal Y' p) := by
  intro p
  let U := frameVector (R i z)
  let d := gradient C R H i z
  have hs := cartan_scalar U d (coord (C i) (dForm X).val z) (coord (C i) B.val z)
    (coord (C i) (dForm (scale_form hw' X)).val z) (signal X p) (signal Y' p) (w (H p))
    (deriv w (H p)) hy (fun j => scalar_blend H hH w (deriv w)
      (fun t => (hw.differentiable (by simp) t).hasDerivAt) hw' X (C i) z hz (U j))
  have hf := cartan_scale U d (coord (C i) (dForm A).val z) (coord (C i) B.val z)
    (coord (C i) (dForm B).val z) (coord (C i) (dForm (scale_form hη' B)).val z)
    (η (H p)) (w (H p)) ha (fun j k => form_blend H hH η w hη hη' B (C i) z hz (U j) (U k))
  simp only [march,inner_add_left,Finset.sum_add_distrib]
  unfold flux
  dsimp only [p]
  rw [field_pair_chart C ρ R hb _ _ i z hz,cross_chart C ρ R hb _ _ i z hz,
    cross_chart C ρ R hb _ _ i z hz]
  unfold axial blocks row
  dsimp only [U,d,p] at hs hf
  rw [mul_add,hs,hf]
  ring
#print axioms march
#print axioms flux
#print axioms march_flux
end Knot036.Tail
end
