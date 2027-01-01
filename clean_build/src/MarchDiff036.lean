import WalkBack036
import MarchFlux036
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
theorem march_diff (hb : energy_book C ρ R)
    (H : M → ℝ) (hH : ContMDiff (eu) (tr) ∞ H)
    (w η : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (hη : ∀ t, HasDerivAt η (w t) t)
    (hw' : ContMDiff (eu) (tr) ∞ (w ∘ H)) (hη' : ContMDiff (eu) (tr) ∞ (η ∘ H))
    (A B : NForm M 1) (X Y' : NForm M 0) (i : ι) (z : Plane) (hz : z ∈ (C i).target)
    (hx : signal X ((C i).symm z) = coord (C i) A.val z ![axial C R H i z])
    (hy : signal Y' ((C i).symm z) = coord (C i) B.val z ![axial C R H i z])
    (ha : ∀ k, blocks C R (dForm A) i z (complementaryPair k) =
      (-1:ℝ) • blocks C R (dForm A) i z k)
    (hb' : ∀ k, blocks C R (dForm B) i z (complementaryPair k) =
      (-1:ℝ) • blocks C R (dForm B) i z k) :
    let p := (C i).symm z
    w (H p) * ((∑ j, inner ℝ (march C R H A X i z j) (row C R B i z j)) -
      ∑ j, inner ℝ (row C R A i z j) (march C R H B Y' i z j)) =
      flux C ρ R hw' hη' A B X p - flux C ρ R hw' hη' B A Y' p := by
  intro p
  have hsum : (∑ j, inner ℝ (row C R A i z j) (march C R H B Y' i z j)) =
      ∑ j, inner ℝ (march C R H B Y' i z j) (row C R A i z j) :=
    Finset.sum_congr rfl fun j _ => real_inner_comm _ _
  rw [hsum,mul_sub,march_flux C ρ R hb H hH w η hw hη hw' hη' A B X Y' i z hz hy ha,
    march_flux C ρ R hb H hH w η hw hη hw' hη' B A Y' X i z hz hx hb',
    cross_swap C ρ R hb (dForm A) (dForm B),real_inner_comm (signal X _) (signal Y' _)]
  ring

variable [CompactSpace Y] [T2Space M]
theorem row_flux (h : collared e γ r) (hs : straight_end C R e)
    (H : M → ℝ) (he : ∀ p, 0 < r p → H p = r p) (a : NForm M 1)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) (hp : 0 < r ((C i).symm z))
    (s : ℝ) (ht : 0 < r ((C i).symm z)+s) (j : Fin 4) :
    HasDerivAt (fun t => row C R (moved e r h t a) i z j)
      (march C R H (moved e r h s a) (pulseForm e r h a s) i z j) s := by
  have hd : dForm (moved e r h s a) = moved e r h s (dForm a) := pb_d a _
  unfold march
  rw [hd]
  exact axis_deriv C R e r h hs H he a i z hz hp s ht _
#print axioms march_diff
#print axioms row_flux
end Knot036.Tail
end
