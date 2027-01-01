import MovedPair036
import RetainedClosedOutside
import PullPair036
import CarryForm036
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
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
theorem field_at (h : energy_book C ρ R)
    (a b c : NForm M 1) (p : M) (he : a.val p = b.val p) :
    field_pair C R a c p = field_pair C R b c p := by
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ h.1 p
  rw [field_pair_chart C ρ R h _ _ i z hz,field_pair_chart C ρ R h _ _ i z hz]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coord,face_at,coord,face_at,coord,face_at,he]

theorem field_swap (h : energy_book C ρ R) (a b : NForm M 1) (p : M) :
    field_pair C R a b p = field_pair C R b a p := by
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ h.1 p
  rw [field_pair_chart C ρ R h _ _ i z hz,field_pair_chart C ρ R h _ _ i z hz]
  exact Finset.sum_congr rfl fun j _ => real_inner_comm _ _

theorem cross_swap (h : energy_book C ρ R) (a b : NForm M 2) (p : M) :
    cross C ρ a b p = cross C ρ b a p := by
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ h.1 p
  rw [cross_chart C ρ R h _ _ i z hz,cross_chart C ρ R h _ _ i z hz,qSix_comm]

variable [CompactSpace Y] [T2Space M]
theorem moved_back (h : collared e γ r) (a : NForm M k)
    (p : M) (s : ℝ) (hp : 0 < r p) (ht : 0 < r p+s) :
    (moved e r h s (moved e r h (-s) a)).val p = a.val p := by
  let f := walk e γ (-s) ∘ walk e γ s
  have he : f =ᶠ[𝓝 p] id := by
    filter_upwards [h.2.2.1.continuousAt.eventually (lt_mem_nhds hp),
      (h.2.2.1.add (continuous_const (y:=s))).continuousAt.eventually (lt_mem_nhds ht)]
      with z hz hz'
    exact walk_inverse e r h s z hz (le_of_lt hz')
  have hf := ((walk_smooth e r h (-s)).comp (walk_smooth e r h s))
  have heq : (moved e r h s (moved e r h (-s) a)).val p = (pb hf k a).val p := by
    apply ContinuousAlternatingMap.ext
    intro v
    change a.val (f p) (fun j => mfderiv (eu) (eu) (walk e γ (-s)) (walk e γ s p)
      (mfderiv (eu) (eu) (walk e γ s) p (v j))) = a.val (f p) (fun j => mfderiv (eu) (eu) f p (v j))
    unfold f
    rw [mfderiv_comp p ((walk_smooth e r h (-s)).mdifferentiable (by simp) (walk e γ s p))
      ((walk_smooth e r h s).mdifferentiable (by simp) p)]
    rfl
  rw [heq]
  change (a.val (f p)).compContinuousLinearMap (mfderiv (eu) (eu) f p) = _
  rw [he.mfderiv_eq]
  generalize ht' : mfderiv (eu) (eu) id p = T
  have hfp : f p = p := he.eq_of_nhds
  generalize f p = z at T hfp ⊢
  subst z
  rw [← ht',mfderiv_id]
  rfl
#print axioms field_at
#print axioms field_swap
#print axioms cross_swap
#print axioms moved_back
end Knot036.Tail
end
