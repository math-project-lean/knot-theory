import ScaleForms036
import StokesPlane036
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

def chart_cut (c : Patch M) (a : NForm M k) : Plane → PE k :=
  c.target.indicator (coord c a.val)

theorem chart_cut_mem (c : Patch M) (a : NForm M k) (z : Plane) (hz : z ∈ c.target) :
    chart_cut c a z = coord c a.val z := indicator_of_mem hz _

theorem chart_cut_smooth (c : Patch M) (a : NForm M k) :
    ContDiffOn ℝ ∞ (chart_cut c a) c.target :=
  (coord_smooth a c).congr (chart_cut_mem c a)

theorem chart_cut_compact (c : Patch M) (a : NForm M k) (h : IsCompact (supportF a))
    (hs : supportF a ⊆ c.source) :
    HasCompactSupport (chart_cut c a) ∧ tsupport (chart_cut c a) ⊆ c.target := by
  have hi := h.image_of_continuousOn (c.contMDiffOn.continuousOn.mono hs)
  have ht : tsupport (chart_cut c a) ⊆ c '' supportF a := by
    apply closure_minimal _ hi.isClosed
    intro z hz
    change chart_cut c a z ≠ 0 at hz
    by_cases hx : z ∈ c.target
    · refine ⟨c.symm z,?_,c.toPartialEquiv.right_inv hx⟩
      by_contra h0
      apply hz
      rw [chart_cut_mem c a _ hx]
      apply ContinuousAlternatingMap.ext
      intro v
      change face c.symm a.val z v = 0
      rw [face_at,zero_outside a h0]
      rfl
    exact (hz (indicator_of_notMem hx _)).elim
  refine ⟨hi.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact c.toPartialEquiv.map_source (hs hp)

theorem chart_cut_d (c : Patch M) (a : NForm M k) (z : Plane) (hz : z ∈ c.target) :
    coord c (dForm a).val z = extDerivWithin (chart_cut c a) c.target z := by
  have he : chart_cut c a =ᶠ[𝓝 z] coord c a.val :=
    (c.open_target.eventually_mem hz).mono (chart_cut_mem c a)
  rw [coord_d _ _ _ hz,← he.extDeriv_eq,extDeriv,extDerivWithin,fderivWithin_of_isOpen c.open_target hz]

theorem chart_stokes (c : Patch M) (a : NForm M 3) (h : IsCompact (supportF a))
    (hs : supportF a ⊆ c.source) :
    (∫ z in c.target, (coord c (dForm a).val z unit).re) = 0 := by
  obtain ⟨hk,ht⟩ := chart_cut_compact c a h hs
  refine Eq.trans ?_ (three_integral_zero c.target c.open_target (chart_cut c a)
    (chart_cut_smooth c a) hk ht)
  apply setIntegral_congr_fun c.open_target.measurableSet
  exact fun z hz => congrArg (fun b : PE 4 => (b unit).re) (chart_cut_d c a z hz)

#print axioms chart_cut
#print axioms chart_cut_mem
#print axioms chart_cut_smooth
#print axioms chart_cut_compact
#print axioms chart_cut_d
#print axioms chart_stokes
end Knot036.Tail
end
