import SlideRegular036
import RowRegular036
import Mixed036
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
variable [CompactSpace Y] [T2Space M]
theorem mixed_smooth (h : collared e γ r) (hb : energy_book C ρ R) (a : NForm M 1)
    (w : M → ℝ) (hw : ContMDiff (eu) (tr) ∞ w)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) (s t : ℝ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × Plane =>
      mixed C R e r h a w q.1 q.2.1 ((C i).symm q.2.2)) (s,t,z) := by
  let f := fun j (v : Plane × ℝ) => row C R (moved e r h v.2 a) i v.1 j
  have hw1 : ContDiffOn ℝ ∞ (w ∘ (C i).symm) (C i).target :=
    (hw.comp_contMDiffOn (C i).symm.contMDiffOn).contDiffOn
  have hw2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × Plane => w ((C i).symm q.2.2)) (s,t,z) :=
    (hw1.contDiffAt ((C i).open_target.mem_nhds hz)).comp (f:=fun q : ℝ × ℝ × Plane => q.2.2) (g:=w ∘ (C i).symm) (s,t,z)
      (contDiffAt_snd.comp _ contDiffAt_snd)
  have hs (j : Fin 4) : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × Plane =>
      inner ℝ (f j (q.2.2,q.1)) (f j (q.2.2,q.2.1))) (s,t,z) := by
    have h1 : ContDiffAt ℝ ∞ (f j) (z,s) := row_regular C ρ R e r h hb a i z hz s j
    have h2 : ContDiffAt ℝ ∞ (f j) (z,t) := row_regular C ρ R e r h hb a i z hz t j
    exact ContDiffAt.inner ℝ
      (h1.comp (f:=fun q : ℝ × ℝ × Plane => (q.2.2,q.1)) (g:=f j) (s,t,z)
        ((contDiffAt_snd.comp _ contDiffAt_snd).prodMk contDiffAt_fst))
      (h2.comp (f:=fun q : ℝ × ℝ × Plane => (q.2.2,q.2.1)) (g:=f j) (s,t,z)
        ((contDiffAt_snd.comp _ contDiffAt_snd).prodMk (contDiffAt_fst.comp _ contDiffAt_snd)))
  apply (hw2.mul (ContDiffAt.sum (s:=Finset.univ) (fun j _ => hs j))).congr_of_eventuallyEq
  have hc : Continuous (fun q : ℝ × ℝ × Plane => q.2.2) := continuous_snd.comp continuous_snd
  filter_upwards [hc.continuousAt.eventually ((C i).open_target.mem_nhds hz)] with q hq
  unfold mixed
  rw [field_pair_chart C ρ R hb _ _ i q.2.2 hq]
  rfl

theorem joint_charts (hc : ∀ p, ∃ i, p ∈ (C i).source) (f : ℝ → ℝ → M → ℝ)
    (hf : ∀ i z, z ∈ (C i).target → ∀ s t, ContinuousAt
      (fun q : ℝ × ℝ × Plane => f q.1 q.2.1 ((C i).symm q.2.2)) (s,t,z)) :
    Continuous (fun q : ℝ × ℝ × M => f q.1 q.2.1 q.2.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,t,p⟩
  obtain ⟨i,hi⟩ := hc p
  have hC := (C i).contMDiffOn.continuousOn.continuousAt ((C i).open_source.mem_nhds hi)
  have h1 : ContinuousAt (fun q : ℝ × ℝ × M => (q.1,q.2.1,C i q.2.2)) (s,t,p) :=
    continuousAt_fst.prodMk ((continuousAt_fst.comp continuousAt_snd).prodMk
      (hC.comp (f:=fun q : ℝ × ℝ × M => q.2.2) (continuousAt_snd.comp continuousAt_snd)))
  apply ((hf i _ ((C i).toPartialEquiv.map_source hi) s t).comp
    (f:=fun q : ℝ × ℝ × M => (q.1,q.2.1,C i q.2.2)) h1).congr_of_eventuallyEq
  have hx : Continuous (fun q : ℝ × ℝ × M => q.2.2) := continuous_snd.comp continuous_snd
  filter_upwards [hx.continuousAt.eventually ((C i).open_source.mem_nhds hi)] with q hq
  dsimp only [Function.comp_apply]
  rw [show (C i).symm ((C i) q.2.2) = q.2.2 from (C i).toPartialEquiv.left_inv hq]

def slide (F : ℝ → ℝ → M → ℝ) (s t : ℝ) (p : M) :=
  deriv (fun u => F (s+u) (t-u) p) 0

theorem mixed_joint (h : collared e γ r) (hb : energy_book C ρ R) (a : NForm M 1)
    (w : M → ℝ) (hw : ContMDiff (eu) (tr) ∞ w) :
    let F := mixed C R e r h a w
    Continuous (fun q : ℝ × ℝ × M => F q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : ℝ × ℝ × M => slide F q.1 q.2.1 q.2.2) := by
  intro F
  exact ⟨joint_charts C hb.1.1 F
    (fun i z hz s t => (mixed_smooth C ρ R e r h hb a w hw i z hz s t).continuousAt),
    joint_charts C hb.1.1 (slide F)
    (fun i z hz s t => slide_regular (fun s t z => F s t ((C i).symm z)) s t z
      (mixed_smooth C ρ R e r h hb a w hw i z hz s t))⟩
#print axioms mixed_smooth
#print axioms joint_charts
#print axioms slide
#print axioms mixed_joint
end Knot036.Tail
end
