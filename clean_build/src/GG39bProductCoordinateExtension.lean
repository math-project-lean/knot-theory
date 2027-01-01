import GG39bFiniteChartFamily
import GG39bEventuallyProductEstimates

/-! Extension in an unchanged boundary chart, with an actual compact spatial
closure and a smooth guard that is one near the original chart cover. Clock
coordinates are never changed by this extension. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1400000
open Set Function Topology Filter
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bProductCoordinates
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  (e : OpenPartialHomeomorph M F) (g : M→ℝ) (f : M×ℝ→ℝ)

def coordinate (q : F×ℝ) : ℝ := by
  classical
  exact if q.1∈e.target then g (e.symm q.1)*f (e.symm q.1,q.2) else 0

def closure : Set F := e '' tsupport g

variable (hg : HasCompactSupport g) (hs : tsupport g⊆e.source)

include hg hs in
theorem closure_compact : IsCompact (closure e g) :=
  hg.image_of_continuousOn (e.continuousOn.mono hs)

include hs in
theorem coordinate_spatial_support (q : F×ℝ) (hq : coordinate e g f q≠0) : q.1∈closure e g := by
  have ht : q.1∈e.target := by by_contra hh;exact hq (by simp [coordinate,hh])
  have hne : g (e.symm q.1)≠0 := by
    intro hh
    exact hq (by simp [coordinate,ht,hh])
  exact ⟨e.symm q.1,subset_closure hne,e.right_inv ht⟩

include hg hs in
theorem coordinate_tsupport : tsupport (coordinate e g f)⊆closure e g×ˢuniv :=
  closure_minimal (fun q hq=>⟨coordinate_spatial_support e g f hs q hq,mem_univ _⟩)
    ((closure_compact e g hg hs).isClosed.prod isClosed_univ)

include hg hs in
theorem coordinate_smooth (hgs : ContMDiff I 𝓘(ℝ) ∞ g)
    (hfs : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ f)
    (he : ContMDiffOn 𝓘(ℝ,F) I ∞ e.symm e.target) : ContDiff ℝ ∞ (coordinate e g f) := by
  apply contMDiff_iff_contDiff.mp
  apply contMDiff_of_tsupport
  intro q hq
  obtain ⟨y,hy,hyq⟩ := (coordinate_tsupport e g f hg hs hq).1
  have ht : q.1∈e.target := hyq ▸ e.map_source (hs hy)
  have hei := he.contMDiffAt (e.open_target.mem_nhds ht)
  have h1 : ContMDiffAt 𝓘(ℝ,F×ℝ) I ∞ (fun z=>e.symm z.1) q := hei.comp q (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : F×ℝ→F)).contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ,F×ℝ) (I.prod 𝓘(ℝ)) ∞ (fun z=>(e.symm z.1,z.2)) q :=
    h1.prodMk (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : F×ℝ→ℝ)).contMDiff.contMDiffAt
  have hc := ((hgs.contMDiffAt.comp q h1).mul (hfs.contMDiffAt.comp q h2))
  apply hc.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.continuousAt : ContinuousAt (Prod.fst : F×ℝ→F) q).preimage_mem_nhds
    (e.open_target.mem_nhds ht)] with z hz
  change z.1∈e.target at hz
  simp [coordinate,hz]

theorem coordinate_low (a : ℝ) (hf : ∀p,p.2≤a→f p=0) (q : F×ℝ) (hq : q.2≤a) :
    coordinate e g f q=0 := by
  classical
  by_cases ht : q.1∈e.target
  · simp [coordinate,ht,hf (e.symm q.1,q.2) hq]
  · simp [coordinate,ht]

theorem coordinate_high (P : M→ℝ) (b : ℝ) (hf : ∀p,b≤p.2→f p=P p.1)
    (q : F×ℝ) (hq : b≤q.2) :
    coordinate e g f q=GG39bNativeClosure.coordinate e (fun y=>g y*P y) q.1 := by
  classical
  by_cases ht : q.1∈e.target
  · simp [coordinate,GG39bNativeClosure.coordinate,ht,hf (e.symm q.1,q.2) hq]
  · simp [coordinate,GG39bNativeClosure.coordinate,ht]

theorem coordinate_eventuallyEq (q : F×ℝ) (hq : q.1∈e.target)
    (hg1 : ∀ᶠy in 𝓝 (e.symm q.1),g y=1) :
    coordinate e g f=ᶠ[𝓝 q](fun z=>f (e.symm z.1,z.2)) := by
  have hec : ContinuousAt (fun z : F×ℝ=>e.symm z.1) q :=
    (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hq)).comp continuous_fst.continuousAt
  filter_upwards [hec.eventually hg1,
    (continuous_fst.continuousAt : ContinuousAt (Prod.fst : F×ℝ→F) q).preimage_mem_nhds
      (e.open_target.mem_nhds hq)] with z hgz htz
  change z.1∈e.target at htz
  simp [coordinate,htz,hgz]

#print axioms coordinate_smooth
#print axioms coordinate_tsupport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bProductCoordinates
