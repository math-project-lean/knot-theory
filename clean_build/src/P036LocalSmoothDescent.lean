import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A local smooth representative on a dense regular set has a unique
smooth extension. This is the gluing step used for actual compact chart
sections. It contains no supplied compatibility or global section. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.P036LocalSmoothDescent
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

structure LocalSmoothData (D O : Set E) (g : E → W) (x : E) where
  carrier : Set E
  open_carrier : IsOpen carrier
  mem_carrier : x ∈ carrier
  domain : carrier ⊆ D
  value : E → W
  smooth : ContDiffOn ℝ ∞ value carrier
  agrees : Set.EqOn value g (carrier ∩ O)

variable (D O : Set E) (g : E → W)
variable (localData : ∀ x ∈ D, Nonempty (LocalSmoothData D O g x))
variable (dense : ∀ U : Set E, IsOpen U → U ⊆ D → U ⊆ closure (U ∩ O))

def extension (x : E) : W := by
  classical
  exact if hx : x ∈ D then (Classical.choice (localData x hx)).value x else 0

include dense

theorem localData_agree {x y : E} (hx : x ∈ D) (hy : y ∈ D)
    (p : LocalSmoothData D O g x) (q : LocalSmoothData D O g y) :
    Set.EqOn p.value q.value (p.carrier ∩ q.carrier) := by
  have heq : Set.EqOn p.value q.value ((p.carrier ∩ q.carrier) ∩ O) := by
    intro z hz
    exact (p.agrees ⟨hz.1.1,hz.2⟩).trans (q.agrees ⟨hz.1.2,hz.2⟩).symm
  exact heq.of_subset_closure
    (p.smooth.continuousOn.mono Set.inter_subset_left)
    (q.smooth.continuousOn.mono Set.inter_subset_right) Set.inter_subset_left
    (dense _ (p.open_carrier.inter q.open_carrier) (fun _ h => p.domain h.1))

theorem extension_eq_local {x : E} (hx : x ∈ D) (p : LocalSmoothData D O g x) :
    Set.EqOn (extension D O g localData) p.value p.carrier := by
  intro y hy
  have hyD := p.domain hy
  let q := Classical.choice (localData y hyD)
  have heq := localData_agree D O g dense hyD hx q p ⟨q.mem_carrier,hy⟩
  simpa only [extension, dif_pos hyD] using heq

theorem extension_contDiffOn : ContDiffOn ℝ ∞ (extension D O g localData) D := by
  intro x hx
  let p := Classical.choice (localData x hx)
  have hp := p.smooth.contDiffAt (p.open_carrier.mem_nhds p.mem_carrier)
  have heq : extension D O g localData =ᶠ[𝓝 x] p.value := by
    filter_upwards [p.open_carrier.mem_nhds p.mem_carrier] with y hy
    exact extension_eq_local D O g localData dense hx p hy
  exact (hp.congr_of_eventuallyEq heq).contDiffWithinAt

theorem extension_agrees (hOD : O ⊆ D) : Set.EqOn (extension D O g localData) g O := by
  intro x hx
  have hxD := hOD hx
  let p := Classical.choice (localData x hxD)
  exact (extension_eq_local D O g localData dense hxD p p.mem_carrier).trans
    (p.agrees ⟨p.mem_carrier,hx⟩)

theorem extension_eq_zero_outside (hD : IsOpen D) (K : Set E) (hK : IsClosed K)
    (hg : ∀ x ∈ O, x ∉ K → g x = 0) (hOD : O ⊆ D) :
    ∀ x ∈ D, x ∉ K → extension D O g localData x = 0 := by
  have heq : Set.EqOn (extension D O g localData) (fun _ => 0) ((D \ K) ∩ O) := by
    intro x hx
    exact (extension_agrees D O g localData dense hOD hx.2).trans (hg x hx.2 hx.1.2)
  have hfull := heq.of_subset_closure
    ((extension_contDiffOn D O g localData dense).continuousOn.mono Set.diff_subset)
    continuousOn_const Set.inter_subset_left
    (dense _ (hD.inter hK.isOpen_compl) Set.diff_subset)
  intro x hx hxK
  exact hfull ⟨hx,hxK⟩

#print axioms extension_contDiffOn
#print axioms extension_agrees
#print axioms extension_eq_zero_outside
end KnotHolonomy.P036LocalSmoothDescent
