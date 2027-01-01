import PullAE036
import LimitChart036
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
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306


universe u v w
variable {d : ℕ} {Y : Type v} {Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z]

def watched (U : Set (NativeE d)) (a : ℕ → NativeE d → Y) (f : NativeE d → Y) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ᵐ z ∂(volume.restrict U), Tendsto (fun n => a (k (φ n)) z) atTop (𝓝 (f z))

theorem watch_lp {J : Type*} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U : Set (NativeE d)) (R : H →L[ℝ] Lp Fibre 2 (volume.restrict U))
    (a : J → H) (f : J → NativeE d → Fibre)
    (hr : ∀ j, (R (a j) : NativeE d → Fibre) =ᵐ[volume.restrict U] f j)
    (u : ℕ → J) (x : H) (hx : Tendsto (fun n => a (u n)) atTop (𝓝 x))
    (g : NativeE d → Fibre) (hg : (R x : NativeE d → Fibre) =ᵐ[volume.restrict U] g) :
    watched U (fun n => f (u n)) g :=
  fun k hk => subseq_chart U R a f hr (u ∘ k) x (hx.comp hk.tendsto_atTop) g hg

variable {U V : Set (NativeE d)} {a : ℕ → NativeE d → Y} {f : NativeE d → Y}

theorem watch_change (ha : watched U a f) (hu : IsOpen U)
    (b : ℕ → NativeE d → Z) (g : NativeE d → Z)
    (h : ∀ z ∈ U, ∀ k : ℕ → ℕ,
      Tendsto (fun n => a (k n) z) atTop (𝓝 (f z)) →
      Tendsto (fun n => b (k n) z) atTop (𝓝 (g z))) : watched U b g := by
  intro k hk
  obtain ⟨φ,hφ,hp⟩ := ha k hk
  refine ⟨φ,hφ,?_⟩
  filter_upwards [ae_restrict_mem hu.measurableSet,hp] with z hz hq
  exact h z hz (k ∘ φ) hq

theorem watch_unique [T2Space Y] {g : NativeE d → Y} (ha : watched U a f)
    (hb : watched U a g) : f =ᵐ[volume.restrict U] g := by
  obtain ⟨k,hk,hp⟩ := ha id strictMono_id
  obtain ⟨φ,hφ,hq⟩ := hb k hk
  filter_upwards [hp,hq] with z h₁ h₂
  exact tendsto_nhds_unique (h₁.comp hφ.tendsto_atTop) h₂

theorem watch_mono (ha : watched U a f) (hu : V ⊆ U) : watched V a f := by
  intro k hk
  obtain ⟨φ,hφ,hp⟩ := ha k hk
  exact ⟨φ,hφ,ae_mono (Measure.restrict_mono hu le_rfl) hp⟩

theorem watch_pull (ha : watched U a f) (hu : IsOpen U) (hv : IsOpen V)
    (p q : NativeE d → NativeE d) (hm : MapsTo p V U) (hl : LeftInvOn q p V)
    (W : Set (NativeE d)) (hw : IsOpen W) (hfw : MapsTo p V W) (hg : ContDiffOn ℝ ∞ q W) :
    watched V (fun k => a k ∘ p) (f ∘ p) := by
  intro k hk
  obtain ⟨φ,hφ,hp⟩ := ha k hk
  exact ⟨φ,hφ,pull_ae V U hv hu p q hm hl W hw hfw hg _ hp⟩

theorem watch_identity [T2Space Z] (ha : watched U a f) {b : ℕ → NativeE d → Z}
    {g : NativeE d → Z} (hb : watched U b g) (hu : IsOpen U)
    (p : NativeE d → Y → Z) (hc : ContinuousOn (fun z => p z (f z)) U)
    (hd : ContinuousOn g U) (hp : ∀ z ∈ U, Continuous (p z))
    (he : ∀ n z, z ∈ U → p z (a n z) = b n z) :
    EqOn (fun z => p z (f z)) g U := by
  have hm : watched U b (fun z => p z (f z)) := by
    apply watch_change ha hu
    intro z hz k hk
    exact ((hp z hz).continuousAt.tendsto.comp hk).congr (fun n => he (k n) z hz)
  exact Measure.eqOn_of_ae_eq (watch_unique hm hb) hc hd
    (by rw [hu.interior_eq]; exact subset_closure)

#print axioms watched
#print axioms watch_lp
#print axioms watch_change
#print axioms watch_unique
#print axioms watch_mono
#print axioms watch_pull
#print axioms watch_identity
end Knot036.Tail
end
