import Mathlib.Topology.Homotopy.Equiv
import Collared036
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


open Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ,V)
local notation "tr" => 𝓘(ℝ,ℝ)
local notation "yvP" => (yv).prod (tr)
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

theorem one_component {X : Type*} [TopologicalSpace X] {Z : Type*} [TopologicalSpace Z]
    [PreconnectedSpace Z] (F : ℝ × X → X) (hc : Continuous F) (h1 : ∀ p, F (1,p) = p)
    (g : Z → X) (hg : Continuous g) (h0 : ∀ p, F (0,p) ∈ range g) :
    PreconnectedSpace X := by
  rw [preconnectedSpace_iff_clopen]
  intro s hs
  rcases s.eq_empty_or_nonempty with he|⟨x,hx⟩
  · exact Or.inl he
  right
  have ha (p : X) (hp : p ∈ s) : F (0,p) ∈ s := by
    have he := isPreconnected_range (f:=fun t : ℝ => F (t,p))
      (hc.comp (continuous_id.prodMk continuous_const))
    exact he.subset_isClopen hs ⟨p,⟨1,h1 p⟩,hp⟩ ⟨0,rfl⟩
  have hh := (isPreconnected_range hg).subset_isClopen hs ⟨F (0,x),h0 x,ha x hx⟩
  apply eq_univ_of_forall
  intro p
  have he := isPreconnected_range (f:=fun t : ℝ => F (t,p))
    (hc.comp (continuous_id.prodMk continuous_const))
  exact he.subset_isClopen hs ⟨F (0,p),⟨0,rfl⟩,hh (h0 p)⟩ ⟨1,h1 p⟩

theorem connected_from_equiv {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [PreconnectedSpace Z] (e : ContinuousMap.HomotopyEquiv X Z) : PreconnectedSpace X := by
  obtain ⟨H⟩ := e.left_inv
  let f : ℝ → ↥(Icc (0:ℝ) 1) := Set.projIcc 0 1 zero_le_one
  refine one_component (fun q : ℝ × X => H (f q.1,q.2))
    (H.continuous.comp (((continuous_projIcc).comp continuous_fst).prodMk continuous_snd))
    (fun p => ?_) e.invFun e.invFun.continuous (fun p => ?_)
  · change H (f 1,p) = p
    rw [show f 1 = 1 by apply Subtype.ext; simp [f,Set.projIcc]]
    exact H.apply_one p
  · exact ⟨e.toFun p,by
      change _ = H (f 0,p)
      rw [show f 0 = 0 by apply Subtype.ext; simp [f,Set.projIcc]]
      exact (H.apply_zero p).symm⟩

theorem inside_connected [CompactSpace Y] [T2Space M] (e : Dr) (r : M → ℝ)
    (h : collared e γ r) {N : Type*} [TopologicalSpace N] [ChartedSpace Plane N]
    [IsManifold (eu) ∞ N] [PreconnectedSpace N]
    (c : PartialDiffeomorph (eu) (eu) N M ∞) (hi : inside_end e γ c) :
    PreconnectedSpace M := by
  have hc : Continuous c :=
    continuousOn_univ.mp (hi.1 ▸ c.contMDiffOn.continuousOn)
  refine one_component (fun q : ℝ × M => collarHom e γ (q.2,q.1))
    (h.smooth.continuous.comp continuous_swap) (fun p => ?_) c hc (fun p => ?_)
  · exact collarHom_one e γ p
  · exact ⟨c.symm (bottom e γ p),c.toPartialEquiv.right_inv (hi.mem h p)⟩

#print axioms one_component
#print axioms connected_from_equiv
#print axioms inside_connected
end Knot036.Tail
end
