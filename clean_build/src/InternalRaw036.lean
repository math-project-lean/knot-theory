import FormFace036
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
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


open SC01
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

variable {N : Type v} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold (eu) ∞ N]

def internal (c : PartialDiffeomorph (eu) (eu) N M ∞) (hc : c.source = univ)
    (a : NForm N k) (p : M) : TangentSpace (eu) p [⋀^Fin k]→L[ℝ] ℂ := by
  classical
  exact if p ∈ c.target then
    (a.val (c.symm p)).compContinuousLinearMap (mfderiv (eu) (eu) c.symm p)
    else 0

theorem internal_face (c : PartialDiffeomorph (eu) (eu) N M ∞) (hc : c.source = univ)
    (a : NForm N k) (f : Plane → M) (x : Plane) (hf : ContMDiffAt (eu) (eu) ∞ f x)
    (h : f x ∈ c.target) :
    face f (internal c hc a) x = face (c.symm ∘ f) a.val x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [face_at,face_at,mfderiv_comp x (c.symm.mdifferentiableAt (by simp) h)
    (hf.mdifferentiableAt (by simp))]
  unfold internal
  rw [ite_eq_left h]
  rfl

theorem internal_zero (c : PartialDiffeomorph (eu) (eu) N M ∞) (hc : c.source = univ)
    (a : NForm N k) (K : Set N) (ha : ∀ q, a.val q ≠ 0 → q ∈ K)
    (p : M) (h : p ∉ c '' K) : internal c hc a p = 0 := by
  unfold internal
  split
  · rename_i hp
    have hzero : a.val (c.symm p) = 0 := by
      by_contra hn
      exact h ⟨_,ha _ hn,c.toPartialEquiv.right_inv hp⟩
    rw [hzero]
    exact ContinuousAlternatingMap.ext fun _ => rfl
  rfl

theorem internal_read (c : PartialDiffeomorph (eu) (eu) N M ∞) (hc : c.source = univ)
    (a : NForm N k) {f : Plane → N} {x : Plane} (hf : ContMDiffAt (eu) (eu) ∞ f x) :
    face (c ∘ f) (internal c hc a) x = face f a.val x := by
  have hx : f x ∈ c.source := by rw [hc]; exact mem_univ _
  rw [internal_face c hc a _ _ ((c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hx)).comp x hf)
    (c.toPartialEquiv.map_source hx)]
  exact face_germ (Eventually.of_forall fun y =>
    c.toPartialEquiv.left_inv (show f y ∈ c.source by rw [hc]; exact mem_univ _)) _

#print axioms internal
#print axioms internal_face
#print axioms internal_zero
#print axioms internal_read
end Knot036.Tail
end
