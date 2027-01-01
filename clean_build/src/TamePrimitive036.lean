import Collared036
import SmoothHomotopy036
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
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


open SC01 Manifold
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

def fromCap (e : Dr) (γ : ℝ) (v : NForm M k) : Prop :=
  ∀ (g h : Plane → M) (x : Plane), ContMDiffAt (eu) (eu) ∞ g x →
    ContMDiffAt (eu) (eu) ∞ h x → bottom e γ ∘ g =ᶠ[𝓝 x] bottom e γ ∘ h →
    face g v.val x = face h v.val x

def tame_primitive (e : Dr) (γ : ℝ) (a : NForm M (k+1)) : Prop :=
  ∃ b : NForm M k, dForm b = a ∧
    ∃ v : NForm M k, fromCap e γ v ∧
    ∀ (g : Plane → M) (x : Plane), ContMDiffAt (eu) (eu) ∞ g x →
      face g b.val x = swing (collarHom e γ) a g x + face g v.val x

variable [CompactSpace Y] [T2Space M] {N : Type v} [TopologicalSpace N]
  [ChartedSpace Plane N] [IsManifold (eu) ∞ N]

theorem collar_primitive (e : Dr) {r : M → ℝ} (he : collared e γ r)
    (c : PartialDiffeomorph (eu) (eu) N M ∞) (hj : inside_end e γ c)
    (hsm : ContMDiff (eu) (eu) ∞ c) (a : NForm M (k+1)) (ha : dForm a = 0)
    (h : ∀ K : Set N, IsCompact K → ∃ u : NForm N k,
      ∀ q ∈ K, (dForm u).val q = (pb hsm (k+1) a).val q) : tame_primitive e γ a := by
  let j := (c.symm ∘ bottom e γ)
  have hj' : ContMDiff (eu) (eu) ∞ j := hj.smooth he
  obtain ⟨u,hu⟩ := h (range j) (hj.compact he)
  have h₀ (q : M) : collarHom e γ (q,0) = c (j q) :=
    (c.toPartialEquiv.right_inv (hj.mem he q)).symm
  obtain ⟨b,hb,hg⟩ := compress_primitive hsm hj' (fun q => mem_range_self q) he.smooth h₀
    (collarHom_one e γ) a ha u hu
  refine ⟨b,hb,pb hj' k u,?_,?_⟩
  · intro f g z hf hG hq
    rw [face_pb u hj' hf,face_pb u hj' hG]
    exact face_germ (hq.fun_comp c.symm) _
  · intro g x h1
    rw [hg g x h1,face_pb u hj' h1]

theorem collar_plane (e : Dr) {r : M → ℝ} (he : collared e γ r)
    (d : M ≃ₘ^∞⟮(eu), (eu)⟯ Plane)
    (a : NForm M (k+1)) (ha : dForm a = 0) : tame_primitive e γ a := by
  let c := (Diffeomorph.refl (eu) M ∞).toPartialDiffeomorph
  have h : inside_end e γ c := ⟨rfl,fun _ _ => mem_univ _,fun _ _ _ _ => mem_univ _⟩
  apply collar_primitive e he c h contMDiff_id a ha
  intro K _
  obtain ⟨b,hb⟩ := plane_primitive d a ha
  refine ⟨b,fun q _ => ?_⟩
  rw [hb]
  exact congrArg (fun y : NForm M (k+1) => y.val q)
    (DFunLike.congr_fun (Knot036Recovered.identity (M:=M) (eu) (k+1)) a).symm

#print axioms fromCap
#print axioms tame_primitive
#print axioms collar_primitive
#print axioms collar_plane
end Knot036.Tail
end
