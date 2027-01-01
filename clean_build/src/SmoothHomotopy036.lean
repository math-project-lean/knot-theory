import LineContract036
import NativeIterate036
import PlotsPull036
import SwingFace036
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

theorem smooth_homotopy {f : M → M} (hf : ContMDiff (eu) (eu) ∞ f)
    {H : M × ℝ → M} (hH : ContMDiff (piH) (eu) ∞ H)
    (h₀ : ∀ q, H (q,0) = f q) (h₁ : ∀ q, H (q,1) = q)
    (a : NForm M (k+1)) (ha : dForm a = 0) :
    ∃ b : NForm M k, dForm b = a - pb hf (k+1) a ∧
      ∀ (g : Plane → M) (x : Plane), ContMDiffAt (eu) (eu) ∞ g x →
        face g b.val x = swing H a g x := by
  obtain ⟨b,hb⟩ := glue_swing hH a
  refine ⟨b,?_,read_swing hH a b hb⟩
  apply Subtype.ext
  apply coord_ext (fun c : Patch M => c) (fun q => ⟨mainPatch q,mem_chart_source Plane q⟩)
  intro c x hx
  have he : coord c b.val =ᶠ[𝓝 x] swing H a c.symm :=
    (c.open_target.eventually_mem hx).mono (hb c)
  rw [coord_d b c x hx,he.extDeriv_eq,local_swing_d hH a ha c x hx]
  change _ = face c.symm (a - pb hf (k+1) a).val x
  rw [face_sub,face_pb a hf (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hx))]
  simp only [h₀,h₁,Function.comp_def]

theorem plane_primitive (e : M ≃ₘ^∞⟮(eu), (eu)⟯ Plane)
    (a : NForm M (k+1)) (ha : dForm a = 0) :
    ∃ b : NForm M k, dForm b = a := by
  obtain ⟨b,hb,_⟩ := smooth_homotopy (f := fun _ => e.symm 0) contMDiff_const
    (lineSweep_smooth e) (lineSweep_base e) (lineSweep_top e) a ha
  rw [pb_const] at hb
  exact ⟨b,hb.trans (sub_zero a)⟩

variable {N : Type v} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold (eu) ∞ N]

theorem compress_primitive {j : N → M} (hj : ContMDiff (eu) (eu) ∞ j)
    {r : M → N} (hr : ContMDiff (eu) (eu) ∞ r) {K : Set N} (hr' : ∀ q, r q ∈ K)
    {H : M × ℝ → M} (hH : ContMDiff (piH) (eu) ∞ H)
    (h₀ : ∀ q, H (q,0) = j (r q)) (h₁ : ∀ q, H (q,1) = q)
    (a : NForm M (k+1)) (ha : dForm a = 0)
    (u : NForm N k) (hu : ∀ q ∈ K, (dForm u).val q = (pb hj (k+1) a).val q) :
    ∃ b : NForm M k, dForm b = a ∧ ∀ (g : Plane → M) (x : Plane),
      ContMDiffAt (eu) (eu) ∞ g x →
        face g b.val x = swing H a g x + face (r ∘ g) u.val x := by
  obtain ⟨b,hb,h⟩ := smooth_homotopy (hj.comp hr) hH h₀ h₁ a ha
  refine ⟨b + pb hr k u,?_,?_⟩
  · have hd : dForm (pb hr k u) = pb (hj.comp hr) (k+1) a := by
      rw [pb_d,pb_local _ _ hr (fun q => hu _ (hr' q))]
      exact DFunLike.congr_fun (Knot036Recovered.comp (eu) (eu) (eu) hj hr (k+1)) a
    change nativeD (eu) k _ = _
    rw [map_add,show nativeD (eu) k b = _ from hb,show nativeD (eu) k (pb hr k u) = _ from hd]
    exact sub_add_cancel a (pb (hj.comp hr) (k+1) a)
  · intro g x hg
    rw [face_add,h g x hg,face_pb u hr hg]

#print axioms smooth_homotopy
#print axioms plane_primitive
#print axioms compress_primitive
end Knot036.Tail
end
