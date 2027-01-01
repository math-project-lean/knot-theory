import FormExterior036
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativePullback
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

abbrev pb {f : M → N} (hf : ContMDiff (eu) (eu) ∞ f) (i : ℕ) :=
  nativeSmoothPullback (eu) (eu) hf i

theorem face_pb (a : NForm N k) {f : M → N} (hf : ContMDiff (eu) (eu) ∞ f)
    {g : Plane → M} {x : Plane} (hg : ContMDiffAt (eu) (eu) ∞ g x) :
    face g (pb hf k a).val x = face (f ∘ g) a.val x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [face_at,face_at,mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
  rfl

theorem pb_d (a : NForm N k) {f : M → N} (hf : ContMDiff (eu) (eu) ∞ f) :
    dForm (pb hf k a) = pb hf (k+1) (dForm a) :=
  DFunLike.congr_fun (nativeD_pullback (eu) (eu) hf k) a

theorem pb_const (a : NForm N (k+1)) (p : N) :
    pb (M:=M) (contMDiff_const (c := p)) (k+1) a = 0 := by
  apply Subtype.ext
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  change a.val p (fun i => mfderiv (eu) (eu) (fun _ : M => p) q (v i)) = 0
  rw [mfderiv_const]
  exact (a.val p).map_zero

theorem pb_local (a b : NForm N k) {f : M → N} (hf : ContMDiff (eu) (eu) ∞ f)
    (h : ∀ p, a.val (f p) = b.val (f p)) : pb hf k a = pb hf k b := by
  apply Subtype.ext
  funext p
  exact congrArg (fun A => A.compContinuousLinearMap (mfderiv (eu) (eu) f p)) (h p)

theorem face_sub (a b : NForm M k) (g : Plane → M) (z : Plane) :
    face g (a - b).val z = face g a.val z - face g b.val z :=
  ContinuousAlternatingMap.ext fun _ => rfl

theorem face_add (a b : NForm M k) (g : Plane → M) (z : Plane) :
    face g (a + b).val z = face g a.val z + face g b.val z :=
  ContinuousAlternatingMap.ext fun _ => rfl

theorem coord_pb (a : NForm N k) {f : M → N} (hf : ContMDiff (eu) (eu) ∞ f)
    (c : Patch M) (x : Plane) (hx : x ∈ c.target) :
    coord c (pb hf k a).val x = face (f ∘ c.symm) a.val x :=
  face_pb a hf (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hx))

theorem pb_closed (a : NForm N k) (ha : dForm a = 0) {f : M → N}
    (hf : ContMDiff (eu) (eu) ∞ f) : dForm (pb hf k a) = 0 := by
  rw [pb_d,ha,map_zero]

#print axioms pb
#print axioms face_pb
#print axioms pb_d
#print axioms pb_const
#print axioms pb_local
#print axioms face_sub
#print axioms face_add
#print axioms coord_pb
#print axioms pb_closed
end Knot036.Tail
end
