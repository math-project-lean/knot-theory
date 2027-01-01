import LocalPair
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeCarrier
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

abbrev NForm (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] (q : ℕ) :=
  ↥(NativeSmooth (M := M) (eu) q)
abbrev NRaw (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] (q : ℕ) :=
  PointForms (M := M) (eu) q
abbrev PE (q : ℕ) := Plane [⋀^Fin q]→L[ℝ] ℂ
abbrev Patch (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] :=
  PartialDiffeomorph (eu) (eu) M Plane ∞

def face (f : Plane → M) (a : NRaw M k) (z : Plane) : PE k :=
  (a (f z)).compContinuousLinearMap
    ((mfderiv (eu) (eu) f z).comp (NormedSpace.fromTangentSpace z).symm.toContinuousLinearMap)

theorem face_at (f : Plane → M) (a : NRaw M k) (z : Plane) (v : Fin k → Plane) :
    face f a z v = a (f z) (fun j => mfderiv (eu) (eu) f z
      ((NormedSpace.fromTangentSpace z).symm (v j))) := rfl

theorem face_germ {f g : Plane → M} {z : Plane}
    (h : f =ᶠ[𝓝 z] g) (a : NRaw M k) : face f a z = face g a z := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [face_at,face_at,h.mfderiv_eq]
  generalize ht : mfderiv (eu) (eu) g z = T
  have he := h.eq_of_nhds
  generalize g z = q at T he ⊢
  subst q
  rfl

theorem face_comp (f : Plane → M) (g : Plane → Plane) (a : NRaw M k)
    (x : Plane) (hf : MDifferentiableAt (eu) (eu) f (g x)) (hg : DifferentiableAt ℝ g x) :
    face (f ∘ g) a x = (face f a (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [face_at,mfderiv_comp x hf (mdifferentiableAt_iff_differentiableAt.mpr hg),mfderiv_eq_fderiv]
  rfl

theorem face_chartAt (a : NRaw M k) (q : M) :
    nativeCoordinate (eu) k a q = face (chartAt Plane q).symm a := by
  funext z
  unfold nativeCoordinate
  dsimp only
  rw [show Set.range (⇑(eu)) = univ from Set.range_id, mfderivWithin_univ]
  rfl

def coord (c : Patch M) (a : NRaw M k) := face c.symm a

theorem coord_pull (c : Patch M) (f : Plane → M) (a : NRaw M k)
    (x : Plane) (hf : ContMDiffAt (eu) (eu) ∞ f x) (hx : f x ∈ c.source) :
    face f a x = (coord c a (c (f x))).compContinuousLinearMap
      (fderiv ℝ (fun y => c (f y)) x) := by
  have ht : (c.symm ∘ (c ∘ f) : Plane → M) =ᶠ[𝓝 x] f := by
    filter_upwards [hf.continuousAt (c.open_source.mem_nhds hx)] with y hy
    exact c.toPartialEquiv.left_inv hy
  refine (face_germ ht a).symm.trans ?_
  exact face_comp c.symm (c ∘ f) a x
    (c.symm.mdifferentiableAt (by simp) (c.toPartialEquiv.map_source hx))
    ((contMDiffAt_iff_contDiffAt.mp
      ((c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hx)).comp x hf)).differentiableAt
      (by simp))

#print axioms NForm
#print axioms NRaw
#print axioms PE
#print axioms Patch
#print axioms face
#print axioms face_at
#print axioms face_germ
#print axioms face_comp
#print axioms face_chartAt
#print axioms coord
#print axioms coord_pull
end Knot036.Tail
end
