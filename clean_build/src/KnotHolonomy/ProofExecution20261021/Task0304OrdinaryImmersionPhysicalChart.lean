import KnotHolonomy.Dots.SharedGeometry
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
open Set Function _root_.Topology Manifold IsManifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry (E4)
set_option autoImplicit false
universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304OrdinaryImmersionPhysicalChart
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem ordinary_immersion_physical_chart
    (S : Type v) [TopologicalSpace S] [ChartedSpace Plane S]
    [IsManifold (𝓡 2) ∞ S]
    (K : Set E4) (g : S → E4) (hmem : ∀ x : S, g x ∈ K)
    (hopen : _root_.Topology.IsOpenEmbedding
      (fun x : S => (⟨g x, hmem x⟩ : ↥K)))
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, E4) ∞ g)
    (hginj : ∀ x : S, Injective (mfderiv (𝓡 2) 𝓘(ℝ, E4) g x))
    (p : S) :
    ∃ chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane,
      chi.target = (chartAt Plane p).target ∧
      (∀ z : Plane, (chi.symm z).down.val = g ((chartAt Plane p).symm z)) ∧
      (ULift.up (⟨g p, hmem p⟩ : ↥K) : ULift.{u} ↥K) ∈ chi.source ∧
      chi (ULift.up (⟨g p, hmem p⟩ : ↥K) : ULift.{u} ↥K) = chartAt Plane p p ∧
      (∀ z ∈ chi.target,
        ContDiffAt ℝ ∞ (fun y : Plane => (chi.symm y).down.val) z ∧
        Injective (fderiv ℝ (fun y : Plane => (chi.symm y).down.val) z)) := by
  letI : Nonempty S := ⟨p⟩
  let j : S → ↥K := fun x => ⟨g x, hmem x⟩
  let J : OpenPartialHomeomorph S ↥K := hopen.toOpenPartialHomeomorph j
  let e : OpenPartialHomeomorph S Plane := chartAt Plane p
  let uK : ULift.{u} ↥K ≃ₜ ↥K := Homeomorph.ulift
  let chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane :=
    uK.toOpenPartialHomeomorph.trans (J.symm.trans e)
  have htarget : chi.target = e.target := by
    change (e.target ∩ e.symm ⁻¹' (Set.univ : Set S)) ∩
      (Set.univ : Set Plane) = e.target
    simp
  have hinv : ∀ z : Plane, (chi.symm z).down.val = g (e.symm z) := by
    intro z
    change ((j (e.symm z) : ↥K) : E4) = g (e.symm z)
    rfl
  have hleft : J.symm (j p) = p :=
    _root_.Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv
      (f := j) (h := hopen) (x := p)
  have hcenter : (ULift.up (j p) : ULift.{u} ↥K) ∈ chi.source := by
    have hpJ : p ∈ J.source := by
      simp only [J, _root_.Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
        Set.mem_univ]
    have hjp : j p ∈ J.symm.source := J.map_source hpJ
    have hinner : j p ∈ (J.symm.trans e).source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨hjp, ?_⟩
      change J.symm (j p) ∈ e.source
      rw [hleft]
      exact mem_chart_source Plane p
    change (ULift.up (j p) : ULift.{u} ↥K) ∈
      (uK.toOpenPartialHomeomorph.trans (J.symm.trans e)).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨by change True; trivial, hinner⟩
  have hvalue : chi (ULift.up (j p) : ULift.{u} ↥K) = e p := by
    change e (J.symm (j p)) = e p
    rw [hleft]
  have hcoord : (fun z : Plane => (chi.symm z).down.val) = g ∘ e.symm :=
    funext hinv
  refine ⟨chi, htarget, hinv, hcenter, hvalue, ?_⟩
  intro q hq
  have hqt : q ∈ e.target := by rwa [htarget] at hq
  rw [hcoord]
  have hsOn : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target :=
    contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := p)
  have hs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e.symm q :=
    hsOn.contMDiffAt (e.open_target.mem_nhds hqt)
  refine ⟨((hg (e.symm q)).comp q hs).contDiffAt, ?_⟩
  have he : e.MDifferentiable (𝓡 2) (𝓡 2) :=
    mdifferentiable_chart (I := 𝓡 2) p
  have hmf : Injective (mfderiv (𝓡 2) 𝓘(ℝ, E4) (g ∘ e.symm) q) := by
    rw [mfderiv_comp q (hg.mdifferentiableAt (by simp))
      (he.mdifferentiableAt_symm hqt)]
    exact (hginj (e.symm q)).comp (he.symm.mfderiv_injective hqt)
  let A := NormedSpace.fromTangentSpace (𝕜 := ℝ) q
  let B := NormedSpace.fromTangentSpace (𝕜 := ℝ) ((g ∘ e.symm) q)
  have hderiv (w : Plane) :
      mfderiv (𝓡 2) 𝓘(ℝ, E4) (g ∘ e.symm) q (A.symm w) =
        B.symm (fderiv ℝ (g ∘ e.symm) q w) := by
    rw [mfderiv_eq_fderiv]
    change B.symm (fderiv ℝ (g ∘ e.symm) q (A (A.symm w))) = _
    rw [A.apply_symm_apply]
  intro a b hab
  apply A.symm.injective
  apply hmf
  calc
    _ = B.symm (fderiv ℝ (g ∘ e.symm) q a) := hderiv a
    _ = B.symm (fderiv ℝ (g ∘ e.symm) q b) := congrArg B.symm hab
    _ = _ := (hderiv b).symm

end KnotHolonomy.ProofExecution20261021.Task0304OrdinaryImmersionPhysicalChart
