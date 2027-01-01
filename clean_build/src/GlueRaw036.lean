import FormFace036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Knot036.Tail

open Set
open Filter
open Function
open Topology
open Manifold
open scoped Topology Manifold ContDiff
open Knot036.Chart

local notation "eu" => 𝓘(ℝ, Plane)

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}

/-- Compatible continuous alternating coefficients on the charts of a
cover give a pointwise alternating form. -/
theorem glue_raw (C : ι → Patch M) (hc : ∀ p, ∃ i, p ∈ (C i).source)
    (a : ι → Plane → PE k)
    (h : ∀ i j, let e := (C i).symm.trans (C j)
      ∀ z ∈ e.source,
        (a j (e z)).compContinuousLinearMap (fderiv ℝ e z) = a i z) :
    ∃ b : NRaw M k, ∀ i z, z ∈ (C i).target → coord (C i) b z = a i z := by
  let pick (p : M) : ι := Classical.choose (hc p)
  let b : NRaw M k := fun p =>
    (a (pick p) (C (pick p) p)).compContinuousLinearMap
      ((NormedSpace.fromTangentSpace (C (pick p) p)).toContinuousLinearMap.comp
        (mfderiv eu eu (C (pick p)) p))
  refine ⟨b, ?_⟩
  intro i z hz
  let p := (C i).symm z
  let j := pick p
  let e := (C i).symm.trans (C j)
  have hpj : p ∈ (C j).source := Classical.choose_spec (hc p)
  have hez : z ∈ e.source := ⟨hz, hpj⟩
  have hcomp : mfderiv eu eu e z =
      (mfderiv eu eu (C j) p).comp (mfderiv eu eu (C i).symm z) :=
    mfderiv_comp z ((C j).mdifferentiableAt (by simp) hpj)
      ((C i).symm.mdifferentiableAt (by simp) hz)
  have hslot (v : Plane) :
      NormedSpace.fromTangentSpace (e z)
        (mfderiv eu eu (C j) p
          (mfderiv eu eu (C i).symm z ((NormedSpace.fromTangentSpace z).symm v))) =
        fderiv ℝ e z v := by
    have hvalue := DFunLike.congr_fun hcomp ((NormedSpace.fromTangentSpace z).symm v)
    have ht := congrArg (fun w : TangentSpace eu (e z) =>
      NormedSpace.fromTangentSpace (e z) w) hvalue.symm
    rw [mfderiv_eq_fderiv] at ht
    exact ht
  calc
    coord (C i) b z = (a j (e z)).compContinuousLinearMap (fderiv ℝ e z) := by
      apply ContinuousAlternatingMap.ext
      intro v
      change face (C i).symm b z v = _
      rw [face_at]
      change a j (e z) (fun l => NormedSpace.fromTangentSpace (e z)
        (mfderiv eu eu (C j) p
          (mfderiv eu eu (C i).symm z ((NormedSpace.fromTangentSpace z).symm (v l))))) =
        a j (e z) (fun l => fderiv ℝ e z (v l))
      exact congrArg (fun w : Fin k → Plane => a j (e z) w) (funext fun l => hslot (v l))
    _ = a i z := h i j z hez

/-- The coefficients of a pointwise form in covering charts determine
the form. -/
theorem coord_ext (C : ι → Patch M) (hc : ∀ p, ∃ i, p ∈ (C i).source)
    {b d : NRaw M k}
    (h : ∀ i z, z ∈ (C i).target → coord (C i) b z = coord (C i) d z) :
    b = d := by
  funext p
  obtain ⟨i, hi⟩ := hc p
  let c := C i
  let z := c p
  have hz : z ∈ c.target := c.toPartialEquiv.map_source hi
  have hp : c.symm z = p := c.toPartialEquiv.left_inv hi
  have hlocal : ((c.symm : Plane → M) ∘ (c : M → Plane)) =ᶠ[𝓝 p] id := by
    filter_upwards [c.open_source.mem_nhds hi] with y hy
    exact c.toPartialEquiv.left_inv hy
  have hderiv : (mfderiv eu eu c.symm z).comp (mfderiv eu eu c p) =
      (tangentSpaceCast eu p (c.symm z)).toContinuousLinearMap := by
    calc
      _ = mfderiv eu eu ((c.symm : Plane → M) ∘ (c : M → Plane)) p :=
        (mfderiv_comp p (c.symm.mdifferentiableAt (by simp) hz)
          (c.mdifferentiableAt (by simp) hi)).symm
      _ = _ := by rw [hlocal.mfderiv_eq, mfderiv_id, ContinuousLinearMap.comp_id]; rfl
  apply ContinuousAlternatingMap.ext
  intro v
  let u (l : Fin k) : Plane :=
    NormedSpace.fromTangentSpace z (mfderiv eu eu c p (v l))
  have hvalue := congrArg (fun A : PE k => A u) (h i z hz)
  change face c.symm b z u = face c.symm d z u at hvalue
  rw [face_at, face_at] at hvalue
  have hargs : (fun l => mfderiv eu eu c.symm z ((NormedSpace.fromTangentSpace z).symm (u l))) =
      fun l => tangentSpaceCast eu p (c.symm z) (v l) := by
    funext l
    simp only [u, ContinuousLinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun hderiv (v l)
  rw [hargs] at hvalue
  generalize c.symm z = q at hp hvalue
  subst q
  exact hvalue

#print axioms glue_raw
#print axioms coord_ext

end Knot036.Tail
