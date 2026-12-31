import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotHolonomy.ProofExecution20261021.Task0304RegularFibreAmbientThreeChart

open KnotHolonomy.Unknotting.SphereChart (E4)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem actual_normal_form_four_three
    (f : E4 → ℝ) (U : Set E4) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (p : E4) (hp : p ∈ U)
    (hdf : fderiv ℝ f p ≠ 0) :
    ∃ e : OpenPartialHomeomorph E4 (ℝ × E3),
      p ∈ e.source ∧ e p = (f p, 0) ∧
      (∀ x : E4, (e x).1 = f x) ∧
      (∀ x ∈ e.source, x ∈ U) ∧
      (∀ y ∈ e.target,
        ContDiffAt ℝ ∞ e.symm y ∧ Injective (fderiv ℝ e.symm y)) ∧
      ∃ k : E4 → E3, ContDiff ℝ ∞ k ∧
        (∀ x : E4, (e x).2 = k x) := by
  classical
  let D : E4 →L[ℝ] ℝ := fderiv ℝ f p
  have hDne : D ≠ 0 := hdf
  have hv : ∃ v : E4, D v ≠ 0 := by
    by_contra hn
    apply hDne
    ext v
    exact not_ne_iff.mp (not_exists.mp hn v)
  obtain ⟨v, hv⟩ := hv
  have hsurj : Surjective D := by
    intro r
    refine ⟨(r / D v) • v, ?_⟩
    simp [map_smul, smul_eq_mul, hv]
  have hrange : D.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim : Module.finrank ℝ D.ker = 3 := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    change Module.finrank ℝ D.range + Module.finrank ℝ D.ker = Module.finrank ℝ E4 at h
    rw [hrange] at h
    have h4 : Module.finrank ℝ E4 = 4 := by
      simp [KnotHolonomy.Unknotting.SphereChart.E4]
    have hk : 1 + Module.finrank ℝ D.ker = 4 := by
      simpa [h4] using h
    exact Nat.add_left_cancel (show 1 + Module.finrank ℝ D.ker = 1 + 3 by simpa using hk)
  let kEquiv : D.ker ≃L[ℝ] E3 :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa [E3] using hdim)
  have hfp : ContDiffAt ℝ ∞ f p := (hf p hp).contDiffAt (hU.mem_nhds hp)
  have hs : HasStrictFDerivAt f D p := hfp.hasStrictFDerivAt (by simp)
  let hc := D.ker_closedComplemented_of_finiteDimensional_range
  let phi : ImplicitFunctionData ℝ E4 ℝ D.ker :=
    hs.implicitFunctionDataOfComplemented f D hrange hc
  let P : E4 →L[ℝ] D.ker := Classical.choose hc
  let H : (ℝ × D.ker) ≃L[ℝ] (ℝ × E3) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr kEquiv
  let G : E4 → ℝ × E3 := fun x => H (phi.prodFun x)
  let L0 : E4 ≃L[ℝ] (ℝ × D.ker) :=
    phi.leftDeriv.equivProdOfSurjectiveOfIsCompl phi.rightDeriv
      phi.range_leftDeriv phi.range_rightDeriv phi.isCompl_ker
  let L : E4 ≃L[ℝ] (ℝ × E3) := L0.trans H
  have hGs : HasStrictFDerivAt G (L : E4 →L[ℝ] ℝ × E3) p := by
    simpa [G, L, L0, Function.comp_def] using
      H.hasStrictFDerivAt.comp p phi.hasStrictFDerivAt
  have hGOn : ContDiffOn ℝ ∞ G U := by
    change ContDiffOn ℝ ∞ (fun x => (f x, kEquiv (P (x - p)))) U
    exact hf.prodMk
      ((kEquiv.contDiff.comp (P.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn)
  have hGp : ContDiffAt ℝ ∞ G p := (hGOn p hp).contDiffAt (hU.mem_nhds hp)
  let e0 : OpenPartialHomeomorph E4 (ℝ × E3) :=
    hGp.toOpenPartialHomeomorph G hGs.hasFDerivAt (by simp)
  have he0 : (e0 : E4 → ℝ × E3) = G :=
    hGp.toOpenPartialHomeomorph_coe hGs.hasFDerivAt (by simp)
  have hp0 : p ∈ e0.source :=
    hGp.mem_toOpenPartialHomeomorph_source hGs.hasFDerivAt (by simp)
  have hInvP : (fderiv ℝ G p).IsInvertible := by
    rw [hGs.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  have hInvEvent : ∀ᶠ x in 𝓝 p, (fderiv ℝ G x).IsInvertible :=
    (hGp.continuousAt_fderiv (by simp)).eventually hInvP.eventually_nhds
  obtain ⟨V, hVsub, hVopen, hpV⟩ :=
    mem_nhds_iff.mp (inter_mem hInvEvent (hU.mem_nhds hp))
  let e := e0.restrOpen V hVopen
  have he : (e : E4 → ℝ × E3) = G := by
    funext x
    exact congrFun he0 x
  have hsource : ∀ x ∈ e.source, x ∈ U := by
    intro x hx
    change x ∈ e0.source ∧ x ∈ V at hx
    exact (hVsub hx.2).2
  have hfst : ∀ x : E4, (e x).1 = f x := by
    intro x
    rw [he]
    rfl
  refine ⟨e, ⟨hp0, hpV⟩, ?_, hfst, hsource, ?_, ?_⟩
  · rw [he]
    simp [G, H, phi, P, ImplicitFunctionData.prodFun,
      HasStrictFDerivAt.implicitFunctionDataOfComplemented]
  · intro y hy
    have hx := e.map_target hy
    change e.symm y ∈ e0.source ∧ e.symm y ∈ V at hx
    obtain ⟨Ly, hLy⟩ := (hVsub hx.2).1
    have hGU : e.symm y ∈ U := (hVsub hx.2).2
    have hGAt : ContDiffAt ℝ ∞ G (e.symm y) :=
      (hGOn (e.symm y) hGU).contDiffAt (hU.mem_nhds hGU)
    have heD : HasFDerivAt e (Ly : E4 →L[ℝ] ℝ × E3) (e.symm y) := by
      rw [he, hLy]
      exact (hGAt.differentiableAt (by simp)).hasFDerivAt
    have heAt : ContDiffAt ℝ ∞ e (e.symm y) := by
      rw [he]
      exact hGAt
    have hInvAt : ContDiffAt ℝ ∞ e.symm y := e.contDiffAt_symm hy heD heAt
    have hInvD : HasFDerivAt e.symm (Ly.symm : (ℝ × E3) →L[ℝ] E4) y :=
      e.hasFDerivAt_symm hy heD
    refine ⟨hInvAt, ?_⟩
    rw [hInvD.fderiv]
    exact Ly.symm.injective
  · refine ⟨fun x => kEquiv (P (x - p)), ?_, ?_⟩
    · exact kEquiv.contDiff.comp (P.contDiff.comp (contDiff_id.sub contDiff_const))
    · intro x
      rw [he]
      rfl

private theorem actual_fibre_chart_from_normal_form
    (f : E4 → ℝ) (U : Set E4) (p : E4)
    (e : OpenPartialHomeomorph E4 (ℝ × E3))
    (hp : p ∈ e.source) (hcenter : e p = (f p, 0))
    (hfst : ∀ x : E4, (e x).1 = f x)
    (hsource : ∀ x ∈ e.source, x ∈ U)
    (hinverse : ∀ y ∈ e.target,
      ContDiffAt ℝ ∞ e.symm y ∧ Injective (fderiv ℝ e.symm y)) :
    ∃ chi : OpenPartialHomeomorph ↥{x : E4 | f x = f p} E3,
      (⟨p, rfl⟩ : ↥{x : E4 | f x = f p}) ∈ chi.source ∧
      chi ⟨p, rfl⟩ = 0 ∧ (∀ x ∈ chi.source, x.val ∈ U) ∧
      ContDiffOn ℝ ∞ (fun z : E3 => (chi.symm z).val) chi.target ∧
      (∀ z ∈ chi.target,
        Injective (fderiv ℝ (fun y : E3 => (chi.symm y).val) z)) ∧
      (∀ x : ↥{x : E4 | f x = f p}, chi x = (e x.val).2) := by
  classical
  let A : Set E4 := {x | f x = f p}
  let T : Set E3 := {z | (f p, z) ∈ e.target}
  have hT : IsOpen T := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hpair (x : A) : (f p, (e x.val).2) = e x.val := by
    apply Prod.ext
    · exact ((hfst x.val).trans x.property).symm
    · rfl
  have hlevel (z : E3) (hz : z ∈ T) : f (e.symm (f p, z)) = f p := by
    calc
      f (e.symm (f p, z)) = (e (e.symm (f p, z))).1 := (hfst _).symm
      _ = f p := congrArg Prod.fst (e.right_inv hz)
  let inv : E3 → A := fun z =>
    if hz : z ∈ T then ⟨e.symm (f p, z), hlevel z hz⟩ else ⟨p, rfl⟩
  have hinvval (z : E3) (hz : z ∈ T) : (inv z).val = e.symm (f p, z) := by
    simp only [inv, dif_pos hz]
  have hmap (x : A) (hx : x.val ∈ e.source) : (e x.val).2 ∈ T := by
    change (f p, (e x.val).2) ∈ e.target
    rw [hpair x]
    exact e.map_source hx
  let chi : OpenPartialHomeomorph A E3 :=
    { toFun := fun x => (e x.val).2
      invFun := inv
      source := {x | x.val ∈ e.source}
      target := T
      map_source' := hmap
      map_target' := by
        intro z hz
        change (inv z).val ∈ e.source
        rw [hinvval z hz]
        exact e.map_target hz
      left_inv' := by
        intro x hx
        apply Subtype.ext
        change (inv (e x.val).2).val = x.val
        rw [hinvval _ (hmap x hx), hpair x]
        exact e.left_inv hx
      right_inv' := by
        intro z hz
        change (e (inv z).val).2 = z
        rw [hinvval z hz]
        exact congrArg Prod.snd (e.right_inv hz)
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := hT
      continuousOn_toFun :=
        (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx)).snd
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        change Continuous (fun z : T => inv z.val)
        have heInv : Continuous (fun q : e.target => e.symm q.val) :=
          continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm
        let j : T → e.target := fun z => ⟨(f p, z.val), z.property⟩
        have hj : Continuous j :=
          (continuous_const.prodMk continuous_subtype_val).subtype_mk _
        have hvalCont : Continuous (fun z : T => e.symm (f p, z.val)) := heInv.comp hj
        have hcont : Continuous
            (fun z : T => (⟨e.symm (f p, z.val), hlevel z.val z.property⟩ : A)) :=
          hvalCont.subtype_mk _
        have heq : (fun z : T => inv z.val) =
            (fun z : T => (⟨e.symm (f p, z.val), hlevel z.val z.property⟩ : A)) := by
          funext z
          exact Subtype.ext (hinvval z.val z.property)
        rw [heq]
        exact hcont }
  have hphysical (z : E3) (hz : z ∈ chi.target) :
      (chi.symm z).val = e.symm (f p, z) := hinvval z hz
  have hlocal (z : E3) (hz : z ∈ chi.target) :
      (fun y : E3 => (chi.symm y).val) =ᶠ[𝓝 z] (fun y : E3 => e.symm (f p, y)) := by
    filter_upwards [chi.open_target.mem_nhds hz] with y hy
    exact hphysical y hy
  have hsmooth (z : E3) (hz : z ∈ chi.target) :
      ContDiffAt ℝ ∞ (fun y : E3 => (chi.symm y).val) z := by
    have ha := (hinverse (f p, z) hz).1
    have hcomp : ContDiffAt ℝ ∞ (fun y : E3 => e.symm (f p, y)) z :=
      ha.comp z (contDiffAt_const.prodMk contDiffAt_id)
    exact hcomp.congr_of_eventuallyEq (hlocal z hz)
  refine ⟨chi, hp, ?_, ?_, ?_, ?_, ?_⟩
  · change (e p).2 = 0
    rw [hcenter]
  · intro x hx
    exact hsource x.val hx
  · intro z hz
    exact (hsmooth z hz).contDiffWithinAt
  · intro z hz
    have hEq : fderiv ℝ (fun y : E3 => (chi.symm y).val) z =
        fderiv ℝ (fun y : E3 => e.symm (f p, y)) z := (hlocal z hz).fderiv_eq
    have hc : HasFDerivAt (fun _ : E3 => f p) (0 : E3 →L[ℝ] ℝ) z :=
      hasFDerivAt_const (f p) z
    have hslice := hc.prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
    have hCompD :=
      ((hinverse (f p, z) hz).1.differentiableAt (by simp)).hasFDerivAt.comp z hslice
    have hCompEq : fderiv ℝ (fun y : E3 => e.symm (f p, y)) z = _ := hCompD.fderiv
    rw [hEq, hCompEq]
    intro v w hvw
    have heq := (hinverse (f p, z) hz).2 hvw
    exact congrArg (fun a : ℝ × E3 => a.2) heq
  · intro x
    rfl

/-- An actual chart of the same literal regular scalar level, retaining every
conclusion of actual_regular_fibre_three_chart and also an ambient globally
smooth forward coordinate. No manifold atlas or boundary assertion is made. -/
theorem actual_regular_fibre_ambient_three_chart :
    ∀ (f : E4 → ℝ) (U : Set E4) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (p : E4)
    (hp : p ∈ U) (hdf : fderiv ℝ f p ≠ 0),
    ∃ chi : OpenPartialHomeomorph ↥{x : E4 | f x = f p} (EuclideanSpace ℝ (Fin 3)),
      ((⟨p, rfl⟩ : ↥{x : E4 | f x = f p}) ∈ chi.source ∧
        chi ⟨p, rfl⟩ = 0 ∧ (∀ x ∈ chi.source, x.val ∈ U) ∧
        ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => (chi.symm z).val) chi.target ∧
        (∀ z ∈ chi.target, Injective (fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin 3) => (chi.symm y).val) z))) ∧
      ∃ k : E4 → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ ∞ k ∧ (∀ x ∈ chi.source, chi x = k x.val) := by
  intro f U hU hf p hp hdf
  obtain ⟨e, hpE, hcenter, hfst, hsource, hinverse, k, hk, hsecond⟩ :=
    actual_normal_form_four_three f U hU hf p hp hdf
  obtain ⟨chi, hpChi, hzero, hsub, hsmooth, hinj, hchi⟩ :=
    actual_fibre_chart_from_normal_form f U p e hpE hcenter hfst hsource hinverse
  refine ⟨chi, ⟨hpChi, hzero, hsub, hsmooth, hinj⟩, k, hk, ?_⟩
  intro x hx
  calc
    chi x = (e x.val).2 := hchi x
    _ = k x.val := hsecond x.val

end KnotHolonomy.ProofExecution20261021.Task0304RegularFibreAmbientThreeChart
