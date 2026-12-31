import KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry

noncomputable section
open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SingularAnalysis SphereIntegration ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisCoverOffAxisHasItsActualSmoothLocalSheet

set_option linter.unusedVariables false in
def ExpectedWholeB2433 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    ∀ (c : Circle) (R : ℝ), 0 < R → R ≤ innerRadius K →
      let A := tubeArclengthSpatialChart K c
      let W := tubeArclengthSpatialRegion K c R
      let Φ := fun z : E => tubeMap K (tubeSourceCover n (A.symm z))
      ∀ (S : Set E), IsOpen S → S ⊆ W →
        ∀ a ∈ S, (A.symm a).2 ≠ 0 →
          ∃ e : OpenPartialHomeomorph E P,
            a ∈ e.source ∧ e.source ⊆ S ∩ {z | (A.symm z).2 ≠ 0} ∧
            ContMDiffOn 𝓘(ℝ,E) (𝓡 3) ∞ e e.source ∧
            ContMDiffOn (𝓡 3) 𝓘(ℝ,E) ∞ e.symm e.target ∧
            ∀ z ∈ e.source, ∃ hz : Φ z ∉ range K,
              let q : P := ⟨Φ z,hz⟩
              e z = q ∧ ∀ v : E,
                HEq (mfderiv 𝓘(ℝ,E) (𝓡 3) e z
                      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))
                    ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
                      (mfderiv 𝓘(ℝ,E) (𝓡 3) Φ z
                        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)))

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.DiagramEquivalence
open OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
open private actual_inclusion_invertible from
  KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry

private abbrev Spatial := EuclideanSpace ℝ (Fin 3)

/-- Use the actual centered target chart and restrict the inverse to the original smooth germ. -/
private theorem local_sheet_of_smooth_bijective {K : Representative}
    (f : Spatial → Complement K) (S : Set Spatial) (hS : IsOpen S)
    (hf : ContMDiffOn 𝓘(ℝ,Spatial) (𝓡 3) ∞ f S) (a : Spatial) (ha : a ∈ S)
    (hbij : Bijective (mfderiv 𝓘(ℝ,Spatial) (𝓡 3) f a)) :
    ∃ e : OpenPartialHomeomorph Spatial (Complement K),
      a ∈ e.source ∧ e.source ⊆ S ∧
      ContMDiffOn 𝓘(ℝ,Spatial) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ,Spatial) ∞ e.symm e.target ∧ EqOn e f e.source := by
  let d := chartAt Spatial (f a)
  have haD : f a ∈ d.source := mem_chart_source Spatial (f a)
  have hd : ContMDiffOn (𝓡 3) 𝓘(ℝ,Spatial) ∞ d d.source := contMDiffOn_chart
  have hdi : ContMDiffOn 𝓘(ℝ,Spatial) (𝓡 3) ∞ d.symm d.target := contMDiffOn_chart_symm
  let U := S ∩ f ⁻¹' d.source
  have hU : IsOpen U := hf.continuousOn.isOpen_inter_preimage hS d.open_source
  have haU : a ∈ U := ⟨ha,haD⟩
  let g := d ∘ f
  have hg : ContDiffOn ℝ ∞ g U :=
    (hd.comp (hf.mono inter_subset_left) inter_subset_right).contDiffOn
  have hDf := (hf.mdifferentiableOn (by simp) a ha).mdifferentiableAt (hS.mem_nhds ha)
  have hDd : d.MDifferentiable (𝓡 3) 𝓘(ℝ,Spatial) := mdifferentiable_chart (f a)
  have hmg : Bijective (mfderiv 𝓘(ℝ,Spatial) 𝓘(ℝ,Spatial) g a) := by
    change Bijective (mfderiv 𝓘(ℝ,Spatial) 𝓘(ℝ,Spatial) (d ∘ f) a)
    rw [mfderiv_comp a (hDd.mdifferentiableAt haD) hDf]
    exact (hDd.mfderiv_bijective haD).comp hbij
  have hfg : Bijective (fderiv ℝ g a) := by
    rw [mfderiv_eq_fderiv] at hmg
    convert hmg using 1 <;> rfl
  let L : Spatial ≃L[ℝ] Spatial :=
    (LinearEquiv.ofBijective (fderiv ℝ g a).toLinearMap hfg).toContinuousLinearEquiv
  obtain ⟨G, hG, _, hGg⟩ :=
    hg.exists_contDiff_eventuallyEq_of_finiteDimensional (hU.mem_nhds haU)
  have hDG : HasFDerivAt G (L : Spatial →L[ℝ] Spatial) a := by
    have h := (hG.differentiable (by simp) a).hasFDerivAt
    rw [hGg.fderiv_eq] at h
    exact h
  obtain ⟨β, hβ, haβ, hβF, hβI⟩ := exists_smooth_inverse_chart hG L hDG
  have hGerm : {z : Spatial | G z = g z} ∩ U ∈ 𝓝 a :=
    inter_mem hGg (hU.mem_nhds haU)
  obtain ⟨V, hV, hVO, haV⟩ := mem_nhds_iff.mp hGerm
  let b := β.restrOpen V hVO
  let db : PartialDiffeomorph 𝓘(ℝ,Spatial) 𝓘(ℝ,Spatial) Spatial Spatial ∞ :=
    { toPartialEquiv := b.toPartialEquiv
      open_source := b.open_source
      open_target := b.open_target
      contMDiffOn_toFun := (hβF.mono (fun _ hz => hz.1)).contMDiffOn
      contMDiffOn_invFun := (hβI.mono (fun _ hz => hz.1)).contMDiffOn }
  let dd : PartialDiffeomorph (𝓡 3) 𝓘(ℝ,Spatial) (Complement K) Spatial ∞ :=
    { toPartialEquiv := d.toPartialEquiv
      open_source := d.open_source
      open_target := d.open_target
      contMDiffOn_toFun := hd
      contMDiffOn_invFun := hdi }
  let sheet := db.trans dd.symm
  have hB (z : Spatial) (hz : z ∈ V) : b z = d (f z) := (hβ z).trans (hV hz).1
  refine ⟨sheet.toOpenPartialHomeomorph, ?_, ?_, sheet.contMDiffOn_toFun,
    sheet.contMDiffOn_invFun, ?_⟩
  · change a ∈ b.source ∧ b a ∈ d.target
    refine ⟨⟨haβ,haV⟩, ?_⟩
    rw [hB a haV]
    exact d.map_source haD
  · intro z hz
    change z ∈ b.source ∧ b z ∈ d.target at hz
    exact (hV hz.1.2).2.1
  · intro z hz
    change z ∈ b.source ∧ b z ∈ d.target at hz
    change d.symm (b z) = f z
    rw [hB z hz.1.2]
    exact d.left_inv (hV hz.1.2).2.2

/-- The derivative into the open complement has the actual ambient inclusion inverse. -/
private theorem complement_pull_derivative {K : Representative} {f : Spatial → Complement K}
    {Φ : Spatial → S3} {z : Spatial}
    (hf : MDifferentiableAt 𝓘(ℝ,Spatial) (𝓡 3) f z)
    (hEq : ((Subtype.val : Complement K → S3) ∘ f) =ᶠ[𝓝 z] Φ) :
    mfderiv 𝓘(ℝ,Spatial) (𝓡 3) f z =
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) (f z)).inverse.comp
        (mfderiv 𝓘(ℝ,Spatial) (𝓡 3) Φ z) := by
  have hInc : MDifferentiable (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) :=
    (show ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : Complement K → S3) from
      contMDiff_subtype_val).mdifferentiable (by simp)
  have hComp := hEq.mfderiv_eq (I := 𝓘(ℝ,Spatial)) (I' := 𝓡 3)
  rw [mfderiv_comp z (hInc (f z)) hf] at hComp
  apply ContinuousLinearMap.ext
  intro v
  have hVal := DFunLike.congr_fun hComp v
  exact ((actual_inclusion_invertible K (f z)).inverse_apply_eq.mpr hVal.symm).symm

/-- The original cover gives a smooth physical sheet on the regular part of any supplied open patch. -/
theorem the_same_original_axis_cover_off_axis_has_its_actual_smooth_local_sheet :
    ExpectedWholeB2433 := by
  classical
  intro K n hnpos hn P E c R hR hInner A W Φ S hS hSW a ha haOff
  let U : Set E := W ∩ {z | (A.symm z).2 ≠ 0}
  obtain ⟨_, hU, hOff, hSmooth, hJet, _, _, _⟩ :=
    the_original_end_axis_cover_has_its_actual_flat_arclength_geometry K n hnpos hn c R hR hInner
  let T := S ∩ U
  have hT : IsOpen T := hS.inter hU
  have haT : a ∈ T := ⟨ha,hSW ha,haOff⟩
  let q₀ : P := ⟨Φ a,hOff a haT.2⟩
  let f (z : E) : P := if h : Φ z ∉ range K then ⟨Φ z,h⟩ else q₀
  have hRead (z : E) (hz : z ∈ T) : (f z : S3) = Φ z := by
    have hOutside : Φ z ∉ range K := hOff z hz.2
    change (↑(if h : Φ z ∉ range K then (⟨Φ z,h⟩ : P) else q₀) : S3) = Φ z
    rw [dite_eq_left hOutside]
  have hEq (z : E) (hz : z ∈ T) : ((Subtype.val : P → S3) ∘ f) =ᶠ[𝓝 z] Φ :=
    Filter.eventuallyEq_of_mem (hT.mem_nhds hz) (fun y hy => hRead y hy)
  have hfAt (z : E) (hz : z ∈ T) : ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ f z :=
    (ContMDiffAt.subtypeVal_comp_iff (complementOpen K) f z).1
      ((hSmooth z hz.2).congr_of_eventuallyEq (hEq z hz))
  have hBij : Bijective (mfderiv 𝓘(ℝ,E) (𝓡 3) f a) := by
    let b := (NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm
    have hPt : f a = (⟨Φ a,hOff a haT.2⟩ : P) := Subtype.ext (hRead a haT)
    have hPull := complement_pull_derivative ((hfAt a haT).mdifferentiableAt (by simp)) (hEq a haT)
    have hJ : Bijective ((mfderiv 𝓘(ℝ,E) (𝓡 3) f a).comp b.toContinuousLinearMap) := by
      rw [hPull, hPt, ContinuousLinearMap.comp_assoc]
      exact (hJet a haT.2 (hOff a haT.2)).1
    exact (Function.Bijective.of_comp_iff _ b.bijective).1 hJ
  obtain ⟨e, hae, heT, heF, heI, hef⟩ :=
    local_sheet_of_smooth_bijective f T hT (fun z hz => (hfAt z hz).contMDiffWithinAt) a haT hBij
  refine ⟨e, hae, fun _ hz => ⟨(heT hz).1,(heT hz).2.2⟩, heF, heI, ?_⟩
  have heRead (z : E) (hz : z ∈ e.source) : (e z : S3) = Φ z :=
    (congrArg Subtype.val (hef hz)).trans (hRead z (heT hz))
  intro z hz
  have hzOff : Φ z ∉ range K := hOff z (heT hz).2
  have hePt : e z = (⟨Φ z,hzOff⟩ : P) := Subtype.ext (heRead z hz)
  refine ⟨hzOff, hePt, ?_⟩
  intro v
  have hGerm : ((Subtype.val : P → S3) ∘ e) =ᶠ[𝓝 z] Φ :=
    Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hz) (fun y hy => heRead y hy)
  have hDe := (heF z hz).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
    (e.open_source.mem_nhds hz)
  have hPull := complement_pull_derivative hDe hGerm
  apply heq_of_eq
  let t := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v
  change mfderiv 𝓘(ℝ,E) (𝓡 3) e z t =
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) (⟨Φ z,hzOff⟩ : P)).inverse
      (mfderiv 𝓘(ℝ,E) (𝓡 3) Φ z t)
  calc
    mfderiv 𝓘(ℝ,E) (𝓡 3) e z t =
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) (e z)).inverse
          (mfderiv 𝓘(ℝ,E) (𝓡 3) Φ z t) := DFunLike.congr_fun hPull t
    _ = _ := by
      have hValue := congrArg (fun q : P =>
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
          (mfderiv 𝓘(ℝ,E) (𝓡 3) Φ z t)) hePt
      exact hValue

end KnotHolonomy.ProofExecution20261113.OriginalAxisCoverOffAxisHasItsActualSmoothLocalSheet
