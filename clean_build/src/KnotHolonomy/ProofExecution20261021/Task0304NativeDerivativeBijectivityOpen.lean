import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

namespace KnotHolonomy.ProofExecution20261021.Task0304NativeDerivativeBijectivityOpen

open Set Filter Manifold IsManifold

private theorem bijective_comp_right_iff
    {A B C : Type*} (f : B → C) (g : A → B) (hg : Function.Bijective g) :
    Function.Bijective (fun x => f (g x)) ↔ Function.Bijective f := by
  constructor
  · intro hfg
    constructor
    · intro b₁ b₂ hb
      obtain ⟨a₁, rfl⟩ := hg.2 b₁
      obtain ⟨a₂, rfl⟩ := hg.2 b₂
      exact congrArg g (hfg.1 hb)
    · intro c
      obtain ⟨a, ha⟩ := hfg.2 c
      exact ⟨g a, ha⟩
  · intro hf
    exact hf.comp hg

private theorem fixed_target_regular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (p : M) :
    let e := extChartAt I p
    UniqueDiffOn ℝ e.target ∧ ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := by
  intro e
  have hunique : UniqueDiffOn ℝ e.target := by
    intro a ha
    have haR : a ∈ range I := by
      refine ⟨(chartAt H p) (e.symm a), ?_⟩
      exact e.right_inv ha
    have hR : UniqueDiffWithinAt ℝ (range I) a :=
      I.uniqueDiffOn.uniqueDiffWithinAt haR
    have htarget : e.target ∈ 𝓝[range I] a :=
      extChartAt_target_mem_nhdsWithin_of_mem (I := I) (x := p) ha
    exact (hR.inter' htarget).mono inter_subset_right
  have htarget : MapsTo f e.source (extChartAt 𝓘(ℝ, F) (f p)).source := by
    intro x hx
    rw [extChartAt_model_space_eq_id]
    exact mem_univ _
  have hcoord :=
    (contMDiffOn_iff_of_subset_source' (I := I) (I' := 𝓘(ℝ, F))
      (x := p) (y := f p) (f := f) (s := e.source)
      (Subset.refl _) htarget).1 hf.contMDiffOn
  have himage : e '' e.source = e.target := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact e.map_source hx
    · intro ha
      exact ⟨e.symm a, e.map_target ha, e.right_inv ha⟩
  rw [himage] at hcoord
  refine ⟨hunique, ?_⟩
  simpa only [e, extChartAt_model_space_eq_id, Function.comp_def, PartialEquiv.refl_coe, id] using hcoord

private theorem fixed_chart_factor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (p y : M)
    (hy : y ∈ (extChartAt I p).source) :
    ∃ c : TangentSpace I y →L[ℝ] E, Function.Bijective c ∧
      mvfderiv I f y =
        (fderivWithin ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p).target
          (extChartAt I p y)).comp c := by
  let e := extChartAt I p
  let a := e y
  let g := f ∘ e.symm
  let Q := NormedSpace.fromTangentSpace (𝕜 := ℝ) a
  let C : TangentSpace I y →L[ℝ] TangentSpace 𝓘(ℝ, E) a :=
    mfderiv I 𝓘(ℝ, E) e y
  have hleft : e.symm a = y := e.left_inv hy
  let R : TangentSpace 𝓘(ℝ, E) a →L[ℝ] TangentSpace I y :=
    mfderivWithin 𝓘(ℝ, E) I e.symm (range I) a
  have ha : a ∈ e.target := e.map_source hy
  have haR : a ∈ range I := ⟨(chartAt H p) y, rfl⟩
  have hR : UniqueDiffWithinAt ℝ (range I) a :=
    I.uniqueDiffOn.uniqueDiffWithinAt haR
  have hUM : UniqueMDiffWithinAt 𝓘(ℝ, E) (range I) a :=
    hR.uniqueMDiffWithinAt
  have hOuter : MDifferentiableWithinAt I 𝓘(ℝ, F) f univ y :=
    (hf.mdifferentiable (by simp) y).mdifferentiableWithinAt
  have hInv : MDifferentiableWithinAt 𝓘(ℝ, E) I e.symm (range I) a :=
    mdifferentiableWithinAt_extChartAt_symm (I := I) (x := p) ha
  have hChain : mvfderivWithin 𝓘(ℝ, E) g (range I) a =
      (mvfderivWithin I f univ y).comp R :=
    mvfderivWithin_comp_of_eq hOuter hInv
      (by intro x hx; exact mem_univ _) hUM hleft
  rw [mvfderivWithin_univ] at hChain
  have hNorm : mvfderivWithin 𝓘(ℝ, E) g (range I) a =
      (fderivWithin ℝ g (range I) a).comp Q.toContinuousLinearMap :=
    mvfderivWithin_eq_fderivWithin
  have hCoeff : (fderivWithin ℝ g (range I) a).comp Q.toContinuousLinearMap =
      (mvfderiv I f y).comp R := hNorm.symm.trans hChain
  have hSmooth : ContDiffOn ℝ ∞ g e.target := (fixed_target_regular I f hf p).2
  have hDiff : DifferentiableWithinAt ℝ g e.target a :=
    hSmooth.differentiableOn (by simp) a ha
  have htarget : e.target ∈ 𝓝[range I] a :=
    extChartAt_target_mem_nhdsWithin_of_mem (I := I) (x := p) ha
  have hLocal : fderivWithin ℝ g (range I) a = fderivWithin ℝ g e.target a :=
    fderivWithin_of_mem_nhdsWithin htarget hR hDiff
  rw [hLocal] at hCoeff
  have hRC : R.comp C = ContinuousLinearMap.id ℝ (TangentSpace I y) :=
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) (x := p) hy
  have hCR : C.comp R = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) a) :=
    mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := I) (x := p) hy
  have hCleft (v : TangentSpace I y) : R (C v) = v :=
    congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y => L v) hRC
  have hCright (v : TangentSpace 𝓘(ℝ, E) a) : C (R v) = v :=
    congrArg (fun L : TangentSpace 𝓘(ℝ, E) a →L[ℝ] TangentSpace 𝓘(ℝ, E) a => L v) hCR
  have hCbij : Function.Bijective C := by
    constructor
    · intro v w hvw
      exact (hCleft v).symm.trans ((congrArg R hvw).trans (hCleft w))
    · intro v
      exact ⟨R v, hCright v⟩
  refine ⟨Q.toContinuousLinearMap.comp C, Q.bijective.comp hCbij, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L : TangentSpace 𝓘(ℝ, E) a →L[ℝ] F => L (C v)) hCoeff
  change fderivWithin ℝ g e.target a (Q (C v)) = mvfderiv I f y (R (C v)) at hv
  rw [hCleft v] at hv
  exact hv.symm

private theorem isOpen_bijective_clm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    IsOpen {A : E →L[ℝ] F | Function.Bijective A} := by
  have heq : {A : E →L[ℝ] F | Function.Bijective A} =
      range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) := by
    ext A
    constructor
    · intro hA
      have hk : A.ker = ⊥ := by
        ext x
        change A x = 0 ↔ x = 0
        constructor
        · intro hx
          exact hA.1 (hx.trans A.map_zero.symm)
        · rintro rfl
          exact A.map_zero
      have hr : A.range = ⊤ := by
        ext z
        change (∃ x, A x = z) ↔ True
        exact ⟨fun _ => trivial, fun _ => hA.2 z⟩
      exact ⟨ContinuousLinearEquiv.ofBijective A hk hr,
        ContinuousLinearEquiv.coe_ofBijective A hk hr⟩
    · rintro ⟨e, rfl⟩
      exact e.bijective
  rw [heq]
  exact ContinuousLinearEquiv.isOpen

theorem isOpen_setOf_native_mfderiv_bijective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    IsOpen {p : M | Function.Bijective (mfderiv I 𝓘(ℝ, F) f p)} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let e := extChartAt I p
  let g := f ∘ e.symm
  let d : E → E →L[ℝ] F := fderivWithin ℝ g e.target
  obtain ⟨hUnique, hSmooth⟩ := fixed_target_regular I f hf p
  have hcont : ContinuousOn d e.target :=
    hSmooth.continuousOn_fderivWithin hUnique (by simp)
  have hcompcont : ContinuousOn (fun y => d (e y)) e.source :=
    hcont.comp' (continuousOn_extChartAt (I := I) p) (fun y hy => e.map_source hy)
  have hD_iff (y : M) (hy : y ∈ e.source) :
      Function.Bijective (mfderiv I 𝓘(ℝ, F) f y) ↔ Function.Bijective (d (e y)) := by
    obtain ⟨c, hc, hfactor⟩ := fixed_chart_factor I f hf p y hy
    have hfactor' : mvfderiv I f y = (d (e y)).comp c := hfactor
    let P := NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)
    constructor
    · intro hn
      have hB : Function.Bijective (mvfderiv I f y) := P.bijective.comp hn
      rw [hfactor'] at hB
      exact (bijective_comp_right_iff (d (e y)) c hc).1 hB
    · intro hd
      have hB : Function.Bijective (mvfderiv I f y) := by
        rw [hfactor']
        exact hd.comp hc
      constructor
      · intro v w hvw
        have hP : mvfderiv I f y v = mvfderiv I f y w := congrArg P hvw
        exact hB.1 hP
      · intro t
        obtain ⟨v, hv⟩ := hB.2 (P t)
        have hv' : P (mfderiv I 𝓘(ℝ, F) f y v) = P t := hv
        exact ⟨v, P.injective hv'⟩
  let V : Set M := e.source ∩ (fun y => d (e y)) ⁻¹'
    {A : E →L[ℝ] F | Function.Bijective A}
  have hVopen : IsOpen V :=
    hcompcont.isOpen_inter_preimage (isOpen_extChartAt_source (I := I) p)
      (isOpen_bijective_clm (E := E) (F := F))
  have hpsource : p ∈ e.source := mem_extChartAt_source p
  have hpV : p ∈ V := ⟨hpsource, (hD_iff p hpsource).1 hp⟩
  refine Filter.mem_of_superset (hVopen.mem_nhds hpV) ?_
  intro y hy
  exact (hD_iff y hy.1).2 hy.2

end KnotHolonomy.ProofExecution20261021.Task0304NativeDerivativeBijectivityOpen
