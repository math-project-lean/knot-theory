import KnotHolonomy.ProofExecution20261113.OriginalTwoOrderedScalarRowsGiveOneLocalRelativePotential
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.OriginalUnbranchedAxisChartsGlueComplexColumnIncrements
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 3000000
set_option maxHeartbeats 230000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Bundle Matrix InnerProductSpace BigOperators

open KnotHolonomy.ProofExecution20261113.OriginalTwoOuterColumnsShareTheActualDeterminantFrame
open KnotHolonomy.ProofExecution20261113.OriginalTheSignedAxesSupplyTheSameColumnCurvature
open KnotHolonomy.ProofExecution20261113.OriginalTwoOrderedScalarRowsGiveOneLocalRelativePotential

open private same_eigenline ColumnFrame.smoothScale ColumnFrame.smooth_iff from
  KnotHolonomy.ProofExecution20261113.OriginalTwoOuterColumnsShareTheActualDeterminantFrame
open private connection_const from
  KnotHolonomy.ProofExecution20261113.OriginalTheSignedAxesSupplyTheSameColumnCurvature
open private locally_constant_at_zero_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalTwoOrderedScalarRowsGiveOneLocalRelativePotential
open private originalFiberSmooth from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

namespace KnotHolonomy.ProofExecution20261113.OriginalOneGlobalUnitColumnHasTheCommonParallelForm

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

variable {E : FramedSU2Bundle.{u} d G}

private def ColumnGerm (A : Connection E) (n : Axis E) (r : Coefficient G)
    (u : SectionOf E) (p : ASDGeometry.Complement G) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ∃ t : SectionOf E, Smooth t ∧
    ∀ᶠ q in 𝓝 p, t q = u q ∧ t q ≠ 0 ∧ axisMap n q (t q) = Complex.I • t q ∧
      ∀ v : Direction G q, A.val.val t q v = r q v • t q

abbrev Imaginary (r : Coefficient G) := ∀ q v, starRingEnd ℂ (r q v) + r q v = 0

private theorem parallel_imaginary (B : Connection E) (r : Coefficient G) (e : SectionOf E)
    (hs : Smooth e) (hn : ∀ q, ‖e q‖ = 1) (hp : parallelWith B r e) : Imaginary r := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have he : (fun q => E.Hermitian q (e q) (e q)) = fun _ => (1 : ℂ) := by
    funext q
    change ⟪e q,e q⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K,hn,RCLike.ofReal_one,one_pow]
  intro q v
  have h := B.property.2.1 e e hs hs q v
  rw [he,mvfderiv_const,zero_apply,hp q v] at h
  change 0 = ⟪r q v • e q,e q⟫_ℂ + ⟪e q,r q v • e q⟫_ℂ at h
  rw [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,
    hn,RCLike.ofReal_one,one_pow,mul_one,mul_one] at h
  exact h.symm

private theorem germ_point {A : Connection E} {n : Axis E} {r : Coefficient G}
    {u : SectionOf E} {p : ASDGeometry.Complement G} (h : ColumnGerm A n r u p) :
    u p ≠ 0 ∧ axisMap n p (u p) = Complex.I • u p := by
  obtain ⟨t,_,he⟩ := h
  obtain ⟨h₀,h₁,h₂,_⟩ := he.self_of_nhds
  rw [← h₀]
  exact ⟨h₁,h₂⟩

private theorem smooth_inner (C : ColumnFrame E) (s t : SectionOf E) (hs : Smooth s) (ht : Smooth t) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => ⟪s q,t q⟫_ℂ) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have h : ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞
      (fun q => ⟪C.read q (s q),C.read q (t q)⟫_ℂ) :=
    (contDiff_inner (𝕜 := ℂ) (E := SU2Model) (n := ∞)).contMDiff.comp
      (((ColumnFrame.smooth_iff C s).mp hs).prodMk_space ((ColumnFrame.smooth_iff C t).mp ht))
  simpa only [LinearIsometryEquiv.inner_map_map] using h

private theorem germ_inner_constant (C : ColumnFrame E) (A : Connection E)
    (n : Axis E) (r : Coefficient G) (hr : Imaginary r) (u v : SectionOf E)
    (p : ASDGeometry.Complement G) (hu : ColumnGerm A n r u p) (hv : ColumnGerm A n r v p) :
    ∀ᶠ q in 𝓝 p, ⟪u q,v q⟫_ℂ = ⟪u p,v p⟫_ℂ := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨s,hs,he⟩ := hu
  obtain ⟨t,ht,hf⟩ := hv
  have h := smooth_inner C s t hs ht
  have hconst : ∀ᶠ q in 𝓝 p, ⟪s q,t q⟫_ℂ = ⟪s p,t p⟫_ℂ := by
    apply locally_constant_at_zero_derivative (fun q => ⟪s q,t q⟫_ℂ) p
    filter_upwards [he,hf] with q hsq htq
    refine ⟨h q,?_⟩
    intro w
    have hD := A.property.2.1 s t hs ht q w
    rw [hsq.2.2.2 w,htq.2.2.2 w] at hD
    refine hD.trans ?_
    change ⟪r q w • s q,t q⟫_ℂ + ⟪s q,r q w • t q⟫_ℂ = 0
    rw [inner_smul_left,inner_smul_right,← add_mul,hr q w,zero_mul]
  filter_upwards [he,hf,hconst] with q hsq htq hq
  rwa [hsq.1,htq.1,he.self_of_nhds.1,hf.self_of_nhds.1] at hq

private theorem ratio_constant (C : ColumnFrame E) (A : Connection E)
    (n : Axis E) (r : Coefficient G) (hr : Imaginary r) (hn : NoncentralAxis n)
    (u v : SectionOf E) (p : ASDGeometry.Complement G)
    (h : ∀ᶠ q in 𝓝 p, ColumnGerm A n r u q ∧ ColumnGerm A n r v q) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ q in 𝓝 p, c • v q = u q := by
  have hp := h.self_of_nhds
  have hcp := germ_point hp.1
  have hdp := germ_point hp.2
  obtain ⟨c,hc⟩ := same_eigenline _ (hn p).1 (hn p).2 _ _ hdp.2 hcp.2 hdp.1
  have hc0 : c ≠ 0 := fun h0 => hcp.1 (hc.symm.trans (by rw [h0,zero_smul]))
  refine ⟨c,hc0,?_⟩
  filter_upwards [h,germ_inner_constant C A n r hr v v p hp.2 hp.2,
    germ_inner_constant C A n r hr v u p hp.2 hp.1] with q hq h1 h2
  have hcq := germ_point hq.1
  have hdq := germ_point hq.2
  obtain ⟨d,hd⟩ := same_eigenline _ (hn q).1 (hn q).2 _ _ hdq.2 hcq.2 hdq.1
  rw [← hd,← hc,inner_smul_right,inner_smul_right,h1] at h2
  have hne : ⟪v p,v p⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hdp.1
  have hdc : d = c := mul_right_cancel₀ hne h2
  exact hdc ▸ hd

private theorem rescale_germ (C : ColumnFrame E) (A : Connection E)
    (n : Axis E) (r : Coefficient G) (s u : SectionOf E)
    (p : ASDGeometry.Complement G) (hs : ColumnGerm A n r s p)
    (c : ℂ) (hc : c ≠ 0) (hu : ∀ᶠ q in 𝓝 p, u q = c • s q) :
    ColumnGerm A n r u p := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨t,ht,hg⟩ := hs
  refine ⟨fun q => c • t q, ColumnFrame.smoothScale C (fun _ => c) t contMDiff_const ht, ?_⟩
  filter_upwards [hu,hg] with q hq h
  refine ⟨by rw [hq,h.1],smul_ne_zero hc h.2.1,?_,?_⟩
  · rw [map_smul,h.2.2.1,smul_comm]
  · intro v
    rw [connection_const A c t ht,h.2.2.2 v,smul_comm]

private def weight (b : Additive (Units ℂ)) : ℂ := b.toMul.val

private theorem weight_ne (b : Additive (Units ℂ)) : weight b ≠ 0 :=
  b.toMul.ne_zero

private theorem weight_add (b c : Additive (Units ℂ)) :
    weight (b+c) = weight b * weight c := rfl

private theorem weight_injective : Injective weight := by
  intro b c h
  have he : b.toMul = c.toMul := Units.ext h
  exact congrArg Additive.ofMul he

private theorem glue_nonzero_columns :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    ∀ (_C : ColumnFrame E) (A : Connection E) (n : Axis E) (r : Coefficient G),
      NoncentralAxis n → Imaginary r →
    (∀ x : Completion.Ambient disk, ∃ (V : Set (Completion.Ambient disk)) (u : SectionOf E),
      IsOpen V ∧ x ∈ V ∧ ∀ q : P, q.val ∈ V → ColumnGerm A n r u q) →
    ∃ u : SectionOf E, ∀ q : P, ColumnGerm A n r u q := by
  classical
  intro K disk ν omega S G P E C A n r hn hr hcover
  choose O u ho hx hu using hcover
  let t : SectionOf E := fun q => u q.val q
  have ht (q : P) : t q ≠ 0 ∧ axisMap n q (t q) = Complex.I • t q :=
    germ_point (u := u q.val) (hu q.val q (hx q.val))
  have hex (i : Completion.Ambient disk) (q : P) :
      ∃ a : Additive (Units ℂ), q.val ∈ O i → weight a • t q = u i q := by
    by_cases hq : q.val ∈ O i
    · have hp := germ_point (hu i q hq)
      obtain ⟨z,hz⟩ := same_eigenline _ (hn q).1 (hn q).2 _ _ (ht q).2 hp.2 (ht q).1
      have hz0 : z ≠ 0 := by
        intro h0
        exact hp.1 (hz.symm.trans (by rw [h0,zero_smul]))
      exact ⟨Additive.ofMul (Units.mk0 z hz0),fun _ => hz⟩
    · exact ⟨0, fun h => (hq h).elim⟩
  choose p hp using hex
  have hdiff (i j : Completion.Ambient disk) (x : P) (hi : x.val ∈ O i) (hj : x.val ∈ O j) :
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x := by
    have hO : ∀ᶠ y in 𝓝 x, y.val ∈ O i ∧ y.val ∈ O j :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (((ho i).inter (ho j)).mem_nhds ⟨hi,hj⟩)
    obtain ⟨c,hc,he⟩ := ratio_constant C A n r hr hn (u i) (u j) x
      (hO.mono fun q h => ⟨hu i q h.1,hu j q h.2⟩)
    let b := Additive.ofMul (Units.mk0 c hc)
    have hb : ∀ᶠ y in 𝓝 x, p i y - p j y = b := by
      filter_upwards [hO,he] with q h hq
      apply sub_eq_iff_eq_add.mpr
      apply weight_injective
      apply smul_left_injective ℂ (ht q).1
      change weight (p i q) • t q = weight (b+p j q) • t q
      rw [weight_add,mul_smul,hp i q h.1,hp j q h.2]
      exact hq.symm
    exact hb.mono fun _ hy => hy.trans hb.self_of_nhds.symm
  obtain ⟨F,hF⟩ :=
    OriginalUnbranchedAxisChartsGlueComplexColumnIncrements.the_actual_complement_uses_the_unbranched_axis_chart_basis
      S O p ho (fun x => ⟨x,hx x⟩) hdiff
  refine ⟨fun q => weight (F q) • t q,?_⟩
  intro x
  obtain ⟨b,hb⟩ := hF x.val x (hx x.val)
  refine rescale_germ C A n r (u x.val) _ x (hu x.val x (hx x.val)) (weight b) (weight_ne b) ?_
  filter_upwards [hb,continuous_subtype_val.continuousAt.preimage_mem_nhds
    ((ho x.val).mem_nhds (hx x.val))] with q hq hO
  rw [hq,weight_add,mul_comm,mul_smul,hp x.val q hO]

private theorem global_from_germs (A : Connection E) (n : Axis E) (r : Coefficient G)
    (u : SectionOf E) (h : ∀ q, ColumnGerm A n r u q) :
    Smooth u ∧ parallelWith A r u := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := originalFiberSmooth E
  have hs : Smooth u := by
    intro q
    obtain ⟨t,ht,he⟩ := h q
    apply (ht q).congr_of_eventuallyEq
    exact he.mono fun x hx => congrArg
      (fun v : E.Fiber x => (⟨x,v⟩ : TotalSpace SU2Model E.Fiber)) hx.1.symm
  refine ⟨hs,?_⟩
  intro q v
  obtain ⟨t,ht,he⟩ := h q
  have hu : ∀ᶠ x in 𝓝 q, u x = t x := he.mono fun _ hq => hq.1.symm
  have hD := A.val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hs q).mdifferentiableAt (by simp)) ((ht q).mdifferentiableAt (by simp))
    (Filter.univ_mem : (Set.univ : Set (ASDGeometry.Complement G)) ∈ 𝓝 q) hu
  exact (DFunLike.congr_fun hD v).trans ((he.self_of_nhds.2.2.2 v).trans
    (congrArg (fun z : E.Fiber q => r q v • z) he.self_of_nhds.1))

private theorem unit_from_germs (C : ColumnFrame E) (A : Connection E)
    (n : Axis E) (r : Coefficient G) (hr : Imaginary r)
    (u : SectionOf E) (h : ∀ q, ColumnGerm A n r u q) :
    ∃ v : SectionOf E, Smooth v ∧ (∀ q, ‖v q‖ = 1) ∧ parallelWith A r v := by
  let v : SectionOf E := fun q => (‖u q‖ : ℂ)⁻¹ • u q
  have hp (q : ASDGeometry.Complement G) := norm_pos_iff.mpr (germ_point (h q)).1
  have hg (p : ASDGeometry.Complement G) : ColumnGerm A n r v p := by
    have hp₀ : (‖u p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp p).ne'
    refine rescale_germ C A n r u v p (h p) (‖u p‖ : ℂ)⁻¹ (inv_ne_zero hp₀) ?_
    filter_upwards [germ_inner_constant C A n r hr u u p (h p) (h p)] with q hq
    have he : ‖u q‖ = ‖u p‖ := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ) (u p),hq]
    dsimp [v]
    rw [he]
  obtain ⟨hv,hd⟩ := global_from_germs A n r v hg
  refine ⟨v,hv,?_,hd⟩
  intro q
  dsimp [v]
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp q),
    inv_mul_cancel₀ (hp q).ne']

theorem a_global_column_uses_the_common_parallel_form :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    ∀ (C : ColumnFrame E) (A B : Connection E) (n : Axis E) (r : Coefficient G),
      NoncentralAxis n →
      parallelWith B r (C.basisSection 0) →
      Smooth (E := E) (C.basisSection 0) →
      (∀ q : P, ‖C.basisSection 0 q‖ = 1) →
    (∀ x : Completion.Ambient disk, ∃ (V : Set (Completion.Ambient disk)) (u : SectionOf E),
      IsOpen V ∧ x ∈ V ∧ ∀ q : P, q.val ∈ V →
        letI := G.ambientCharts
        letI := G.ambientManifold
        ∃ t : SectionOf E, Smooth t ∧
          ∀ᶠ z in 𝓝 q, t z = u z ∧ t z ≠ 0 ∧ axisMap n z (t z) = Complex.I • t z ∧
            ∀ v : Direction G z, A.val.val t z v = r z v • t z) →
    ∃ v : SectionOf E, Smooth v ∧ (∀ q, ‖v q‖ = 1) ∧ parallelWith A r v := by
  intro K disk ν omega S G P E C A B n r hn hb hs h₁ hcover
  have hr : Imaginary r := parallel_imaginary B r _ hs h₁ hb
  obtain ⟨u,hu⟩ := glue_nonzero_columns S C A n r hn hr hcover
  exact unit_from_germs C A n r hr u hu

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    ∀ (C : ColumnFrame E) (A B : Connection E) (n : Axis E) (r : Coefficient G),
      NoncentralAxis n →
      parallelWith B r (C.basisSection 0) →
      Smooth (E := E) (C.basisSection 0) →
      (∀ q : P, ‖C.basisSection 0 q‖ = 1) →
    (∀ x : Completion.Ambient disk, ∃ (V : Set (Completion.Ambient disk)) (u : SectionOf E),
      IsOpen V ∧ x ∈ V ∧ ∀ q : P, q.val ∈ V →
        letI := G.ambientCharts
        letI := G.ambientManifold
        ∃ t : SectionOf E, Smooth t ∧
          ∀ᶠ z in 𝓝 q, t z = u z ∧ t z ≠ 0 ∧ axisMap n z (t z) = Complex.I • t z ∧
            ∀ v : Direction G z, A.val.val t z v = r z v • t z) →
    ∃ v : SectionOf E, Smooth v ∧ (∀ q, ‖v q‖ = 1) ∧ parallelWith A r v := a_global_column_uses_the_common_parallel_form.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneGlobalUnitColumnHasTheCommonParallelForm
