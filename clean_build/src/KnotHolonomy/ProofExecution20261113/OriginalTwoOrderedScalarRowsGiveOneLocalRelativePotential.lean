import KnotHolonomy.ProofExecution20261113.OriginalTheSignedAxesSupplyTheSameColumnCurvature
import KnotHolonomy.ProofExecution20261113.OriginalOneClosedChartRepresentativeAndTheActualAxisLiftsProduceThePhysicalPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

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
open KnotHolonomy.Dots.Development.FlatCorrespondence

open KnotHolonomy.ProofExecution20261113.OriginalTheSignedAxesSupplyTheSameColumnCurvature
open private globalize_section_germ from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoOrderedScalarRowsGiveOneLocalRelativePotential

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
private theorem complex_ball_primitive
    (b : Model 4) (W : Set (Model 4)) (a : Model 4 → Model 4 →L[ℝ] ℂ)
    (ho : IsOpen W) (hb : b ∈ W) (ha : ContDiffOn ℝ ∞ a W)
    (hs : ∀ x ∈ W, ∀ v w, fderiv ℝ a x v w = fderiv ℝ a x w v) :
    ∃ (B : Set (Model 4)) (f : Model 4 → ℂ),
      IsOpen B ∧ b ∈ B ∧ B ⊆ W ∧
      ∀ x ∈ B, ContDiffAt ℝ ∞ f x ∧ HasFDerivAt f (a x) x := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho b hb
  let B := Metric.ball b r
  have hB : IsOpen B := Metric.isOpen_ball
  have hbB : b ∈ B := Metric.mem_ball_self hr
  have hconv : Convex ℝ B := convex_ball b r
  have haB : ContDiffOn ℝ ∞ a B := ha.mono hsub
  have hsB : ∀ x ∈ B, ∀ v w, fderiv ℝ a x v w = fderiv ℝ a x w v :=
    fun x hx => hs x (hsub hx)
  refine ⟨B, segmentPrimitive a b, hB, hbB, hsub, ?_⟩
  intro x hx
  have hsm := segmentPrimitive_contDiffOn hconv hB a haB hsB hbB
  exact ⟨(hsm x hx).contDiffAt (hB.mem_nhds hx),
    segmentPrimitive_hasFDerivAt hconv hB a (haB.differentiableOn (by simp)) hsB hbB hx⟩

private theorem complex_chart_primitive.{u}
    {X : Type u} [TopologicalSpace X] [ChartedSpace (Model 4) X]
    [IsManifold (𝓡 4) ∞ X] (α : ∀ q : X, TangentSpace (𝓡 4) q →L[ℝ] ℂ)
    (q : X) (W : Set (Model 4)) (a : Model 4 → Model 4 →L[ℝ] ℂ)
    (ho : IsOpen W) (hq : extChartAt (𝓡 4) q q ∈ W)
    (ht : W ⊆ (extChartAt (𝓡 4) q).target)
    (ha : ContDiffOn ℝ ∞ a W)
    (hs : ∀ x ∈ W, ∀ v w, fderiv ℝ a x v w = fderiv ℝ a x w v)
    (hread : ∀ z ∈ W, ∀ v : Model 4, a z v = α ((extChartAt (𝓡 4) q).symm z)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) q).symm z v)) :
    ∃ (V : Set X) (g : X → ℂ), IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ g x ∧ mfderiv (𝓡 4) 𝓘(ℝ,ℂ) g x = α x := by
  let c := extChartAt (𝓡 4) q
  obtain ⟨B, f, hB, hb, hsub, hf⟩ := complex_ball_primitive (c q) W a ho hq ha hs
  have hV : IsOpen (c.source ∩ c ⁻¹' B) :=
    (continuousOn_extChartAt (I := 𝓡 4) q).isOpen_inter_preimage
      (isOpen_extChartAt_source q) hB
  refine ⟨c.source ∩ c ⁻¹' B, f ∘ c, hV, ⟨mem_extChartAt_source q, hb⟩, ?_⟩
  rintro x ⟨hx, hcx⟩
  obtain ⟨hfsm, hfd⟩ := hf (c x) hcx
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ c x :=
    contMDiffAt_extChartAt' (I := 𝓡 4) (x := q) (by
      rw [← extChartAt_source (I := 𝓡 4) q]
      exact hx)
  have hfm : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ,ℂ) ∞ f (c x) := hfsm.contMDiffAt
  refine ⟨hfm.comp x hc, ?_⟩
  have hxW : c x ∈ W := hsub hcx
  have hrange : Set.range (𝓡 4) ∈ 𝓝 (c x) :=
    Filter.mem_of_superset (extChartAt_target_mem_nhds' (I := 𝓡 4) (x := q) (ht hxW))
      (extChartAt_target_subset_range q)
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 4) (x := q) hx
  rw [mfderivWithin_of_mem_nhds hrange] at hinv
  apply ContinuousLinearMap.ext
  intro v
  have hchain := mfderiv_comp_apply x (hfm.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv, hfd.fderiv] at hchain
  refine hchain.trans ((hread (c x) hxW (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) c x v)).trans ?_)
  have hv := DFunLike.congr_fun hinv v
  change mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm (c x)
    (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) c x v) = v at hv
  exact (congrArg (α (c.symm (c x))) hv).trans
    (congrArg (fun y : X => α y v) (c.left_inv hx))


/-- Differentiate the product identity z=h·(u+r) only where h≠0. -/
private theorem quotient_derivative.{u} {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h z r : V → ℂ) (x : V) (hh : ContDiffAt ℝ ∞ h x)
    (hz : ContDiffAt ℝ ∞ z x) (hr : ContDiffAt ℝ ∞ r x) (hn : h x ≠ 0)
    (f : V → ℂ) (he : f =ᶠ[𝓝 x] fun y => (h y)⁻¹ * z y - r y) :
    ContDiffAt ℝ ∞ f x ∧
      ∀ v, h x ^ 2 * (fderiv ℝ f x v + fderiv ℝ r x v) =
        h x * fderiv ℝ z x v - fderiv ℝ h x v * z x := by
  have hf := (((hh.inv hn).mul hz).sub hr).congr_of_eventuallyEq he
  refine ⟨hf,?_⟩
  have heq : (fun y => h y * (f y + r y)) =ᶠ[𝓝 x] z := by
    filter_upwards [he,hh.continuousAt.eventually_ne hn] with y he' hn'
    rw [he',sub_add_cancel,← mul_assoc,mul_inv_cancel₀ hn',one_mul]
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  have hf' := hf.differentiableAt (by simp)
  have hr' := hr.differentiableAt (by simp)
  have hsum : DifferentiableAt ℝ (fun y => f y + r y) x := hf'.add hr'
  rw [fderiv_fun_mul (hh.differentiableAt (by simp)) hsum,
    fderiv_fun_add hf' hr'] at hd
  intro v
  have hp := DFunLike.congr_fun hd v
  change h x * (fderiv ℝ f x v + fderiv ℝ r x v) +
      (f x + r x) * fderiv ℝ h x v = fderiv ℝ z x v at hp
  have hq : h x * (f x + r x) = z x := heq.self_of_nhds
  rw [← hp,← hq]
  ring

private theorem cancel_two_ordered_rows (h z₁ z₂ dh₁ dh₂ dz₁₂ dz₂₁ dr₁₂ dr₂₁ df₁₂ df₂₁ : ℂ)
    (hh : h ≠ 0)
    (h₁ : h ^ 2 * (df₁₂ + dr₁₂) = h * dz₁₂ - dh₁ * z₂)
    (h₂ : h ^ 2 * (df₂₁ + dr₂₁) = h * dz₂₁ - dh₂ * z₁)
    (hc : h * (h * (dr₁₂ - dr₂₁)) =
      h * (dz₁₂ - dz₂₁) - dh₁ * z₂ + dh₂ * z₁) :
    df₁₂ = df₂₁ := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hh)
  linear_combination h₁ - h₂ - hc

def relative (h : ASDGeometry.Complement G → ℂ) (z r : Coefficient G) : Coefficient G :=
  fun q => (h q)⁻¹ • z q - r q

abbrev exactNear (a : Coefficient G) (p : ASDGeometry.Complement G) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ∃ (W : Set (ASDGeometry.Complement G)) (f : ASDGeometry.Complement G → ℂ),
    IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f q ∧
      mfderiv (𝓡 4) 𝓘(ℝ,ℂ) f q = a q

abbrev numeratorClosed (h : ASDGeometry.Complement G → ℂ) (z r : Coefficient G) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ∀ X Y : OriginalTheSignedAxesSupplyTheSameColumnCurvature.Field G, Test X → Test Y → ∀ q,
    h q * (h q * curlRead r X Y q) = h q * curlRead z X Y q -
      mvfderiv (𝓡 4) h q (X q) * z q (Y q) +
      mvfderiv (𝓡 4) h q (Y q) * z q (X q)

private theorem scalar_near_chart.{u} {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] (p : P) (y : Model 4) (f : P → ℂ) :
    let c := extChartAt (𝓡 4) p
    y ∈ c.target → ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f (c.symm y) →
    ContDiffAt ℝ ∞ (f ∘ c.symm) y ∧ ∀ v : Model 4,
      fderiv ℝ (f ∘ c.symm) y v = mvfderiv (𝓡 4) f (c.symm y)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) c.symm y v) := by
  intro c hy hf
  have hd : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm y :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) p).mem_nhds hy)
  refine ⟨contMDiffAt_iff_contDiffAt.mp (hf.comp y hd),?_⟩
  intro v
  have e := mvfderiv_comp_apply y (hf.mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv] at e
  exact e

private theorem locally_constant_at_zero_derivative.{u} {P : Type u} [TopologicalSpace P]
    [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    (f : P → ℂ) (p : P)
    (hf : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f q ∧
      ∀ v, mvfderiv (𝓡 4) f q v = 0) : ∀ᶠ q in 𝓝 p, f q = f p := by
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp hf
  let c := extChartAt (𝓡 4) p
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) p).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target p) ho
  have hcp : c p ∈ W := ⟨mem_extChartAt_target p,by
    change c.symm (c p) ∈ U
    rwa [c.left_inv (mem_extChartAt_source p)]⟩
  have hd : DifferentiableOn ℝ (f ∘ c.symm) W :=
    fun y hy => ((scalar_near_chart p y f hy.1 (hU hy.2).1).1.differentiableAt
      (by simp)).differentiableWithinAt
  have hz (y : Model 4) (hy : y ∈ W) : fderiv ℝ (f ∘ c.symm) y = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact ((scalar_near_chart p y f hy.1 (hU hy.2).1).2 v).trans ((hU hy.2).2 _)
  have hopen := hW.isOpen_inter_preimage_of_fderiv_eq_zero hd (fun {_} hy => hz _ hy) ({f p} : Set ℂ)
  have hpm : c p ∈ W ∩ (f ∘ c.symm) ⁻¹' ({f p} : Set ℂ) := ⟨hcp,by
    change f (c.symm (c p)) = f p
    rw [c.left_inv (mem_extChartAt_source p)]⟩
  have hct : ContinuousAt c p :=
    (continuousOn_extChartAt (I := 𝓡 4) p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
  filter_upwards [hct.preimage_mem_nhds (hopen.mem_nhds hpm),
    (isOpen_extChartAt_source (I := 𝓡 4) p).mem_nhds (mem_extChartAt_source p)] with q hq hs
  have he : f (c.symm (c q)) = f p := hq.2
  rwa [c.left_inv hs] at he

private theorem coordinate_test (p : ASDGeometry.Complement G) (y b : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let c := extChartAt (𝓡 4) p
    y ∈ c.target →
    ∃ X : OriginalTheSignedAxesSupplyTheSameColumnCurvature.Field G, Test X ∧
      (∀ᶠ q in 𝓝 (c.symm y), X q = nativeChartCoordinateField (𝓡 4) p b q) ∧
      (∀ᶠ w in 𝓝 y, X (c.symm w) =
        mfderiv 𝓘(ℝ,Model 4) (𝓡 4) c.symm w b) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  intro c hy
  let P := ASDGeometry.Complement G
  let Y := nativeChartCoordinateField (𝓡 4) p b
  have hs : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) P)) c.source := by
    intro q hq
    have hv : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4).tangent ∞
        (fun x : Model 4 => (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm b⟩ :
          TangentBundle 𝓘(ℝ,Model 4) (Model 4))) (c q) :=
      contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
    exact (hv.mpullback_vectorField_preimage
      (contMDiffAt_extChartAt' (I := 𝓡 4) (x := p) (n := ∞) (by
        rw [← extChartAt_source (I := 𝓡 4) p]
        exact hq))
      (isInvertible_mfderiv_extChartAt hq) (by simp)).contMDiffWithinAt
  obtain ⟨X,hX,hg⟩ := globalize_section_germ (F := Model 4)
    (E := TangentSpace (𝓡 4) (M := P)) c.source (isOpen_extChartAt_source p)
    Y hs (c.symm y) (c.map_target hy)
  refine ⟨X,hX,hg,?_⟩
  have ht := (isOpen_extChartAt_target (I := 𝓡 4) p).mem_nhds hy
  have hc : ContinuousAt c.symm y :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) p).continuousOn.continuousAt ht
  filter_upwards [ht,hc.eventually hg] with w hw he
  exact he.trans (nativeChartCoordinateField_inverseChart (𝓡 4) p b hw)

private theorem chart_quantity (h : ASDGeometry.Complement G → ℂ)
    (z r : Coefficient G) (p : ASDGeometry.Complement G) (y b : Model 4)
    (Y : OriginalTheSignedAxesSupplyTheSameColumnCurvature.Field G) (hY : Test Y) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let c := extChartAt (𝓡 4) p
    let u := c.symm
    let J := fun t => mfderiv 𝓘(ℝ,Model 4) (𝓡 4) u t
    let a := fun t => (relative h z r (u t)).comp (J t)
    y ∈ c.target → h (u y) ≠ 0 →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ h → SmoothForm z → SmoothForm r →
    (∀ᶠ t in 𝓝 y, Y (u t) = J t b) →
    ContDiffAt ℝ ∞ (fun t => a t b) y ∧ ∀ v : Model 4,
      h (u y)^2 * (fderiv ℝ (fun t => a t b) y v +
        mvfderiv (𝓡 4) (fun q => r q (Y q)) (u y) (J y v)) =
      h (u y) * mvfderiv (𝓡 4) (fun q => z q (Y q)) (u y) (J y v) -
        mvfderiv (𝓡 4) h (u y) (J y v) * z (u y) (Y (u y)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro c u J a hy hn hh hz hr he
  obtain ⟨fh,dh⟩ := scalar_near_chart p y h hy (hh _)
  obtain ⟨fz,dz⟩ := scalar_near_chart p y (fun q => z q (Y q)) hy (hz Y hY _)
  obtain ⟨fr,dr⟩ := scalar_near_chart p y (fun q => r q (Y q)) hy (hr Y hY _)
  have heq : (fun t => a t b) =ᶠ[𝓝 y] fun t =>
      (h (u t))⁻¹ * z (u t) (Y (u t)) - r (u t) (Y (u t)) := by
    filter_upwards [he] with t ht
    exact congrArg (relative h z r (u t)) ht.symm
  obtain ⟨fa,da⟩ := quotient_derivative (h ∘ u)
    ((fun q => z q (Y q)) ∘ u) ((fun q => r q (Y q)) ∘ u) y fh fz fr hn
    (fun t => a t b) heq
  refine ⟨fa,?_⟩
  intro v
  have hd := da v
  rw [dh v,dz v,dr v] at hd
  exact hd

theorem relative_potential :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (h : ASDGeometry.Complement G → ℂ) (z r : Coefficient G),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ h → SmoothForm z → SmoothForm r →
    (∀ X Y : OriginalTheSignedAxesSupplyTheSameColumnCurvature.Field G, Test X → Test Y → ∀ q,
      h q * (h q * curlRead r X Y q) = h q * curlRead z X Y q -
        mvfderiv (𝓡 4) h q (X q) * z q (Y q) +
        mvfderiv (𝓡 4) h q (Y q) * z q (X q)) →
    ∀ p, h p ≠ 0 →
    ∃ (W : Set (ASDGeometry.Complement G)) (f : ASDGeometry.Complement G → ℂ),
      IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f q ∧
        mfderiv (𝓡 4) 𝓘(ℝ,ℂ) f q = (h q)⁻¹ • z q - r q := by
  intro K d G h z r
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hh hz hr hc p hp
  let c := extChartAt (𝓡 4) p
  let u := c.symm
  let J := fun t => mfderiv 𝓘(ℝ,Model 4) (𝓡 4) u t
  let a : Model 4 → Model 4 →L[ℝ] ℂ := fun t => (relative h z r (u t)).comp (J t)
  let W := c.target ∩ u ⁻¹' {q | h q ≠ 0}
  have hW : IsOpen W :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) p).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target p) (isOpen_ne_fun hh.continuous continuous_const)
  have hw : c p ∈ W := ⟨mem_extChartAt_target p,by
    change h (c.symm (c p)) ≠ 0
    rwa [c.left_inv (mem_extChartAt_source p)]⟩
  have ha : ContDiffOn ℝ ∞ a W := by
    apply contDiffOn_clm_apply.mpr
    intro b y hy
    obtain ⟨Y,hY,_,he⟩ := coordinate_test p y b hy.1
    exact (chart_quantity h z r p y b Y hY hy.1 hy.2 hh hz hr he).1.contDiffWithinAt
  have hs (y : Model 4) (hy : y ∈ W) (v w : Model 4) :
      fderiv ℝ a y v w = fderiv ℝ a y w v := by
    obtain ⟨X,hX,gX,eX⟩ := coordinate_test p y v hy.1
    obtain ⟨Y,hY,gY,eY⟩ := coordinate_test p y w hy.1
    have hb : _root_.VectorField.mlieBracket (𝓡 4) X Y (u y) = 0 :=
      (Filter.EventuallyEq.mlieBracket_vectorField_eq (I := 𝓡 4)
        (V₁ := X) (W₁ := Y) (V := nativeChartCoordinateField (𝓡 4) p v)
        (W := nativeChartCoordinateField (𝓡 4) p w) (x := u y) gX gY).trans
        (nativeChartCoordinateField_mlieBracket (𝓡 4) p v w (c.map_target hy.1))
    have he := hc X Y hX hY (u y)
    unfold curlRead at he
    rw [hb,map_zero,map_zero,sub_zero,sub_zero] at he
    have h₁ := (chart_quantity h z r p y w Y hY hy.1 hy.2 hh hz hr eY).2 v
    have h₂ := (chart_quantity h z r p y v X hX hy.1 hy.2 hh hz hr eX).2 w
    have ex : X (u y) = J y v := eX.self_of_nhds
    have ey : Y (u y) = J y w := eY.self_of_nhds
    rw [← ex] at h₁
    rw [← ey] at h₂
    have heq := cancel_two_ordered_rows _ _ _ _ _ _ _ _ _ _ _ hy.2 h₁ h₂ he
    have hd := ((ha y hy).contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
    have hf (b t : Model 4) : fderiv ℝ (fun s => a s b) y t = fderiv ℝ a y t b := by
      rw [fderiv_clm_apply hd (differentiableAt_const b)]
      simp
    exact (hf w v).symm.trans (heq.trans (hf v w))
  exact complex_chart_primitive (relative h z r) p W a hW hw (fun _ hx => hx.1) ha hs
    (fun _ _ _ => rfl)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (h : ASDGeometry.Complement G → ℂ) (z r : Coefficient G),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ h → SmoothForm z → SmoothForm r →
    (∀ X Y : OriginalTheSignedAxesSupplyTheSameColumnCurvature.Field G, Test X → Test Y → ∀ q,
      h q * (h q * curlRead r X Y q) = h q * curlRead z X Y q -
        mvfderiv (𝓡 4) h q (X q) * z q (Y q) +
        mvfderiv (𝓡 4) h q (Y q) * z q (X q)) →
    ∀ p, h p ≠ 0 →
    ∃ (W : Set (ASDGeometry.Complement G)) (f : ASDGeometry.Complement G → ℂ),
      IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f q ∧
        mfderiv (𝓡 4) 𝓘(ℝ,ℂ) f q = (h q)⁻¹ • z q - r q := relative_potential

end KnotHolonomy.ProofExecution20261113.OriginalTwoOrderedScalarRowsGiveOneLocalRelativePotential
