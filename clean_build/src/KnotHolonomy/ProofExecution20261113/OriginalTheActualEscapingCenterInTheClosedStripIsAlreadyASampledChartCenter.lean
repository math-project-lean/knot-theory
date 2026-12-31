import KnotHolonomy.ProofExecution20261113.OriginalASDComplementOrientationFixesItsActualAmbientOrientation
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000
set_option linter.style.haveILetI false

open Set Filter Function Bundle Manifold
open scoped _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm

open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

open private actual_surface_complement_dense from
  KnotHolonomy.ProofExecution20261113.OriginalASDComplementOrientationFixesItsActualAmbientOrientation

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualEscapingCenterInTheClosedStripIsAlreadyASampledChartCenter

universe u

private theorem openEnd_isOpenEmbedding {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (e : Bool) :
    Topology.IsOpenEmbedding (ASDGeometry.openEndMap (d := d) e) := by
  cases e
  · exact G.innerOpenEnd_openEmbedding
  · exact G.outerOpenEnd_openEmbedding

private theorem tangential_apply (z : Model 4) :
    ASDGeometry.tangentialProjection z 0 = z 0 ∧
    ASDGeometry.tangentialProjection z 1 = z 1 ∧
    ASDGeometry.tangentialProjection z 2 = 0 ∧
    ASDGeometry.tangentialProjection z 3 = 0 := by
  simp [ASDGeometry.tangentialProjection, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem normalInclusion_apply (v : Model 2) :
    ASDGeometry.normalInclusion v 0 = 0 ∧
    ASDGeometry.normalInclusion v 1 = 0 ∧
    ASDGeometry.normalInclusion v 2 = v 0 ∧
    ASDGeometry.normalInclusion v 3 = v 1 := by
  simp [ASDGeometry.normalInclusion, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem normalProjection_apply (z : Model 4) :
    ASDGeometry.normalProjection z 0 = z 2 ∧
    ASDGeometry.normalProjection z 1 = z 3 := by
  simp [ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem tangential_add_normal (z : Model 4) :
    ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion (ASDGeometry.normalProjection z) = z := by
  ext i
  fin_cases i <;>
    simp [tangential_apply, normalInclusion_apply, normalProjection_apply]

private theorem dense_end_directions
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (e : Bool) :
    DenseRange (fun a : EndBase K e => (a.val : UnitS3)) := by
  let G := S.completion
  let m := ASDGeometry.openEndMap (d := disk) e
  have hEmb : Topology.IsOpenEmbedding m := openEnd_isOpenEmbedding G e
  have hd := actual_surface_complement_dense G S.metricData hGeom.metric.2.1.1
  apply dense_iff_inter_open.mpr
  intro O hO hne
  let U : Set (UnitS3 × Completion.PositiveTime) := O ×ˢ Set.univ
  have hU : IsOpen U := hO.prod isOpen_univ
  have hneU : U.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨(x, ⟨1, by change (0 : ℝ) < 1; norm_num⟩), hx, Set.mem_univ _⟩
  have hopen : IsOpen (m '' U) := hEmb.isOpenMap U hU
  obtain ⟨y, ⟨z, hz, hzy⟩, hy⟩ :=
    dense_iff_inter_open.mp hd (m '' U) hopen (hneU.image m)
  have hoff : m z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [hzy]
    exact hy
  exact ⟨z.1, hz.1, ASDGeometry.endBoundaryPoint G e z hoff, rfl⟩

private theorem fixed_surface_center
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) :
    let C := (S.atlas.charts s).chart
    let x := Completion.surfaceMap disk s
    let y := C.chart.symm x
    x ∈ C.chart.target ∧ ASDGeometry.normalProjection y = 0 ∧
      y ∈ ASDGeometry.uniformizingSource S.completion ν C := by
  intro C x y
  have hb : x ∈ C.chart.target := by
    have hC : C = S.metricData.normalCharts s := hGeom.atlasReduction.1 s
    rw [hC]
    exact hGeom.metric.2.1.1 s
  have hy : y ∈ C.chart.source := C.chart.map_target hb
  have hproj : C.chart y = x := C.chart.right_inv hb
  have hcoord := (C.surface_iff y hy).mp ⟨s, hproj.symm⟩
  have hnormal : ASDGeometry.normalProjection y = 0 := by
    ext i
    fin_cases i
    · exact (normalProjection_apply y).1.trans hcoord.1
    · exact (normalProjection_apply y).2.trans hcoord.2
  have hzero : NormalCone.coverMap ν (0 : Model 2) = 0 :=
    norm_eq_zero.mp (by rw [NormalCone.coverMap_norm, norm_zero])
  have hfix : ASDGeometry.normalUniformizingCoordinates ν y = y := by
    have hsplit := tangential_add_normal y
    rw [hnormal] at hsplit
    rw [ASDGeometry.normalUniformizingCoordinates, hnormal, hzero]
    exact hsplit
  refine ⟨hb, hnormal, ?_⟩
  change ASDGeometry.normalUniformizingCoordinates ν y ∈ C.chart.source
  rwa [hfix]

theorem the_actual_escaping_center_in_the_closed_strip_is_already_a_sampled_chart_center :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions → 1 < ν →
    ∀ e : Bool,
    let G := S.completion
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let chartAt := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (chartAt s).chart.symm (Completion.surfaceMap disk s)) i
    let coord := fun a : P => extChartAt (𝓡 4) a
    let m := ASDGeometry.openEndMap (d := disk) e
    let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
    let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
    let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
    let Fend : Y₀ → Completion.Ambient disk := fun y =>
      m (y.2, ⟨y.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) y.1.property.1⟩)
    DenseRange ι ∧
    ∀ x₀ ∈ Set.range m, actualCompletedHeight disk x₀ ∈ Icc (3 : ℝ) 4 →
      ∃ p : Y₀, p ∈ closure (Set.range ι) ∧ Fend p = x₀ ∧
        (∀ p' : Y₀, Fend p' = x₀ → p' = p) ∧
        (∃ xs : ℕ → X₀, Tendsto (ι ∘ xs) atTop (𝓝 p)) ∧
        (∃ i : I, base i = x₀) ∧
        ∀ i : I, base i = x₀ →
          (∀ s, i = .inr s → base i ∈ (chartAt s).chart.target) ∧
          (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) ∧
          ctr i ∈ Sum.elim (fun a : P => (coord a).target)
            (fun s => ASDGeometry.uniformizingSource G ν (chartAt s)) i := by
  intro K disk ν omega S hGeom _hν e G P I chartAt base ctr coord m X₀ Y₀ ι Fend
  have hd : DenseRange ι := by
    intro p
    let f : UnitS3 → Y₀ := fun a => (p.1, a)
    have hf : Continuous f := continuous_const.prodMk continuous_id
    apply mem_closure_iff.mpr
    intro O hO hp
    have hU : IsOpen (f ⁻¹' O) := hO.preimage hf
    have hin : p.2 ∈ f ⁻¹' O := hp
    obtain ⟨y, hy, a, ha⟩ := mem_closure_iff.mp
      (dense_end_directions S hGeom e p.2) (f ⁻¹' O) hU hin
    refine ⟨f y, hy, (p.1, a), ?_⟩
    exact congrArg f ha
  refine ⟨hd, ?_⟩
  intro x₀ hx ht
  obtain ⟨z, hz⟩ := hx
  have htime : z.2.val ∈ Icc (3 : ℝ) 4 := by
    have heq : actualCompletedHeight disk x₀ = z.2.val := by
      rw [← hz]
      exact actualCompletedHeight_openEnd disk e z
    rwa [← heq]
  let p : Y₀ := (⟨z.2.val, htime⟩, z.1)
  have hfp : Fend p = x₀ := hz
  refine ⟨p, hd p, hfp, ?_, ?_, ?_, ?_⟩
  · intro p' hp'
    let liftPoint : Y₀ → UnitS3 × Completion.PositiveTime := fun y =>
      (y.2, ⟨y.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) y.1.property.1⟩)
    have heq : liftPoint p' = liftPoint p :=
      (openEnd_isOpenEmbedding G e).injective (hp'.trans hfp.symm)
    exact Prod.ext (Subtype.ext (congrArg (fun w => w.2.val) heq)) (congrArg Prod.fst heq)
  · obtain ⟨ys, hys, hlim⟩ := mem_closure_iff_seq_limit.mp (hd p)
    change ∀ n, ∃ x : X₀, ι x = ys n at hys
    choose xs hxs using hys
    have heq : ι ∘ xs = ys := funext hxs
    exact ⟨xs, heq.symm ▸ hlim⟩
  · by_cases hs : x₀ ∈ Set.range (Completion.surfaceMap disk)
    · obtain ⟨s, hs⟩ := hs
      exact ⟨.inr s, hs⟩
    · exact ⟨.inl ⟨x₀, hs⟩, rfl⟩
  · intro i _hi
    refine ⟨?_, ?_, ?_⟩
    · rintro s rfl
      exact (fixed_surface_center S hGeom s).1
    · rintro s rfl
      exact (fixed_surface_center S hGeom s).2.1
    · cases i with
      | inl a => exact mem_extChartAt_target a
      | inr s => exact (fixed_surface_center S hGeom s).2.2

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions → 1 < ν →
    ∀ e : Bool,
    let G := S.completion
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let chartAt := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (chartAt s).chart.symm (Completion.surfaceMap disk s)) i
    let coord := fun a : P => extChartAt (𝓡 4) a
    let m := ASDGeometry.openEndMap (d := disk) e
    let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
    let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
    let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
    let Fend : Y₀ → Completion.Ambient disk := fun y =>
      m (y.2, ⟨y.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) y.1.property.1⟩)
    DenseRange ι ∧
    ∀ x₀ ∈ Set.range m, actualCompletedHeight disk x₀ ∈ Icc (3 : ℝ) 4 →
      ∃ p : Y₀, p ∈ closure (Set.range ι) ∧ Fend p = x₀ ∧
        (∀ p' : Y₀, Fend p' = x₀ → p' = p) ∧
        (∃ xs : ℕ → X₀, Tendsto (ι ∘ xs) atTop (𝓝 p)) ∧
        (∃ i : I, base i = x₀) ∧
        ∀ i : I, base i = x₀ →
          (∀ s, i = .inr s → base i ∈ (chartAt s).chart.target) ∧
          (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) ∧
          ctr i ∈ Sum.elim (fun a : P => (coord a).target)
            (fun s => ASDGeometry.uniformizingSource G ν (chartAt s)) i := the_actual_escaping_center_in_the_closed_strip_is_already_a_sampled_chart_center.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualEscapingCenterInTheClosedStripIsAlreadyASampledChartCenter
