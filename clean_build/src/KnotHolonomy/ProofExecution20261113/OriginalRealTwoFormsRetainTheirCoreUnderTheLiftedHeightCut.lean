import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCutoffAndItsDerivativeLiftAcrossBothAxes

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 10000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalRealTwoFormsRetainTheirCoreUnderTheLiftedHeightCut

universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/- The chart target in SmoothTensor is intersected with the base set of
the line trivialization. The scalar is smooth on the entire target, so
restrict only this factor in the multiplication. -/
private theorem smooth_scalar_product {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Model 4) X] [IsManifold (𝓡 4) ∞ X]
    (f : X → ℝ)
    (Z : ∀ q : X, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f)
    (hZ : CovariantSobolev.SmoothTensor ℝ (fun q => (Z q).toContinuousMultilinearMap)) :
    CovariantSobolev.SmoothTensor ℝ (fun q => (f q • Z q).toContinuousMultilinearMap) := by
  intro q i
  have hc : ContDiffOn ℝ ∞ (f ∘ (extChartAt (𝓡 4) q).symm)
      (extChartAt (𝓡 4) q).target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
  exact (hc.mono inter_subset_left).mul (hZ q i)

/- Compactness is asserted after taking the image in the completion.
This permits accumulation at the singular surface. -/
private theorem support_in_completion (G : Completion.Geometry disk) :
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
    let H := actualCompletedHeight disk
    let Q := {x : M | H x ≤ 7 / 4}
    ∀ R : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
    IsCompact Q → (∀ q : P, 7 / 4 ≤ H q.val → R q = 0) →
    let J := (Subtype.val : P → M) '' {q | R q ≠ 0}
    closure J ⊆ Q ∧ IsCompact (closure J) := by
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P M H Q R hQ hz J
  have hJ : J ⊆ Q := by
    rintro _ ⟨q,hq,rfl⟩
    change H q.val ≤ 7 / 4
    exact le_of_not_gt fun h => hq (hz q h.le)
  have hc := closure_minimal hJ hQ.isClosed
  exact ⟨hc,hQ.of_isClosed_subset isClosed_closure hc⟩

/- The two strict plateaux give ordinary neighborhood statements,
including on the branch locus. No smoothness of F at that locus is
needed to transport these neighborhoods. -/
private theorem height_germs {X : Type*} [TopologicalSpace X]
    (disk : ImmersedDisk K) (F : X → Completion.Ambient disk)
    (x : X) (hF : ContinuousAt F x) :
    let H := actualCompletedHeight disk
    (H (F x) < 5 / 4 → ∀ᶠ y in 𝓝 x, H (F y) ≤ 5 / 4) ∧
    (7 / 4 < H (F x) → ∀ᶠ y in 𝓝 x, 7 / 4 ≤ H (F y)) := by
  intro H
  have ht : ContinuousAt (H ∘ F) x :=
    (actualCompletedHeight_continuous disk).continuousAt.comp hF
  constructor
  · intro hx
    filter_upwards [ht.tendsto.eventually (gt_mem_nhds hx)] with y hy
    exact le_of_lt hy
  · intro hx
    filter_upwards [ht.tendsto.eventually (lt_mem_nhds hx)] with y hy
    exact le_of_lt hy

/- Support information is relative to the chart source. Taking the
closure in the whole vector space and intersecting with U afterwards
avoids putting any conditions on the extension outside U. -/
private theorem chart_support
    (U : Set (Model 4)) (t : Model 4 → ℝ)
    (L A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (hz : ∀ z ∈ U, 7 / 4 < t z → ∀ᶠ y in 𝓝 z, L y = 0)
    (he : ∀ z ∈ U, t z < 5 / 4 → ∀ᶠ y in 𝓝 z, L y = A y) :
    U ∩ closure {y | L y ≠ 0} ⊆ {z | t z ≤ 7 / 4} ∧
    U ∩ closure {y | L y ≠ A y} ⊆ {z | 5 / 4 ≤ t z} := by
  constructor
  · rintro z ⟨hu,hc⟩
    change t z ≤ 7 / 4
    apply le_of_not_gt
    intro ht
    obtain ⟨y,hy,hne⟩ :=
      mem_closure_iff_nhds.mp hc {y | L y = 0} (hz z hu ht)
    exact hne hy
  · rintro z ⟨hu,hc⟩
    change 5 / 4 ≤ t z
    apply le_of_not_gt
    intro ht
    obtain ⟨y,hy,hne⟩ :=
      mem_closure_iff_nhds.mp hc {y | L y = A y} (he z hu ht)
    exact hne hy

/- In error estimates the discarded part is tested on the same two
vectors. This scalar identity keeps the cutoff coefficient outside
the evaluation, with its original sign. -/
private theorem discarded_value (c x : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    x - (1 - c) * x = c * x ∧ |x - (1 - c) * x| ≤ |x| := by
  have he : x - (1 - c) * x = c * x := by ring
  refine ⟨he,?_⟩
  rw [he,abs_mul,abs_of_nonneg hc.1]
  exact mul_le_of_le_one_left (abs_nonneg x) hc.2

private theorem scalar_estimate (c x : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    |c * x| ≤ |x| := by
  rw [abs_mul,abs_of_nonneg hc.1]
  exact mul_le_of_le_one_left (abs_nonneg x) hc.2

/- Evaluate the lift on the original ordered pair of cover tangents.
Neither the complement representative nor the tangent map changes
when the ambient scalar is pulled through this evaluation. -/
private theorem lifted_product (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let F := ASDGeometry.uniformizingMap G ν C
    let U := ASDGeometry.uniformizingSource G ν C
    ∀ (ℓ : Completion.Ambient disk → ℝ)
      (Z : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
      (A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
    ContDiffOn ℝ ∞ (ℓ ∘ F) U →
    ContDiffOn ℝ ∞ A U →
    (∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
      A y.val v = Z (ASDAdjoint.coverPoint ν C y)
        (fun j => ASDAdjoint.coverTangent ν C y (v j))) →
    let R := fun q : P => ℓ q.val • Z q
    let L := fun z : Model 4 => ℓ (F z) • A z
    ContDiffOn ℝ ∞ L U ∧
    ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
      L y.val v = R (ASDAdjoint.coverPoint ν C y)
        (fun j => ASDAdjoint.coverTangent ν C y (v j)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P F U ℓ Z A hl ha hp R L
  refine ⟨hl.smul ha,?_⟩
  intro y v
  exact congrArg (fun x : ℝ => ℓ (F y.val) * x) (hp y v)

private theorem cover_height_germs (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    let F := ASDGeometry.uniformizingMap G ν C
    let U := ASDGeometry.uniformizingSource G ν C
    let H := actualCompletedHeight disk
    ∀ z ∈ U,
      (H (F z) < 5 / 4 → ∀ᶠ y in 𝓝 z, H (F y) ≤ 5 / 4) ∧
      (7 / 4 < H (F z) → ∀ᶠ y in 𝓝 z, 7 / 4 ≤ H (F y)) := by
  intro F U H z hz
  have ho : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  have hc : ContinuousOn F U :=
    C.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hx => hx)
  exact height_germs disk F z ((hc z hz).continuousAt (ho.mem_nhds hz))

/-- The physical scalar cuts a real two-form and its supplied axis
extension at the same height. Deck identities transport pointwise,
without choosing a second extension at a branch point. -/
theorem real_two_forms_retain_their_core_under_the_lifted_height_cut :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let G := S.completion
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ Z : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
    CovariantSobolev.SmoothTensor ℝ (fun q => (Z q).toContinuousMultilinearMap) →
    ∀ liftZ : Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      ContDiffOn ℝ ∞ (liftZ s) U ∧
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftZ s y.val v = Z (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) →
    let H := actualCompletedHeight disk
    let ℓ := fun y : M => 1 - χ (H y)
    let R := fun q : P => ℓ q.val • Z q
    let L := fun (s : Completion.Surface disk) (z : Model 4) =>
      let F := ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart
      ℓ (F z) • liftZ s z
    let Q := {x : M | H x ≤ 7 / 4}
    ContDiff ℝ ∞ χ' ∧
    CovariantSobolev.SmoothTensor ℝ (fun q => (R q).toContinuousMultilinearMap) ∧
    IsCompact Q ∧
    (let J := (Subtype.val : P → M) '' {q | R q ≠ 0}
     closure J ⊆ Q ∧ IsCompact (closure J)) ∧
    (∀ q : P, 7 / 4 ≤ H q.val → R q = 0) ∧
    (∀ q : P, 7 / 4 < H q.val → ∀ᶠ p in 𝓝 q, R p = 0) ∧
    (∀ q : P, H q.val ≤ 5 / 4 → R q = Z q) ∧
    (∀ q : P, q ∈ nativeCore G ∨ H q.val < 5 / 4 →
      ∀ᶠ p in 𝓝 q, R p = Z p) ∧
    (∀ q : P, ∀ v : Fin 2 → TangentSpace (𝓡 4) q, |R q v| ≤ |Z q v|) ∧
    (∀ q : P, ∀ v : Fin 2 → TangentSpace (𝓡 4) q,
      Z q v - R q v = χ (H q.val) * Z q v ∧ |Z q v - R q v| ≤ |Z q v|) ∧
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime) (q : P),
      ASDGeometry.openEndMap (d := disk) e p = q.val →
      R q = (1 - χ p.2.val) • Z q) ∧
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      let F := ASDGeometry.uniformizingMap G ν C
      ContDiffOn ℝ ∞ (L s) U ∧
      (∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        L s y.val v = R (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
      (∀ z ∈ U, 7 / 4 ≤ H (F z) → L s z = 0) ∧
      (∀ z ∈ U, 7 / 4 < H (F z) → ∀ᶠ y in 𝓝 z, L s y = 0) ∧
      (∀ z ∈ U, H (F z) ≤ 5 / 4 → L s z = liftZ s z) ∧
      (∀ z ∈ U, H (F z) < 5 / 4 → ∀ᶠ y in 𝓝 z, L s y = liftZ s y) ∧
      (U ∩ closure {y | L s y ≠ 0} ⊆ {z | H (F z) ≤ 7 / 4} ∧
       U ∩ closure {y | L s y ≠ liftZ s y} ⊆ {z | 5 / 4 ≤ H (F z)}) ∧
      (∀ z ∈ U, ∀ v : Fin 2 → Model 4, |L s z v| ≤ |liftZ s z v|) ∧
      ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
        let d := ASDAdjoint.deckCoordinates ν a
        let w := fun i => fderiv ℝ d z (v i)
        liftZ s (d z) w = liftZ s z v → L s (d z) w = L s z v := by
  intro K disk ν omega S hG χ χ' hχ hd hc hbox hlo hhi G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro Z hZ liftZ hLift H ℓ R L Q
  obtain ⟨hl,_,hQ,_,_,_,hb,hlow,hhigh,hcore,_,hchart,hend⟩ :=
    OriginalThePhysicalCutoffAndItsDerivativeLiftAcrossBothAxes.physical_cutoff_and_derivative_lift_across_both_axes
      S hG χ χ' hχ hd hc hbox hlo hhi
  have hder : deriv χ = χ' := funext fun t => (hd t).deriv
  have hχ' : ContDiff ℝ ∞ χ' := hder ▸ (contDiff_infty_iff_deriv.mp hχ).2
  have hv : ContMDiff (𝓡 4) (𝓡 4) ∞ (Subtype.val : P → M) :=
    contMDiff_subtype_val (U := G.complementOpen)
  have hs : CovariantSobolev.SmoothTensor ℝ (fun q => (R q).toContinuousMultilinearMap) :=
    smooth_scalar_product (fun q : P => ℓ q.val) Z (hl.comp hv) hZ
  have hz (q : P) (ht : 7 / 4 ≤ H q.val) : R q = 0 := by
    change ℓ q.val • Z q = 0
    have he : ℓ q.val = 0 := (hhigh q.val ht).1
    rw [he,zero_smul]
  have heq (q : P) (ht : H q.val ≤ 5 / 4) : R q = Z q := by
    change ℓ q.val • Z q = Z q
    have he : ℓ q.val = 1 := (hlow q.val ht).1
    rw [he,one_smul]
  have hg (q : P) := height_germs disk (Subtype.val : P → M) q
    continuous_subtype_val.continuousAt
  refine ⟨hχ',hs,hQ,support_in_completion G R hQ hz,hz,?_,heq,?_,?_,?_,?_,?_⟩
  · intro q hq
    filter_upwards [(hg q).2 hq] with p hp
    exact hz p hp
  · intro q hq
    have ht : H q.val < 5 / 4 := by
      rcases hq with hq|hq
      · exact lt_of_le_of_lt ((hcore q).mp hq) (by norm_num)
      · exact hq
    filter_upwards [(hg q).1 ht] with p hp
    exact heq p hp
  · intro q v
    exact scalar_estimate (ℓ q.val) (Z q v) (hb q.val)
  · intro q v
    exact discarded_value (χ (H q.val)) (Z q v) (hbox (H q.val))
  · intro e p q hq
    have he : ℓ q.val = 1 - χ p.2.val := by
      rw [← hq]
      exact (hend e p).2.1
    exact congrArg (fun c : ℝ => c • Z q) he
  intro s C U F
  obtain ⟨hls,_,hdeck,_⟩ := hchart s
  obtain ⟨has,hap⟩ := hLift s
  obtain ⟨hsm,hread⟩ := lifted_product G ν C ℓ Z (liftZ s) hls has hap
  have hzero (z : Model 4) (ht : 7 / 4 ≤ H (F z)) : L s z = 0 := by
    change ℓ (F z) • liftZ s z = 0
    have he : ℓ (F z) = 0 := (hhigh (F z) ht).1
    rw [he,zero_smul]
  have hone (z : Model 4) (ht : H (F z) ≤ 5 / 4) : L s z = liftZ s z := by
    change ℓ (F z) • liftZ s z = liftZ s z
    have he : ℓ (F z) = 1 := (hlow (F z) ht).1
    rw [he,one_smul]
  have hzGerm : ∀ z ∈ U, 7 / 4 < H (F z) → ∀ᶠ y in 𝓝 z, L s y = 0 := by
    intro z hu ht
    filter_upwards [(cover_height_germs G ν C z hu).2 ht] with y hy
    exact hzero y hy
  have heGerm : ∀ z ∈ U, H (F z) < 5 / 4 → ∀ᶠ y in 𝓝 z, L s y = liftZ s y := by
    intro z hu ht
    filter_upwards [(cover_height_germs G ν C z hu).1 ht] with y hy
    exact hone y hy
  have hsupport := chart_support U (H ∘ F) (L s) (liftZ s) hzGerm heGerm
  refine ⟨hsm,hread,fun z _ => hzero z,hzGerm,fun z _ => hone z,heGerm,
    hsupport,?_,?_⟩
  · intro z _ v
    exact scalar_estimate (ℓ (F z)) (liftZ s z v) (hb (F z))
  · intro a z hu v d w he
    have hlz : ℓ (F (d z)) = ℓ (F z) := (hdeck a).1 hu
    change ℓ (F (d z)) * liftZ s (d z) w = ℓ (F z) * liftZ s z v
    rw [hlz,he]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let G := S.completion
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ Z : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
    CovariantSobolev.SmoothTensor ℝ (fun q => (Z q).toContinuousMultilinearMap) →
    ∀ liftZ : Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      ContDiffOn ℝ ∞ (liftZ s) U ∧
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftZ s y.val v = Z (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) →
    let H := actualCompletedHeight disk
    let ℓ := fun y : M => 1 - χ (H y)
    let R := fun q : P => ℓ q.val • Z q
    let L := fun (s : Completion.Surface disk) (z : Model 4) =>
      let F := ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart
      ℓ (F z) • liftZ s z
    let Q := {x : M | H x ≤ 7 / 4}
    ContDiff ℝ ∞ χ' ∧
    CovariantSobolev.SmoothTensor ℝ (fun q => (R q).toContinuousMultilinearMap) ∧
    IsCompact Q ∧
    (let J := (Subtype.val : P → M) '' {q | R q ≠ 0}
     closure J ⊆ Q ∧ IsCompact (closure J)) ∧
    (∀ q : P, 7 / 4 ≤ H q.val → R q = 0) ∧
    (∀ q : P, 7 / 4 < H q.val → ∀ᶠ p in 𝓝 q, R p = 0) ∧
    (∀ q : P, H q.val ≤ 5 / 4 → R q = Z q) ∧
    (∀ q : P, q ∈ nativeCore G ∨ H q.val < 5 / 4 →
      ∀ᶠ p in 𝓝 q, R p = Z p) ∧
    (∀ q : P, ∀ v : Fin 2 → TangentSpace (𝓡 4) q, |R q v| ≤ |Z q v|) ∧
    (∀ q : P, ∀ v : Fin 2 → TangentSpace (𝓡 4) q,
      Z q v - R q v = χ (H q.val) * Z q v ∧ |Z q v - R q v| ≤ |Z q v|) ∧
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime) (q : P),
      ASDGeometry.openEndMap (d := disk) e p = q.val →
      R q = (1 - χ p.2.val) • Z q) ∧
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      let F := ASDGeometry.uniformizingMap G ν C
      ContDiffOn ℝ ∞ (L s) U ∧
      (∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        L s y.val v = R (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
      (∀ z ∈ U, 7 / 4 ≤ H (F z) → L s z = 0) ∧
      (∀ z ∈ U, 7 / 4 < H (F z) → ∀ᶠ y in 𝓝 z, L s y = 0) ∧
      (∀ z ∈ U, H (F z) ≤ 5 / 4 → L s z = liftZ s z) ∧
      (∀ z ∈ U, H (F z) < 5 / 4 → ∀ᶠ y in 𝓝 z, L s y = liftZ s y) ∧
      (U ∩ closure {y | L s y ≠ 0} ⊆ {z | H (F z) ≤ 7 / 4} ∧
       U ∩ closure {y | L s y ≠ liftZ s y} ⊆ {z | 5 / 4 ≤ H (F z)}) ∧
      (∀ z ∈ U, ∀ v : Fin 2 → Model 4, |L s z v| ≤ |liftZ s z v|) ∧
      ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
        let d := ASDAdjoint.deckCoordinates ν a
        let w := fun i => fderiv ℝ d z (v i)
        liftZ s (d z) w = liftZ s z v → L s (d z) w = L s z v := real_two_forms_retain_their_core_under_the_lifted_height_cut.{u}

end KnotHolonomy.ProofExecution20261113.OriginalRealTwoFormsRetainTheirCoreUnderTheLiftedHeightCut
