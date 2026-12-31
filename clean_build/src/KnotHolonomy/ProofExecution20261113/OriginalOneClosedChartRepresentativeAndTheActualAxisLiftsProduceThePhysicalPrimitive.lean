import KnotHolonomy.ProofExecution20261113.OriginalTheActualInteriorAndAxisPrimitivesGiveOnePhysicalDifferential

noncomputable section
open Set Filter Function Manifold
open scoped Classical _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open KnotHolonomy.Dots.Development.FlatCorrespondence

namespace KnotHolonomy.ProofExecution20261113.OriginalOneClosedChartRepresentativeAndTheActualAxisLiftsProduceThePhysicalPrimitive

universe u

private theorem ball_primitive
    (b : Model 4) (W : Set (Model 4)) (a : Model 4 → Model 4 →L[ℝ] ℝ)
    (ho : IsOpen W) (hb : b ∈ W) (ha : ContDiffOn ℝ ∞ a W)
    (hs : ∀ x ∈ W, ∀ v w, fderiv ℝ a x v w = fderiv ℝ a x w v) :
    ∃ (B : Set (Model 4)) (f : Model 4 → ℝ),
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

private theorem chart_primitive
    {X : Type u} [TopologicalSpace X] [ChartedSpace (Model 4) X]
    [IsManifold (𝓡 4) ∞ X] (α : ∀ q : X, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (q : X) (W : Set (Model 4)) (a : Model 4 → Model 4 →L[ℝ] ℝ)
    (ho : IsOpen W) (hq : extChartAt (𝓡 4) q q ∈ W)
    (ht : W ⊆ (extChartAt (𝓡 4) q).target)
    (ha : ContDiffOn ℝ ∞ a W)
    (hs : ∀ x ∈ W, ∀ v w, fderiv ℝ a x v w = fderiv ℝ a x w v)
    (hread : ∀ z ∈ W, ∀ v : Model 4, a z v = α ((extChartAt (𝓡 4) q).symm z)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) q).symm z v)) :
    ∃ (V : Set X) (g : X → ℝ), IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ g x ∧ mfderiv (𝓡 4) 𝓘(ℝ,ℝ) g x = α x := by
  let c := extChartAt (𝓡 4) q
  obtain ⟨B, f, hB, hb, hsub, hf⟩ := ball_primitive (c q) W a ho hq ha hs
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
  have hfm : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ,ℝ) ∞ f (c x) := hfsm.contMDiffAt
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

theorem one_closed_chart_representative_and_the_actual_axis_lifts_produce_the_physical_primitive :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q : P,
      let c := extChartAt (𝓡 4) q
      ∃ (W : Set (Model 4)) (a : Model 4 → Model 4 →L[ℝ] ℝ),
        IsOpen W ∧ c q ∈ W ∧ W ⊆ c.target ∧ ContDiffOn ℝ ∞ a W ∧
        (∀ x ∈ W, ∀ v w, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        (∀ z ∈ W, ∀ v : Model 4, a z v = α (c.symm z)
          (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm z v))) →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let D := ASDAdjoint.OffAxisSource (G := G) ν C
      let φ : D → P := ASDAdjoint.coverPoint ν C
      let j := ASDAdjoint.coverTangent ν C
      let deck := ASDAdjoint.deckCoordinates ν
      let E := Model 4
      let x₀ := C.chart.symm (Completion.surfaceMap disk s)
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball x₀ r₁
      ∃ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W ∧
        (∀ x ∈ W, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        (∀ (k : ℤ) (x : E), x ∈ W → ∀ v : E, a (deck k x) (deck k v) = a x v) ∧
        (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v))) →
    ∃ F : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧
      ∀ x, mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F x = α x := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν α hChart hAxis
  refine OriginalTheActualInteriorAndAxisPrimitivesGiveOnePhysicalDifferential.the_actual_interior_and_axis_primitives_give_one_physical_differential.{u}
    S hν α ?_ hAxis
  intro q
  obtain ⟨W, a, ho, hq, ht, ha, hs, hread⟩ := hChart q
  exact chart_primitive α q W a ho hq ht ha hs hread

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q : P,
      let c := extChartAt (𝓡 4) q
      ∃ (W : Set (Model 4)) (a : Model 4 → Model 4 →L[ℝ] ℝ),
        IsOpen W ∧ c q ∈ W ∧ W ⊆ c.target ∧ ContDiffOn ℝ ∞ a W ∧
        (∀ x ∈ W, ∀ v w, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        (∀ z ∈ W, ∀ v : Model 4, a z v = α (c.symm z)
          (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm z v))) →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let D := ASDAdjoint.OffAxisSource (G := G) ν C
      let φ : D → P := ASDAdjoint.coverPoint ν C
      let j := ASDAdjoint.coverTangent ν C
      let deck := ASDAdjoint.deckCoordinates ν
      let E := Model 4
      let x₀ := C.chart.symm (Completion.surfaceMap disk s)
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball x₀ r₁
      ∃ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W ∧
        (∀ x ∈ W, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        (∀ (k : ℤ) (x : E), x ∈ W → ∀ v : E, a (deck k x) (deck k v) = a x v) ∧
        (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v))) →
    ∃ F : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧
      ∀ x, mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F x = α x := one_closed_chart_representative_and_the_actual_axis_lifts_produce_the_physical_primitive.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneClosedChartRepresentativeAndTheActualAxisLiftsProduceThePhysicalPrimitive
