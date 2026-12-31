import KnotHolonomy.ProofExecution20261113.OriginalArbitraryAmbientCoversAdmitOneSubordinateSmoothOrbifoldPartition

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
open OriginalASDAmbientHasOneCountableOrbifoldPartition
open scoped Classical
set_option maxRecDepth 16500
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28000000
open OriginalArbitraryAmbientCoversAdmitOneSubordinateSmoothOrbifoldPartition

namespace KnotHolonomy.ProofExecution20261113.OriginalOrbifoldPartitionWeightsAreSmoothAndHaveZeroTotalDerivativeInEachActualCore

universe u v

/-- Continuity is required only on the open core V.  Each ambient
neighborhood pulls back, after intersection with V, to a neighborhood
in the full model space.  This controls the full topological support
of the composite even if q is discontinuous outside V. -/
private theorem support_of_core_weight
    {M : Type u} [TopologicalSpace M]
    (V : Set (Model 4)) (hV : IsOpen V)
    (q : Model 4 → M) (hq : ContinuousOn q V)
    (b : M → ℝ) :
    tsupport (b ∘ q) ∩ V ⊆ q ⁻¹' tsupport b := by
  intro x hx
  have hxcl : x ∈ closure (Function.support (b ∘ q)) := hx.1
  change q x ∈ closure (Function.support b)
  refine mem_closure_iff.mpr ?_
  intro T hT hxT
  let D := V ∩ q ⁻¹' T
  have hD : IsOpen D := hq.isOpen_inter_preimage hV hT
  have hxD : x ∈ D := ⟨hx.2, hxT⟩
  obtain ⟨y, hyD, hy⟩ := mem_closure_iff.mp hxcl D hD hxD
  have hyT : q y ∈ T := hyD.2
  have hyb : q y ∈ Function.support b := hy
  exact ⟨q y, hyT, hyb⟩

/-- Differentiate a finite normalization on its open domain.  The sum
function is locally constant even if it takes other values off Z. -/
private theorem derivative_of_normalization
    (J : Finset ℕ) (w : ↥J → Model 4 → ℝ)
    (V Z : Set (Model 4))
    (hV : IsOpen V) (hZ : IsOpen Z) (hZV : Z ⊆ V)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) V)
    (hone : ∀ x ∈ Z, ∑ n, w n x = 1) :
    ∀ x ∈ Z, (∑ n, w n x) = 1 ∧ (∑ n, fderiv ℝ (w n) x) = 0 := by
  classical
  intro x hx
  have hmem : V ∈ 𝓝 x := hV.mem_nhds (hZV hx)
  have hdiff (n : ↥J) : DifferentiableAt ℝ (w n) x := by
    have hat : ContDiffAt ℝ ∞ (w n) x :=
      (hw n).contDiffAt hmem
    exact hat.differentiableAt (by simp)
  let F : Model 4 → ℝ := fun y => ∑ n, w n y
  have heq : F =ᶠ[𝓝 x] (1 : Model 4 → ℝ) := by
    filter_upwards [hZ.mem_nhds hx] with y hy
    exact hone y hy
  have hF : fderiv ℝ F x = ∑ n, fderiv ℝ (w n) x :=
    fderiv_fun_sum (A := w) (u := Finset.univ) (fun n _ => hdiff n)
  refine ⟨hone x hx, ?_⟩
  calc
    (∑ n, fderiv ℝ (w n) x) = fderiv ℝ F x := hF.symm
    _ = fderiv ℝ (1 : Model 4 → ℝ) x := heq.fderiv_eq
    _ = 0 := by simp only [fderiv_one, Pi.zero_apply]

/-- Normalize on exactly the part of the core sent into the original
ambient neighborhood.  The original finite index type is unchanged. -/
private theorem normalization_in_core
    {M : Type u} [TopologicalSpace M]
    (η : ℕ → M → ℝ) (J : Finset ℕ)
    (Y : Set M) (hY : IsOpen Y)
    (hsum : ∀ y ∈ Y, ∑ n : ↥J, η n.val y = 1)
    (V : Set (Model 4)) (hV : IsOpen V)
    (q : Model 4 → M) (hq : ContinuousOn q V)
    (hw : ∀ n : ↥J, ContDiffOn ℝ ∞ (η n.val ∘ q) V) :
    let Z := V ∩ q ⁻¹' Y
    let w := fun n : ↥J => η n.val ∘ q
    IsOpen Z ∧
      ∀ x ∈ Z, (∑ n, w n x) = 1 ∧ (∑ n, fderiv ℝ (w n) x) = 0 := by
  intro Z w
  have hZ : IsOpen Z := hq.isOpen_inter_preimage hV hY
  have hZV : Z ⊆ V := fun _ hx => hx.1
  have hone : ∀ x ∈ Z, ∑ n, w n x = 1 := by
    intro x hx
    have hxY : q x ∈ Y := hx.2
    exact hsum (q x) hxY
  exact ⟨hZ, derivative_of_normalization J w V Z hV hZ hZV hw hone⟩

/-- Pull a row of labeled smooth functions through an arbitrary
smooth parameter map.  Only the composite weights are required to
be smooth on the chart domain, allowing the axis projection itself
to be treated using continuity and the supplied lift identities. -/
private theorem pull_back_labeled_row
    {M : Type u} [TopologicalSpace M]
    {I : Type v} (O : I → Set M)
    (η : ℕ → M → ℝ)
    (hbds : ∀ n y, 0 ≤ η n y ∧ η n y ≤ 1)
    (J : Finset ℕ) (σ : ↥J → I)
    (hlabel : ∀ n : ↥J, tsupport (η n.val) ⊆ O (σ n))
    (Y : Set M) (hY : IsOpen Y)
    (hsum : ∀ y ∈ Y, ∑ n : ↥J, η n.val y = 1)
    (D : Set (Model 4)) (hD : IsOpen D)
    (p : Model 4 → M) (hp : ContinuousOn p D)
    (hlift : ∀ n, ContDiffOn ℝ ∞ (η n ∘ p) D)
    (α : Model 4 → Model 4) (hα : ContDiff ℝ ∞ α) :
    let V := α ⁻¹' D
    let q := p ∘ α
    let Z := V ∩ q ⁻¹' Y
    let w := fun n : ↥J => η n.val ∘ q
    IsOpen V ∧ ContinuousOn q V ∧ IsOpen Z ∧
      (∀ n, ContDiffOn ℝ ∞ (w n) V ∧
        tsupport (w n) ∩ V ⊆ q ⁻¹' tsupport (η n.val) ∧
        tsupport (w n) ∩ V ⊆ q ⁻¹' O (σ n) ∧
        (∀ x, 0 ≤ w n x ∧ w n x ≤ 1)) ∧
      ∀ x ∈ Z, (∑ n, w n x) = 1 ∧ (∑ n, fderiv ℝ (w n) x) = 0 := by
  intro V q Z w
  have hV : IsOpen V := hD.preimage hα.continuous
  have hmaps : MapsTo α V D := fun _ hx => hx
  have hq : ContinuousOn q V :=
    hp.comp hα.continuous.continuousOn hmaps
  have hw (n : ↥J) : ContDiffOn ℝ ∞ (w n) V :=
    (hlift n.val).comp hα.contDiffOn hmaps
  obtain ⟨hZ, hnorm⟩ :=
    normalization_in_core η J Y hY hsum V hV q hq hw
  refine ⟨hV, hq, hZ, ?_, hnorm⟩
  intro n
  have hsupport : tsupport (w n) ∩ V ⊆ q ⁻¹' tsupport (η n.val) :=
    support_of_core_weight V hV q hq (η n.val)
  have hcovered : tsupport (w n) ∩ V ⊆ q ⁻¹' O (σ n) := by
    intro x hx
    have hmem : q x ∈ tsupport (η n.val) := hsupport hx
    exact hlabel n hmem
  exact ⟨hw n, hsupport, hcovered, fun x => hbds n.val (q x)⟩

theorem the_same_finite_orbifold_weights_have_their_actual_smooth_normalized_rows_and_zero_total_derivative :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    0 < ν → S.GeometryConditions →
    ∀ {I : Type v} (O : I → Set M), (∀ i, IsOpen (O i)) → (∀ q, ∃ i, q ∈ O i) →
    let SmoothLift := fun (b : M → ℝ) =>
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let Φ := ASDGeometry.uniformizingMap G ν C.chart
        ContDiffOn ℝ ∞ (b ∘ Φ) U ∧
          ∀ a : ℤ, Set.EqOn ((b ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (b ∘ Φ) U
    let I₀ := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let valid := fun i : I₀ => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let proj := fun i : I₀ => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    ∃ η : ℕ → M → ℝ,
      LocallyFinite (fun n => tsupport (η n)) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (η n) ∧ HasCompactSupport (η n) ∧
        (∀ q, 0 ≤ η n q ∧ η n q ≤ 1) ∧ SmoothLift (η n)) ∧
      (∀ q, ∑ᶠ n, η n q = 1) ∧
      (∀ n, (tsupport (η n)).Nonempty → ∃ i, tsupport (η n) ⊆ O i) ∧
      ∀ X : Set M, IsCompact X →
        ∃ (J : Finset ℕ) (σ : ↥J → I) (Y : Set M),
          IsOpen Y ∧ X ⊆ Y ∧
          (∀ n : ↥J, tsupport (η n.val) ⊆ O (σ n)) ∧
          (∀ n ∉ J, Disjoint Y (tsupport (η n))) ∧
          (∀ q ∈ Y, ∑ n : ↥J, η n.val q = 1) ∧
          ∀ (i : I₀) (α : Model 4 → Model 4), ContDiff ℝ ∞ α →
            let V := α ⁻¹' valid i
            let q := proj i ∘ α
            let Z := V ∩ q ⁻¹' Y
            let w := fun n : ↥J => η n.val ∘ q
            IsOpen V ∧ ContinuousOn q V ∧ IsOpen Z ∧
            (∀ n, ContDiffOn ℝ ∞ (w n) V ∧
              tsupport (w n) ∩ V ⊆ q ⁻¹' tsupport (η n.val) ∧
              tsupport (w n) ∩ V ⊆ q ⁻¹' O (σ n) ∧
              (∀ x, 0 ≤ w n x ∧ w n x ≤ 1)) ∧
            ∀ x ∈ Z, (∑ n, w n x) = 1 ∧ (∑ n, fderiv ℝ (w n) x) = 0 := by
  classical
  intro K disk ν omega S G P M
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro hν hGeom I O hopen hcover SmoothLift I₀ C χ valid proj

  obtain ⟨η, hloc, hη, hsum, hsub, hcompact⟩ :=
    the_given_open_cover_has_a_single_lift_smooth_partition_with_a_fixed_finite_labeling_near_each_compact_set
      S hν hGeom O hopen hcover
  have hbds (n : ℕ) : ∀ y, 0 ≤ η n y ∧ η n y ≤ 1 :=
    (hη n).2.2.1

  -- The chart domains do not depend on the chosen compact set.
  have hopenDomain (i : I₀) : IsOpen (valid i) := by
    cases i with
    | inl a =>
      exact isOpen_extChartAt_target (I := 𝓡 4) a
    | inr s =>
      exact ASDGeometry.uniformizingSource_isOpen G ν (C s).chart

  have hproj (i : I₀) : ContinuousOn (proj i) (valid i) := by
    cases i with
    | inl a =>
      have hinv : ContinuousOn (χ a).symm (χ a).target :=
        continuousOn_extChartAt_symm (I := 𝓡 4) a
      have hval : Continuous (Subtype.val : P → M) :=
        continuous_subtype_val
      exact hval.comp_continuousOn hinv
    | inr s =>
      let F := ASDGeometry.normalUniformizingCoordinates ν
      let U := ASDGeometry.uniformizingSource G ν (C s).chart
      have hF : Continuous F :=
        ASDGeometry.normalUniformizingCoordinates_continuous ν
      have hmaps : MapsTo F U (C s).chart.chart.source :=
        fun _ hz => hz
      exact (C s).chart.chart.continuousOn.comp hF.continuousOn hmaps

  -- Ordinary weights restrict to the open complement. Axis weights
  -- already have their smooth lifts in the supplied partition.
  have hsmooth (i : I₀) (n : ℕ) :
      ContDiffOn ℝ ∞ (η n ∘ proj i) (valid i) := by
    cases i with
    | inl a =>
      let b := fun p : P => η n p.val
      have hb : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b :=
        (hη n).1.comp
          (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
      have hchart : ContDiffOn ℝ ∞ (b ∘ (χ a).symm) (χ a).target :=
        (hb.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
      exact hchart
    | inr s =>
      have hlift : SmoothLift (η n) := (hη n).2.2.2
      exact (hlift s).1

  refine ⟨η, hloc, hη, hsum, hsub, ?_⟩
  intro X hX
  obtain ⟨J, σ, Y, hY, hXY, hlabel, haway, hone⟩ := hcompact X hX
  refine ⟨J, σ, Y, hY, hXY, hlabel, haway, hone, ?_⟩
  intro i α hα
  exact pull_back_labeled_row O η hbds J σ hlabel Y hY hone
    (valid i) (hopenDomain i) (proj i) (hproj i) (hsmooth i) α hα

end KnotHolonomy.ProofExecution20261113.OriginalOrbifoldPartitionWeightsAreSmoothAndHaveZeroTotalDerivativeInEachActualCore
