import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCutoffAndItsDerivativeLiftAcrossBothAxes
import KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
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
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalThePhysicalCutoffAndItsDerivativeLiftAcrossBothAxes

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCutoffReadsItsFourSignedChartDerivatives

universe u

variable {K : Representative} {disk : ImmersedDisk K}

/-- Use the chart at the complement point itself. The open inclusion
differential is the identity in these model spaces. -/
private theorem coordinate_profile (G : Completion.Geometry disk)
    (g : Completion.Ambient disk → ℝ) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ g →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => g q.val) ∧
    ∀ q : P,
      let c := chartAt (Model 4) q
      let l := fun y => g (c.symm y).val
      ContDiffOn ℝ ∞ l c.target ∧
      l (c q) = g q.val ∧
      (∀ᶠ x in 𝓝 q, l (c x) = g x.val) ∧
      ∀ v : TangentSpace (𝓡 4) q,
        fderiv ℝ l (c q) (mfderiv (𝓡 4) (𝓡 4) c q v) =
          (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) g q.val v : ℝ) := by
  intro P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hg
  let j := (Subtype.val : P → Completion.Ambient disk)
  have hj : ContMDiff (𝓡 4) (𝓡 4) ∞ j :=
    contMDiff_subtype_val (U := G.complementOpen)
  have hgj : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (g ∘ j) := hg.comp hj
  refine ⟨hgj, ?_⟩
  intro q c l
  have hq : q ∈ c.source := mem_chart_source (Model 4) q
  have hz : c q ∈ c.target := c.map_source hq
  have hs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_chart_symm (I := 𝓡 4) (x := q)
  have hl : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ l c.target :=
    hgj.comp_contMDiffOn hs
  have he : l ∘ c =ᶠ[𝓝 q] g ∘ j := by
    filter_upwards [c.open_source.mem_nhds hq] with x hx
    exact congrArg (g ∘ j) (c.left_inv hx)
  refine ⟨contMDiffOn_iff_contDiffOn.mp hl, he.eq_of_nhds, he, ?_⟩
  intro v
  have hd : ContMDiffAt (𝓡 4) (𝓡 4) ∞ c q :=
    (contMDiffOn_chart (I := 𝓡 4) (n := ∞) (x := q)).contMDiffAt
      (c.open_source.mem_nhds hq)
  have hld := (hl (c q) hz).contMDiffAt (c.open_target.mem_nhds hz)
  have heq := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
  have h₁ := mfderiv_comp q (hld.mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp q ((hg (j q)).mdifferentiableAt (by simp))
    ((hj q).mdifferentiableAt (by simp))
  rw [h₁, h₂, mfderiv_eq_fderiv] at heq
  have hIncl : mfderiv (𝓡 4) (𝓡 4) j q = ContinuousLinearMap.id ℝ (Model 4) :=
    original_complement_inclusion_derivative_is_identity G q
  rw [hIncl] at heq
  exact DFunLike.congr_fun heq v

/-- This also applies on the two time-one slices, since the plateau
extends strictly beyond them. -/
private theorem plateau_in_chart (G : Completion.Geometry disk)
    (q : ASDGeometry.Complement G)
    (g : Completion.Ambient disk → ℝ) (a : ℝ)
    (h : ∀ᶠ x in 𝓝 q.val, g x = a) :
    letI := G.ambientCharts
    let c := chartAt (Model 4) q
    let l := fun y => g (c.symm y).val
    (∀ᶠ y in 𝓝 (c q), l y = a) ∧ fderiv ℝ l (c q) = 0 := by
  let _ := G.ambientCharts
  intro c l
  have hq : q ∈ c.source := mem_chart_source (Model 4) q
  have hc : ContinuousAt c.symm (c q) :=
    c.symm.continuousAt (c.map_source hq)
  have hj : ContinuousAt (fun y => (c.symm y).val) (c q) :=
    continuous_subtype_val.continuousAt.comp hc
  have ht : Tendsto (fun y => (c.symm y).val) (𝓝 (c q)) (𝓝 q.val) := by
    have h' : Tendsto (fun y => (c.symm y).val) (𝓝 (c q))
        (𝓝 (c.symm (c q)).val) := hj
    rw [c.left_inv hq] at h'
    exact h'
  have he : l =ᶠ[𝓝 (c q)] (fun _ => a) := ht.eventually h
  refine ⟨he, ?_⟩
  rw [he.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]

/-- Transfer the exact ambient velocity to the complementary chart.
Keeping the evaluation point and vector as independent model data
avoids transporting tangent sections along a homeomorphism. -/
private theorem transport_velocity (G : Completion.Geometry disk)
    (g : Completion.Ambient disk → ℝ)
    (q : ASDGeometry.Complement G) (e : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk))
    (he : ASDGeometry.endPoint G e p hp = q)
    (v : TangentSpace Completion.ambientEndModel p)
    (u : Model 4) (hu : u = (ASDGeometry.endVector G e p hp v : Model 4)) :
    letI := G.ambientCharts
    let E := ASDGeometry.openEndMap (d := disk) e
    (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) g q.val u : ℝ) =
      (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) g (E p)
        (mfderiv Completion.ambientEndModel (𝓡 4) E p v) : ℝ) := by
  let _ := G.ambientCharts
  intro E
  let w : Model 4 := mfderiv Completion.ambientEndModel (𝓡 4) E p v
  have hv : u = w :=
    hu.trans (original_complement_inclusion_inverse_is_identity G
      (ASDGeometry.endPoint G e p hp) w)
  let D := fun (x : Completion.Ambient disk) (a : Model 4) =>
    (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) g x a : ℝ)
  have hx : E p = q.val := congrArg Subtype.val he
  exact congrArg₂ D hx.symm hv

/-- The actual native cylinder is used first. The real-time input is
restricted to the open interval on which its conversion is exact. -/
private theorem cylinder_reads (G : Completion.Geometry disk) (e : Bool)
    (b : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
    (H : Completion.Ambient disk → ℝ) :
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    ∀ (frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val)
      (R : ∀ q : P, (Fin 4 → TangentSpace (𝓡 4) q) → ℝ → Prop),
      (∀ w, H (b w).val.val = w.2.val) →
      (∀ w, R (b w).val (frame (b w)) w.2.val) →
      (∀ x : ℝ × EndBase K e, 1 < x.1 →
        let q := b (endTimeCylinder K e x)
        R q.val (frame q) x.1) ∧
      ∀ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
        (∀ q : nativeEndRegion G e, E q.val = frame q) →
        ∀ q ∈ nativeEndRegion G e, R q (E q) (H q.val) := by
  let _ := G.ambientCharts
  intro P frame R htime hread
  constructor
  · intro x hx q
    have ht : (endTimeCylinder K e x).2.val = x.1 := by
      simp only [endTimeCylinder, dite_eq_left hx]
    have h := hread (endTimeCylinder K e x)
    rw [ht] at h
    exact h
  · intro E hE q hq
    have hall (y : nativeEndRegion G e) : R y.val (E y.val) (H y.val.val) := by
      obtain ⟨w, rfl⟩ := b.surjective y
      rw [hE, htime]
      exact hread w
    exact hall ⟨q, hq⟩

/-- The same cutoff gives the signed row in the actual positive frame
and a constant germ throughout the retained part. -/
theorem physical_cutoff_reads_its_four_signed_chart_derivatives :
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
    let H := actualCompletedHeight disk
    let ℓ := fun y : M => 1 - χ (H y)
    let ρ := fun y : M => χ' (H y)
    let c := fun q : P => chartAt (Model 4) q
    let z := fun q : P => c q q
    let l := fun (q : P) (y : Model 4) => ℓ ((c q).symm y).val
    let r := fun (q : P) (y : Model 4) => ρ ((c q).symm y).val
    let f := fun (q : P) (v : TangentSpace (𝓡 4) q) =>
      (mfderiv (𝓡 4) (𝓡 4) (c q) q v : Model 4)
    let read := fun (e : Bool) (q : P) (V : Fin 4 → TangentSpace (𝓡 4) q) (t : ℝ) =>
      H q.val = t ∧ l q (z q) = 1 - χ t ∧ r q (z q) = χ' t ∧
      fderiv ℝ (l q) (z q) (f q (V 0)) = -(ASDGeometry.endTimeSign e * χ' t) ∧
      (∀ i : Fin 3, fderiv ℝ (l q) (z q) (f q (V i.succ)) = 0) ∧
      fderiv ℝ (r q) (z q) (f q (V 0)) = ASDGeometry.endTimeSign e * deriv χ' t ∧
      (∀ i : Fin 3, fderiv ℝ (r q) (z q) (f q (V i.succ)) = 0) ∧
      ASDGeometry.endTimeSign e ^ 2 = 1
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => ℓ q.val) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => ρ q.val) ∧
    (∀ q : P,
      IsOpen (c q).target ∧ z q ∈ (c q).target ∧
      ContDiffOn ℝ ∞ (l q) (c q).target ∧ ContDiffOn ℝ ∞ (r q) (c q).target ∧
      l q (z q) = ℓ q.val ∧ r q (z q) = ρ q.val ∧
      (∀ᶠ x in 𝓝 q, l q (c q x) = ℓ x.val ∧ r q (c q x) = ρ x.val)) ∧
    (∀ q ∈ nativeCore G,
      (∀ᶠ y in 𝓝 (z q), l q y = 1 ∧ r q y = 0) ∧
      fderiv ℝ (l q) (z q) = 0 ∧ fderiv ℝ (r q) (z q) = 0) ∧
    (∀ q : P, 7 / 4 ≤ H q.val → l q (z q) = 0 ∧ r q (z q) = 0) ∧
    (∀ q : P, 7 / 4 < H q.val →
      (∀ᶠ y in 𝓝 (z q), l q y = 0 ∧ r q y = 0) ∧
      fderiv ℝ (l q) (z q) = 0 ∧ fderiv ℝ (r q) (z q) = 0) ∧
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      let F := ASDGeometry.uniformizingMap G ν C
      ContDiffOn ℝ ∞ (ℓ ∘ F) U ∧ ContDiffOn ℝ ∞ (ρ ∘ F) U ∧
      (∀ a : ℤ, EqOn ((ℓ ∘ F) ∘ ASDAdjoint.deckCoordinates ν a) (ℓ ∘ F) U ∧
        EqOn ((ρ ∘ F) ∘ ASDAdjoint.deckCoordinates ν a) (ρ ∘ F) U) ∧
      ∀ z ∈ U, 7 / 4 ≤ H (F z) → ℓ (F z) = 0 ∧ ρ (F z) = 0) ∧
    ∀ (e : Bool) (b : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
      (frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S e b frame →
      (∀ w : NativeEndCylinder K e, read e (b w).val (frame (b w)) w.2.val) ∧
      (∀ x : ℝ × EndBase K e, 1 < x.1 →
        let q := b (endTimeCylinder K e x)
        read e q.val (frame q) x.1) ∧
      ∀ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
        (∀ q : nativeEndRegion G e, E q.val = frame q) →
        ∀ q ∈ nativeEndRegion G e, read e q (E q) (H q.val) := by
  intro K disk ν omega S hG χ χ' hχ hd hc hbox hlo hhi G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro H ℓ ρ c z l r f read
  obtain ⟨hl, hr, _, _, _, _, _, _, high, _, near, cover, ends⟩ :=
    physical_cutoff_and_derivative_lift_across_both_axes S hG χ χ' hχ hd hc hbox hlo hhi
  obtain ⟨hlP, hlC⟩ := coordinate_profile G ℓ hl
  obtain ⟨hrP, hrC⟩ := coordinate_profile G ρ hr
  refine ⟨hlP, hrP, ?_, ?_, ?_, ?_, cover, ?_⟩
  · intro q
    obtain ⟨hL, hLv, hLg, _⟩ := hlC q
    obtain ⟨hR, hRv, hRg, _⟩ := hrC q
    exact ⟨(c q).open_target, (c q).map_source (mem_chart_source (Model 4) q),
      hL, hR, hLv, hRv, hLg.and hRg⟩
  · intro q hq
    obtain ⟨hL, hLd⟩ := plateau_in_chart G q ℓ 1 ((near q hq).mono (fun _ h => h.1))
    obtain ⟨hR, hRd⟩ := plateau_in_chart G q ρ 0 ((near q hq).mono (fun _ h => h.2))
    exact ⟨hL.and hR, hLd, hRd⟩
  · intro q hq
    obtain ⟨hL, hR⟩ := high q.val hq
    exact ⟨(hlC q).2.1.trans hL, (hrC q).2.1.trans hR⟩
  · intro q hq
    have ho : IsOpen {y : M | 7 / 4 < H y} :=
      isOpen_lt continuous_const (actualCompletedHeight_continuous disk)
    have hz : ∀ᶠ y in 𝓝 q.val, ℓ y = 0 ∧ ρ y = 0 := by
      filter_upwards [ho.mem_nhds hq] with y hy
      exact high y (le_of_lt hy)
    obtain ⟨hL, hLd⟩ := plateau_in_chart G q ℓ 0 (hz.mono (fun _ h => h.1))
    obtain ⟨hR, hRd⟩ := plateau_in_chart G q ρ 0 (hz.mono (fun _ h => h.2))
    exact ⟨hL.and hR, hLd, hRd⟩
  intro e b frame hFrame
  let σ := ASDGeometry.endTimeSign e
  have hσ : σ ^ 2 = 1 := by
    unfold σ ASDGeometry.endTimeSign
    cases e <;> norm_num
  have hread (w : NativeEndCylinder K e) :
      read e (b w).val (frame (b w)) w.2.val := by
    let q := (b w).val
    let p : UnitS3 × Completion.PositiveTime :=
      (w.1.val, ⟨w.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
    obtain ⟨hp, he, hv⟩ := hFrame w
    change ASDGeometry.endPoint G e p hp = q at he
    let E := ASDGeometry.openEndMap (d := disk) e
    have hq : E p = q.val := congrArg Subtype.val he
    let base := ASDGeometry.endBoundaryPoint G e p hp
    let k := ASDGeometry.endKnot (K := K) e
    let spatial := fun i : Fin 3 =>
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) base
        (patchedConeFrame k (ν : ℝ) 1 base i)
    let V : Fin 4 → TangentSpace Completion.ambientEndModel p :=
      Fin.cons (0, σ) (fun i => (spatial i, 0))
    have hV (j : Fin 4) : (frame (b w) j : Model 4) =
        (ASDGeometry.endVector G e p hp (V j) : Model 4) :=
      eq_of_heq (hv j)
    obtain ⟨ht, hL, hR, hD⟩ := ends e p
    obtain ⟨_, hLv, _, hLd⟩ := hlC q
    obtain ⟨_, hRv, _, hRd⟩ := hrC q
    have htime : H q.val = w.2.val := (congrArg H hq.symm).trans ht
    have hvalue : l q (z q) = 1 - χ w.2.val :=
      hLv.trans ((congrArg ℓ hq.symm).trans hL)
    have hrvalue : r q (z q) = χ' w.2.val :=
      hRv.trans ((congrArg ρ hq.symm).trans hR)
    have hrow (j : Fin 4) :
        fderiv ℝ (l q) (z q) (f q (frame (b w) j)) = -((V j).2 * χ' w.2.val) ∧
        fderiv ℝ (r q) (z q) (f q (frame (b w) j)) = (V j).2 * deriv χ' w.2.val := by
      let u : Model 4 := frame (b w) j
      have h₁ := transport_velocity G ℓ q e p hp he (V j) u (hV j)
      have h₂ := transport_velocity G ρ q e p hp he (V j) u (hV j)
      obtain ⟨hDl, hDr⟩ := hD (V j)
      exact ⟨(hLd (frame (b w) j)).trans (h₁.trans hDl),
        (hRd (frame (b w) j)).trans (h₂.trans hDr)⟩
    refine ⟨htime, hvalue, hrvalue, (hrow 0).1, ?_, (hrow 0).2, ?_, hσ⟩
    · intro i
      have hzero : (V i.succ).2 = 0 := rfl
      exact (hrow i.succ).1.trans (by rw [hzero, zero_mul, neg_zero])
    · intro i
      have hzero : (V i.succ).2 = 0 := rfl
      exact (hrow i.succ).2.trans (by rw [hzero, zero_mul])
  exact ⟨hread, cylinder_reads G e b H frame (read e) (fun w => (hread w).1) hread⟩

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCutoffReadsItsFourSignedChartDerivatives
