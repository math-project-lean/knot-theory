import KnotHolonomy.ProofExecution20261113.OriginalTheSameOpenReadKeepsEveryTranslatedSampleInsideTheSlab
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 700000
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8100
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalTheSameOpenReadKeepsEveryTranslatedSampleInsideTheSlab

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCompactEndStripPicksTheActualTranslatedWindow

universe u

/-- Recover the time on the full uncut region. This step uses surjectivity
of the given end coordinate map, so it also applies away from the samples. -/
private theorem time_on_uncut_region
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c)
    (θ : NativeP S → ℝ × EndBase K e)
    (hθ : ∀ x, θ (c x).val = endTimeProduct K e x)
    (v : NativeP S) (hv : v ∈ nativeEndRegion S.completion e) :
    (θ v).1 = actualCompletedHeight disk v.val := by
  obtain ⟨x, hx⟩ := c.surjective ⟨v, hv⟩
  have he : (c x).val = v := congrArg Subtype.val hx
  have hpoint : (c x).val.val = canonicalEndPoint (disk := disk) e x := hc.1 x
  rw [← he, hθ, hpoint]
  exact (actualCompletedHeight_openEnd disk e
    (x.1.val, ⟨x.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) x.2.property⟩)).symm

/-- The image condition identifies the correct end, while the height
condition puts the point strictly beyond its cut. -/
private theorem band_inside_uncut_region
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool)
    (l : ℝ) (hl : 3 ≤ l)
    (v : ASDGeometry.Complement G)
    (hv : v.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∩
      actualCompletedHeight disk ⁻¹' Set.Ioo (l - 1 / 2) (l + 1 / 2)) :
    v ∈ nativeEndRegion G e := by
  obtain ⟨z, hz⟩ := hv.1
  have htime : actualCompletedHeight disk v.val = z.2.val :=
    (congrArg (actualCompletedHeight disk) hz.symm).trans
      (actualCompletedHeight_openEnd disk e z)
  have hlo : l - 1 / 2 < actualCompletedHeight disk v.val := hv.2.1
  refine ⟨z, ?_, hz⟩
  change 1 < z.2.val
  linarith only [hl, hlo, htime]

/-- The compactification only fills in the missing spatial points.
Time still lies in the original closed unit interval. -/
private theorem continuous_strip_parameter :
    Continuous (fun y : ↥(Set.Icc (3 : ℝ) 4) × UnitS3 =>
      ((y.2, ⟨y.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) y.1.property.1⟩) :
        UnitS3 × Completion.PositiveTime)) := by
  have ht : Continuous (fun y : ↥(Set.Icc (3 : ℝ) 4) × UnitS3 => y.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact continuous_snd.prodMk (ht.subtype_mk _)

/-- Read both components from the very same lifts. No limiting point in
the complement is needed, including when the spatial limit is on the knot. -/
private theorem read_sample_pairs
    {P : Type u} {K : Representative} {e : Bool}
    (u₀ : ↥(Set.Icc (3 : ℝ) 4) × EndBase K e → P)
    (θ : P → ℝ × EndBase K e)
    (hu : ∀ x, θ (u₀ x) = (x.1.val, x.2))
    (x : ℕ → ↥(Set.Icc (3 : ℝ) 4) × EndBase K e)
    (w : Model 4 → P) (W : Set (Model 4))
    (z : ℕ → Model 4)
    (hz : ∀ᶠ n in atTop, z n ∈ W ∧ w (z n) = u₀ (x n)) :
    ∀ᶠ n in atTop, z n ∈ W ∧ w (z n) = u₀ (x n) ∧
      θ (w (z n)) = ((x n).1.val, (x n).2) := by
  filter_upwards [hz] with n hn
  exact ⟨hn.1, hn.2, (congrArg θ hn.2).trans (hu (x n))⟩

theorem the_compact_end_strip_picks_the_actual_translated_window :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let _proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    let M := Completion.Ambient disk
    let X := Model 4
    S.GeometryConditions → 0 < ν →
    ∀ (e : Bool) (c : NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion G e)),
      ActualUncutEndRead S e c →
      ∀ θ : P → ℝ × EndBase Knot e, (∀ x, θ (c x).val = endTimeProduct Knot e x) →
      let m := ASDGeometry.openEndMap (d := disk) e
      let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase Knot e
      let Y := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
      let ι := fun x : X₀ => ((x.1, x.2.val) : Y)
      let F : Y → M := fun y =>
        m (y.2, ⟨y.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) y.1.property.1⟩)
      let u : X₀ → P := fun x =>
        (c (x.2, ⟨x.1.val, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) x.1.property.1⟩)).val
      ∀ p : Y,
        actualCompletedHeight disk (F p) ∈ Set.Icc (3 : ℝ) 4 ∧
        F p ∈ Set.range m ∧
        ∀ i : I, base i = F p →
        ∀ (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
          (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
          Metric.closedBall (ctr i) R ⊆ valid i →
          0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
          α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
          let D := Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
            (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s)) i
          ∀ q₀ q : X → P,
            (Sum.elim (fun a : P => q₀ = (extChartAt (𝓡 4) a).symm)
              (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s),
                q₀ z.val = ASDAdjoint.coverPoint ν (C s) z) i) →
            Set.EqOn q q₀ D →
            ∀ T : Set X, IsOpen T → (0 : X) ∈ T →
              let Z₀ := {z : X | ASDGeometry.normalProjection z = 0}
              (∀ z ∈ T, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z₀)) →
              ∀ r : ℝ, 0 < r →
                ∃ split : X ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
                  let Z := {z : X | (WithLp.ofLp (split z)).2 = 0}
                  Z = Z₀ ∧ volume Z = 0 ∧
                  ∃ ρ : ℝ, 0 < ρ ∧
                    let U := Metric.ball (0 : X) ρ
                    let V := U \ Z
                    let W := U ∩ α ⁻¹' D
                    U ⊆ T ∧ U ⊆ Metric.ball (0 : X) r ∧ IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
                    ((∃ a, i = .inl a) → W = U) ∧
                    ((∃ s, i = .inr s) → W = V) ∧
                    volume.restrict V = volume.restrict U ∧
                    volume.restrict W = volume.restrict U ∧
                    α '' W ⊆ D ∧ Set.MapsTo (q ∘ α) W (nativeEndRegion G e) ∧
                    (∀ x : ℕ → X₀, Tendsto (ι ∘ x) atTop (𝓝 p) →
                      ∃ z : ℕ → X, Tendsto z atTop (𝓝 0) ∧
                        ∀ᶠ n in atTop, z n ∈ W ∧ q (α (z n)) = u (x n) ∧
                          θ (q (α (z n))) = ((x n).1.val, (x n).2)) ∧
                    ∀ s a b : ℝ, a ≤ p.1.val + s - 1 → p.1.val + s + 1 ≤ b →
                      ∀ z ∈ W, (θ (q (α z))).1 + s ∈ Set.Ioo a b ∧
                        |(θ (q (α z))).1 + s - (p.1.val + s)| ≤ 2 := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C base ctr valid _proj M X hG hν e c hc θ hθ m X₀ Y ι F u p
  have emb : Topology.IsOpenEmbedding m := by
    change Topology.IsOpenEmbedding (ASDGeometry.openEndMap (d := disk) e)
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hF : Continuous F :=
    emb.continuous.comp continuous_strip_parameter
  let point : UnitS3 × Completion.PositiveTime :=
    (p.2, ⟨p.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) p.1.property.1⟩)
  have hrange : F p ∈ Set.range m := ⟨point, rfl⟩
  have hp : actualCompletedHeight disk (F p) = p.1.val :=
    actualCompletedHeight_openEnd disk e point
  have hstrip : actualCompletedHeight disk (F p) ∈ Set.Icc (3 : ℝ) 4 := by
    rw [hp]
    exact p.1.property
  refine ⟨hstrip, hrange, ?_⟩
  intro i hi L t R α haxis hvalid ht hα hball D q₀ q hq₀ hq T hT hzero Z₀ hsource r hr

  -- The same neighborhood works for the entire family of translations.
  let H : Set M := Set.range m ∩
    actualCompletedHeight disk ⁻¹' Set.Ioo (p.1.val - 1 / 2) (p.1.val + 1 / 2)
  have hH : IsOpen H :=
    emb.isOpen_range.inter (isOpen_Ioo.preimage (actualCompletedHeight_continuous disk))
  have hb : base i ∈ H := by
    rw [hi]
    refine ⟨hrange, ?_⟩
    change actualCompletedHeight disk (F p) ∈
      Set.Ioo (p.1.val - 1 / 2) (p.1.val + 1 / 2)
    rw [hp]
    exact ⟨sub_lt_self _ (by norm_num), lt_add_of_pos_right _ (by norm_num)⟩
  have hinside : ∀ v : P, v.val ∈ H → v ∈ nativeEndRegion G e :=
    band_inside_uncut_region G e p.1.val p.1.property.1
  have htime : ∀ v : P, v.val ∈ H → |(θ v).1 - p.1.val| < 1 / 2 := by
    intro v hv
    have hv' : actualCompletedHeight disk v.val ∈
        Set.Ioo (p.1.val - 1 / 2) (p.1.val + 1 / 2) := hv.2
    rw [time_on_uncut_region S e c hc θ hθ v (hinside v hv)]
    apply abs_lt.mpr
    constructor
    · linarith only [hv'.1]
    · linarith only [hv'.2]

  obtain ⟨split, he, hnull, ρ, hρ, hUT, hUr, hv, hw, hvw, hwu,
      hreg, hsing, hμv, hμw, himage, hin, samples, shifts⟩ :=
    the_same_open_read_keeps_every_translated_sample_inside_the_slab
      S hG hν i L t R α haxis hvalid ht hα hball q₀ q hq₀ hq
      T hT hzero hsource r hr H hH hb (fun v => (θ v).1) p.1.val htime
  refine ⟨split, ?_⟩
  intro Z
  refine ⟨he, hnull, ρ, hρ, ?_⟩
  intro U V W
  have hmaps : Set.MapsTo (q ∘ α) W (nativeEndRegion G e) :=
    fun z hz => hinside (q (α z)) (hin z hz)
  refine ⟨hUT, hUr, hv, hw, hvw, hwu, hreg, hsing, hμv, hμw, himage,
    hmaps, ?_, shifts⟩

  -- The two observations come from the very same cylinder point.
  let lift : X₀ → NativeEndCylinder Knot e := fun x =>
    (x.2, ⟨x.1.val, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) x.1.property.1⟩)
  have hu : ∀ x : X₀, (u x).val = F (ι x) := fun x => hc.1 (lift x)
  have hpair : ∀ x : X₀, θ (u x) = (x.1.val, x.2) := fun x => hθ (lift x)
  intro x hx
  obtain ⟨z, hz, hread⟩ :=
    (samples Y X₀ ι F p hi.symm hF.continuousAt u hu (fun _ _ => 0)).2 x hx
  refine ⟨z, hz, ?_⟩
  apply read_sample_pairs (K := Knot) (e := e) u θ hpair x (q ∘ α) W z
  filter_upwards [hread] with n hn
  exact ⟨hn.1, hn.2.1⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let _proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    let M := Completion.Ambient disk
    let X := Model 4
    S.GeometryConditions → 0 < ν →
    ∀ (e : Bool) (c : NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion G e)),
      ActualUncutEndRead S e c →
      ∀ θ : P → ℝ × EndBase Knot e, (∀ x, θ (c x).val = endTimeProduct Knot e x) →
      let m := ASDGeometry.openEndMap (d := disk) e
      let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase Knot e
      let Y := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
      let ι := fun x : X₀ => ((x.1, x.2.val) : Y)
      let F : Y → M := fun y =>
        m (y.2, ⟨y.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) y.1.property.1⟩)
      let u : X₀ → P := fun x =>
        (c (x.2, ⟨x.1.val, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) x.1.property.1⟩)).val
      ∀ p : Y,
        actualCompletedHeight disk (F p) ∈ Set.Icc (3 : ℝ) 4 ∧
        F p ∈ Set.range m ∧
        ∀ i : I, base i = F p →
        ∀ (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
          (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
          Metric.closedBall (ctr i) R ⊆ valid i →
          0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
          α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
          let D := Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
            (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s)) i
          ∀ q₀ q : X → P,
            (Sum.elim (fun a : P => q₀ = (extChartAt (𝓡 4) a).symm)
              (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s),
                q₀ z.val = ASDAdjoint.coverPoint ν (C s) z) i) →
            Set.EqOn q q₀ D →
            ∀ T : Set X, IsOpen T → (0 : X) ∈ T →
              let Z₀ := {z : X | ASDGeometry.normalProjection z = 0}
              (∀ z ∈ T, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z₀)) →
              ∀ r : ℝ, 0 < r →
                ∃ split : X ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
                  let Z := {z : X | (WithLp.ofLp (split z)).2 = 0}
                  Z = Z₀ ∧ volume Z = 0 ∧
                  ∃ ρ : ℝ, 0 < ρ ∧
                    let U := Metric.ball (0 : X) ρ
                    let V := U \ Z
                    let W := U ∩ α ⁻¹' D
                    U ⊆ T ∧ U ⊆ Metric.ball (0 : X) r ∧ IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
                    ((∃ a, i = .inl a) → W = U) ∧
                    ((∃ s, i = .inr s) → W = V) ∧
                    volume.restrict V = volume.restrict U ∧
                    volume.restrict W = volume.restrict U ∧
                    α '' W ⊆ D ∧ Set.MapsTo (q ∘ α) W (nativeEndRegion G e) ∧
                    (∀ x : ℕ → X₀, Tendsto (ι ∘ x) atTop (𝓝 p) →
                      ∃ z : ℕ → X, Tendsto z atTop (𝓝 0) ∧
                        ∀ᶠ n in atTop, z n ∈ W ∧ q (α (z n)) = u (x n) ∧
                          θ (q (α (z n))) = ((x n).1.val, (x n).2)) ∧
                    ∀ s a b : ℝ, a ≤ p.1.val + s - 1 → p.1.val + s + 1 ≤ b →
                      ∀ z ∈ W, (θ (q (α z))).1 + s ∈ Set.Ioo a b ∧
                        |(θ (q (α z))).1 + s - (p.1.val + s)| ≤ 2 := the_compact_end_strip_picks_the_actual_translated_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCompactEndStripPicksTheActualTranslatedWindow
