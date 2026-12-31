import KnotHolonomy.ProofExecution20261113.OriginalTheCompactEndStripPicksTheActualTranslatedWindow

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
open OriginalTheCompactEndStripPicksTheActualTranslatedWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLimitWorksAfterEveryFurtherTranslationAndSelection

universe u

theorem one_physical_limit_works_after_every_further_translation_and_selection :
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
      ∀ x : ℕ → X₀, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ p : Y,
        Tendsto (ι ∘ x ∘ σ) atTop (𝓝 p) ∧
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
                    (∀ σ' : ℕ → ℕ, StrictMono σ' →
                      ∃ z : ℕ → X, Tendsto z atTop (𝓝 0) ∧
                        ∀ᶠ n in atTop, z n ∈ W ∧ q (α (z n)) = u (x (σ (σ' n))) ∧
                          θ (q (α (z n))) = ((x (σ (σ' n))).1.val, (x (σ (σ' n))).2)) ∧
                    ∀ s a b : ℝ, a ≤ p.1.val + s - 1 → p.1.val + s + 1 ≤ b →
                      ∀ z ∈ W, (θ (q (α z))).1 + s ∈ Set.Ioo a b ∧
                        |(θ (q (α z))).1 + s - (p.1.val + s)| ≤ 2 := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C base ctr valid _proj M X hG hν e c hc θ hθ m X₀ Y ι F u x
  obtain ⟨p, _, σ, hσ, hlim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set Y)).tendsto_subseq
      (x := ι ∘ x) (fun _ => Set.mem_univ _)
  obtain ⟨hp, hrange, chart⟩ :=
    the_compact_end_strip_picks_the_actual_translated_window S hG hν e c hc θ hθ p
  refine ⟨σ, hσ, p, hlim, hp, hrange, ?_⟩
  intro i hi L t R α haxis hvalid ht hα hball D q₀ q hq₀ hq T hT hzero Z₀ hsource r hr
  obtain ⟨split, he, hnull, ρ, hρ, hUT, hUr, hv, hw, hvw, hwu,
      hreg, hsing, hμv, hμw, himage, hmaps, samples, shifts⟩ :=
    chart i hi L t R α haxis hvalid ht hα hball q₀ q hq₀ hq T hT hzero hsource r hr
  refine ⟨split, ?_⟩
  intro Z
  refine ⟨he, hnull, ρ, hρ, ?_⟩
  intro U V W
  refine ⟨hUT, hUr, hv, hw, hvw, hwu, hreg, hsing, hμv, hμw, himage,
    hmaps, ?_, shifts⟩
  intro σ' hσ'
  exact samples (x ∘ σ ∘ σ') (hlim.comp hσ'.tendsto_atTop)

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
      ∀ x : ℕ → X₀, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ p : Y,
        Tendsto (ι ∘ x ∘ σ) atTop (𝓝 p) ∧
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
                    (∀ σ' : ℕ → ℕ, StrictMono σ' →
                      ∃ z : ℕ → X, Tendsto z atTop (𝓝 0) ∧
                        ∀ᶠ n in atTop, z n ∈ W ∧ q (α (z n)) = u (x (σ (σ' n))) ∧
                          θ (q (α (z n))) = ((x (σ (σ' n))).1.val, (x (σ (σ' n))).2)) ∧
                    ∀ s a b : ℝ, a ≤ p.1.val + s - 1 → p.1.val + s + 1 ≤ b →
                      ∀ z ∈ W, (θ (q (α z))).1 + s ∈ Set.Ioo a b ∧
                        |(θ (q (α z))).1 + s - (p.1.val + s)| ≤ 2 := one_physical_limit_works_after_every_further_translation_and_selection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLimitWorksAfterEveryFurtherTranslationAndSelection
