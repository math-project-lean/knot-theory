import KnotHolonomy.ProofExecution20261113.OriginalTheSameCenteredSamplesReadThroughTheFullRegularWindow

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
open OriginalTheSameCenteredSamplesReadThroughTheFullRegularWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameOpenReadKeepsEveryTranslatedSampleInsideTheSlab

universe u

theorem the_same_open_read_keeps_every_translated_sample_inside_the_slab :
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
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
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
          ∀ H : Set M, IsOpen H → base i ∈ H →
          ∀ (θ : P → ℝ) (l : ℝ), (∀ p, p.val ∈ H → |θ p - l| < 1 / 2) →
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
                α '' W ⊆ D ∧ (∀ z ∈ W, (q (α z)).val ∈ H) ∧
                (∀ (Y : Type) [TopologicalSpace Y] (X₀ : Type) (ι : X₀ → Y)
                  (m : Y → M) (p : Y), m p = base i → ContinuousAt m p →
                  ∀ u : X₀ → P, (∀ x, (u x).val = m (ι x)) →
                  ∀ F : ℕ → P → Model 4,
                    let χ := fun n => F n ∘ q ∘ α
                    let proj₀' := fun n => F n ∘ u
                    (∃ H' : Set Y, IsOpen H' ∧ p ∈ H' ∧
                      ∀ x, ι x ∈ H' →
                        ∃ z ∈ W, q (α z) = u x ∧ ∀ n, proj₀' n x = χ n z) ∧
                    ∀ x : ℕ → X₀, Tendsto (ι ∘ x) atTop (𝓝 p) →
                      ∃ z : ℕ → X, Tendsto z atTop (𝓝 0) ∧
                        ∀ᶠ n in atTop, z n ∈ W ∧ q (α (z n)) = u (x n) ∧
                          ∀ k, proj₀' k (x n) = χ k (z n)) ∧
                ∀ s a b : ℝ, a ≤ l + s - 1 → l + s + 1 ≤ b →
                  ∀ z ∈ W, θ (q (α z)) + s ∈ Set.Ioo a b ∧
                    |θ (q (α z)) + s - (l + s)| ≤ 2 := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C base ctr valid _proj M X hG hν i L t R α haxis hvalid ht hα hball
    D q₀ q hq₀ hq T hT hzero Z₀ hsource r hr H hH hb θ l hθ
  let T' := T ∩ Metric.ball (0 : X) r
  have hT' : IsOpen T' := hT.inter Metric.isOpen_ball
  have hzero' : (0 : X) ∈ T' := ⟨hzero, Metric.mem_ball_self hr⟩
  have hsource' : ∀ z ∈ T', α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z₀) :=
    fun z hz => hsource z hz.1
  obtain ⟨split, he, hnull, ρ, hρ, hUT, hv, hw, hvw, hwu, hreg, hsing,
      hμv, hμw, himage, hin, samples⟩ :=
    the_same_centered_samples_read_through_the_full_regular_window
      S hG hν i L t R α haxis hvalid ht hα hball q₀ q hq₀ hq
      T' hT' hzero' hsource' H hH hb
  refine ⟨split, ?_⟩
  intro Z
  refine ⟨he, hnull, ρ, hρ, ?_⟩
  intro U V W
  refine ⟨fun _ hz => (hUT hz).1, fun _ hz => (hUT hz).2,
    hv, hw, hvw, hwu, hreg, hsing, hμv, hμw, himage, hin, samples, ?_⟩
  intro s a b ha hb' z hz
  have htight := hθ (q (α z)) (hin z hz)
  have htranslated : |θ (q (α z)) + s - (l + s)| < 1 / 2 := by
    rw [add_sub_add_right_eq_sub]
    exact htight
  obtain ⟨hlo, hhi⟩ := abs_lt.mp htranslated
  refine ⟨⟨?_, ?_⟩, htranslated.le.trans (by norm_num)⟩
  · linarith only [ha, hlo]
  · linarith only [hb', hhi]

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
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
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
          ∀ H : Set M, IsOpen H → base i ∈ H →
          ∀ (θ : P → ℝ) (l : ℝ), (∀ p, p.val ∈ H → |θ p - l| < 1 / 2) →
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
                α '' W ⊆ D ∧ (∀ z ∈ W, (q (α z)).val ∈ H) ∧
                (∀ (Y : Type) [TopologicalSpace Y] (X₀ : Type) (ι : X₀ → Y)
                  (m : Y → M) (p : Y), m p = base i → ContinuousAt m p →
                  ∀ u : X₀ → P, (∀ x, (u x).val = m (ι x)) →
                  ∀ F : ℕ → P → Model 4,
                    let χ := fun n => F n ∘ q ∘ α
                    let proj₀' := fun n => F n ∘ u
                    (∃ H' : Set Y, IsOpen H' ∧ p ∈ H' ∧
                      ∀ x, ι x ∈ H' →
                        ∃ z ∈ W, q (α z) = u x ∧ ∀ n, proj₀' n x = χ n z) ∧
                    ∀ x : ℕ → X₀, Tendsto (ι ∘ x) atTop (𝓝 p) →
                      ∃ z : ℕ → X, Tendsto z atTop (𝓝 0) ∧
                        ∀ᶠ n in atTop, z n ∈ W ∧ q (α (z n)) = u (x n) ∧
                          ∀ k, proj₀' k (x n) = χ k (z n)) ∧
                ∀ s a b : ℝ, a ≤ l + s - 1 → l + s + 1 ≤ b →
                  ∀ z ∈ W, θ (q (α z)) + s ∈ Set.Ioo a b ∧
                    |θ (q (α z)) + s - (l + s)| ≤ 2 := the_same_open_read_keeps_every_translated_sample_inside_the_slab.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameOpenReadKeepsEveryTranslatedSampleInsideTheSlab
