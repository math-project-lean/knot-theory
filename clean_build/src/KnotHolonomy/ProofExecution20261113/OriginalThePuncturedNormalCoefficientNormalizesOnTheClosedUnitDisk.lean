import KnotHolonomy.ProofExecution20261113.OriginalThePuncturedNormalCoefficientSplitsOverTheActualBaseCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

open Set Filter Function MeasureTheory
open scoped _root_.Topology ENNReal MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalThePuncturedNormalCoefficientSplitsOverTheActualBaseCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalThePuncturedNormalCoefficientNormalizesOnTheClosedUnitDisk

private theorem dilation_embedding (R : ℝ) (hR : 0 < R) :
    MeasurableEmbedding (fun x : Model 2 × ℂ => (x.1, R⁻¹ • x.2)) := by
  let e : ℂ ≃ₜ ℂ :=
    { toFun := fun z => R⁻¹ • z
      invFun := fun z => R • z
      left_inv := by
        intro z
        change R • R⁻¹ • z = z
        rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      right_inv := by
        intro z
        change R⁻¹ • R • z = z
        rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      continuous_toFun := (continuous_id : Continuous (id : ℂ → ℂ)).const_smul (R⁻¹)
      continuous_invFun := (continuous_id : Continuous (id : ℂ → ℂ)).const_smul R }
  change MeasurableEmbedding (Prod.map (id : Model 2 → Model 2) e)
  exact MeasurableEmbedding.id.prodMap e.measurableEmbedding

private theorem dilation_measure
    (R : ℝ) (hR : 0 < R) :
    let μ := (volume : Measure (Model 2)).prod (volume : Measure ℂ)
    let σ := fun x : Model 2 × ℂ => (x.1, R⁻¹ • x.2)
    MeasurePreserving σ μ (ENNReal.ofReal (R ^ 2) • μ) := by
  intro μ σ
  let f := fun z : ℂ => R⁻¹ • z
  have hf : Measurable f := ((continuous_id : Continuous (id : ℂ → ℂ)).const_smul (R⁻¹)).measurable
  have hmap : (volume : Measure ℂ).map f =
      ENNReal.ofReal (R ^ 2) • (volume : Measure ℂ) := by
    have hi : R⁻¹ ≠ 0 := inv_ne_zero hR.ne'
    have hc := Measure.map_addHaar_smul (volume : Measure ℂ) hi
    rw [Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg R)] at hc
    exact hc
  refine ⟨(dilation_embedding R hR).measurable, ?_⟩
  change ((volume : Measure (Model 2)).prod (volume : Measure ℂ)).map
    (Prod.map (id : Model 2 → Model 2) f) = _
  rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id, hmap,
    Measure.prod_smul_right]

private theorem dilation_region
    (B : Set (Model 2)) (R : ℝ) (hR : 0 < R) :
    let P := B ×ˢ Metric.closedBall (0 : ℂ) 1
    let Q := B ×ˢ Metric.closedBall (0 : ℂ) R
    let σ := fun x : Model 2 × ℂ => (x.1, R⁻¹ • x.2)
    σ ⁻¹' P = Q := by
  intro P Q σ
  ext x
  change (x.1 ∈ B ∧ R⁻¹ • x.2 ∈ Metric.closedBall (0 : ℂ) 1) ↔
    (x.1 ∈ B ∧ x.2 ∈ Metric.closedBall (0 : ℂ) R)
  rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_zero_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR, mul_one]

private theorem restrict_dilation
    (B : Set (Model 2)) (R : ℝ) (hR : 0 < R) :
    let μ := (volume : Measure (Model 2)).prod (volume : Measure ℂ)
    let P := B ×ˢ Metric.closedBall (0 : ℂ) 1
    let Q := B ×ˢ Metric.closedBall (0 : ℂ) R
    let σ := fun x : Model 2 × ℂ => (x.1, R⁻¹ • x.2)
    MeasurePreserving σ (μ.restrict Q) (ENNReal.ofReal (R ^ 2) • μ.restrict P) := by
  intro μ P Q σ
  have hm : MeasurePreserving σ μ (ENNReal.ofReal (R ^ 2) • μ) :=
    dilation_measure R hR
  have he : MeasurableEmbedding σ := dilation_embedding R hR
  have hp : σ ⁻¹' P = Q := dilation_region B R hR
  have ht := hm.restrict_preimage_emb he P
  rw [hp, Measure.restrict_smul] at ht
  exact ht

private theorem scale_weight
    (ν : Measure (Model 2 × ℂ)) (a : ℝ) (ha : 0 < a)
    (g : Model 2 × ℂ → ℝ) :
    (Integrable g (ENNReal.ofReal a • ν) ↔ Integrable (fun x => a * g x) ν) ∧
    (∫ x, g x ∂(ENNReal.ofReal a • ν)) = (∫ x, a * g x ∂ν) := by
  have hn : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hμ : Integrable g (ENNReal.ofReal a • ν) ↔ Integrable g ν :=
    integrable_smul_measure hn ENNReal.ofReal_ne_top
  have hg : Integrable (fun x => a * g x) ν ↔ Integrable g ν :=
    integrable_fun_smul_iff ha.ne' g
  refine ⟨hμ.trans hg.symm, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul, integral_const_mul]

private theorem scale_integral
    (μ : Measure (Model 2 × ℂ)) (P Q : Set (Model 2 × ℂ))
    (R : ℝ) (hR : 0 < R)
    (σ τ : Model 2 × ℂ → Model 2 × ℂ)
    (he : MeasurableEmbedding σ) (hi : LeftInverse τ σ)
    (hm : MeasurePreserving σ (μ.restrict Q) (ENNReal.ofReal (R ^ 2) • μ.restrict P))
    (H : Model 2 × ℂ → ℝ) :
    (IntegrableOn H Q μ ↔ IntegrableOn (fun x => R ^ 2 * H (τ x)) P μ) ∧
    (∫ x in Q, H x ∂μ) = (∫ x in P, R ^ 2 * H (τ x) ∂μ) := by
  let g := fun x => H (τ x)
  have hcomp : g ∘ σ = H := by
    funext x
    change H (τ (σ x)) = H x
    rw [hi x]
  have h₁ : Integrable (g ∘ σ) (μ.restrict Q) ↔
      Integrable g (ENNReal.ofReal (R ^ 2) • μ.restrict P) :=
    hm.integrable_comp_emb he
  have h₂ : (∫ x in Q, (g ∘ σ) x ∂μ) =
      (∫ x, g x ∂(ENNReal.ofReal (R ^ 2) • μ.restrict P)) :=
    hm.integral_comp he g
  rw [hcomp] at h₁ h₂
  obtain ⟨hi', ht⟩ := scale_weight (μ.restrict P) (R ^ 2) (pow_pos hR 2) g
  exact ⟨h₁.trans hi', h₂.trans ht⟩

private theorem scale_both
    (μ : Measure (Model 2 × ℂ)) (P Q : Set (Model 2 × ℂ))
    (R : ℝ) (hR : 0 < R)
    (σ τ : Model 2 × ℂ → Model 2 × ℂ)
    (he : MeasurableEmbedding σ) (hi : LeftInverse τ σ)
    (hm : MeasurePreserving σ (μ.restrict Q) (ENNReal.ofReal (R ^ 2) • μ.restrict P))
    (H : Model 2 × ℂ → ℝ) :
    let f := fun x => R ^ 2 * H (τ x)
    (IntegrableOn H Q μ ↔ IntegrableOn f P μ) ∧
    (IntegrableOn (fun x => |H x|) Q μ ↔ IntegrableOn (fun x => |f x|) P μ) ∧
    (∫ x in Q, H x ∂μ) = (∫ x in P, f x ∂μ) ∧
    (∫ x in Q, |H x| ∂μ) = (∫ x in P, |f x| ∂μ) := by
  intro f
  obtain ⟨hs, ht⟩ := scale_integral μ P Q R hR σ τ he hi hm H
  obtain ⟨ha, hb⟩ := scale_integral μ P Q R hR σ τ he hi hm (fun x => |H x|)
  have hf : (fun x => |f x|) = fun x => R ^ 2 * |H (τ x)| := by
    funext x
    change |R ^ 2 * H (τ x)| = _
    rw [abs_mul, abs_of_nonneg (sq_nonneg R)]
  rw [hf]
  exact ⟨hs, ha, ht, hb⟩

private theorem coefficient_on_disk
    (R : ℝ) (hR : 0 < R)
    (omega : ℝ) (ψ₀ : ℝ → ℝ) (F₀ : Model 2 → ℝ) :
    let τ := fun x : Model 2 × ℂ => (x.1, R • x.2)
    let H := fun x : Model 2 × ℂ =>
      omega / (4 * Real.pi ^ 2) * (deriv ψ₀ ‖x.2‖ / ‖x.2‖) * F₀ x.1
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let F := fun x : Model 2 × ℂ => F₀ x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    (fun x => R ^ 2 * H (τ x)) = F := by
  intro τ H k F
  funext x
  change R ^ 2 * (omega / (4 * Real.pi ^ 2) *
    (deriv ψ₀ ‖R • x.2‖ / ‖R • x.2‖) * F₀ x.1) =
      F₀ x.1 * omega / (4 * Real.pi ^ 2) *
        (R ^ 2 * (deriv ψ₀ (R * ‖x.2‖) / (R * ‖x.2‖)))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  ring

private theorem normalized_measures
    (B : Set (Model 2)) (D : Set ℂ) (F : Model 2 × ℂ → ℝ) :
    let μ := (volume : Measure (Model 2)).prod (volume : Measure ℂ)
    let ν := (volume.restrict B).prod (volume.restrict D)
    let P := B ×ˢ D
    (IntegrableOn F P μ ↔ Integrable F ν) ∧
    (IntegrableOn (fun x => |F x|) P μ ↔ Integrable (fun x => |F x|) ν) ∧
    (∫ x in P, F x ∂μ) = (∫ x, F x ∂ν) ∧
    (∫ x in P, |F x| ∂μ) = (∫ x, |F x| ∂ν) := by
  intro μ ν P
  have h : ν = μ.restrict P := by
    unfold ν μ P
    rw [Measure.prod_restrict]
  rw [h]
  exact ⟨Iff.rfl, Iff.rfl, rfl, rfl⟩

private theorem compose_transfers
    (A : Set (Model 4)) (P Q : Set (Model 2 × ℂ)) (μ : Measure (Model 2 × ℂ))
    (c a : Model 4 → ℝ) (H F : Model 2 × ℂ → ℝ)
    (hi : IntegrableOn c A ↔ IntegrableOn H Q μ)
    (ha : IntegrableOn a A ↔ IntegrableOn (fun x => |H x|) Q μ)
    (hs : (∫ z in A, c z) = (∫ x in Q, H x ∂μ))
    (ht : (∫ z in A, a z) = (∫ x in Q, |H x| ∂μ))
    (h : (IntegrableOn H Q μ ↔ IntegrableOn F P μ) ∧
      (IntegrableOn (fun x => |H x|) Q μ ↔ IntegrableOn (fun x => |F x|) P μ) ∧
      (∫ x in Q, H x ∂μ) = (∫ x in P, F x ∂μ) ∧
      (∫ x in Q, |H x| ∂μ) = (∫ x in P, |F x| ∂μ)) :
    (IntegrableOn c A ↔ IntegrableOn F P μ) ∧
    (IntegrableOn a A ↔ IntegrableOn (fun x => |F x|) P μ) ∧
    (∫ z in A, c z) = (∫ x in P, F x ∂μ) ∧
    (∫ z in A, a z) = (∫ x in P, |F x| ∂μ) := by
  obtain ⟨hi', ha', hs', ht'⟩ := h
  exact ⟨hi.trans hi', ha.trans ha', hs.trans hs', ht.trans ht'⟩

theorem the_punctured_normal_coefficient_normalizes_on_the_closed_unit_disk :
  ∀ {K : Representative} (d : ImmersedDisk K)
    (B : Set (Model 2)) (R : ℝ),
    MeasurableSet B → 0 < R →
    let A := {z : Model 4 | baseCoordinates z ∈ B ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let μ := (volume : Measure (Model 2)).prod (volume : Measure ℂ)
    let P := B ×ˢ Metric.closedBall (0 : ℂ) 1
    let Q := B ×ˢ Metric.closedBall (0 : ℂ) R
    let σ := fun x : Model 2 × ℂ => (x.1, R⁻¹ • x.2)
    let τ := fun x : Model 2 × ℂ => (x.1, R • x.2)
    MeasurableSet A ∧ MeasurableSet P ∧
    MeasurePreserving σ (μ.restrict Q) (ENNReal.ofReal (R ^ 2) • μ.restrict P) ∧
    (let p := fun z : Model 4 => (baseCoordinates z, R⁻¹ • (⟨z 2,z 3⟩ : ℂ))
     MeasurePreserving p (volume.restrict A) (ENNReal.ofReal (R ^ 2) • μ.restrict P) ∧
     MeasurableEmbedding p) ∧
    (∀ H : Model 2 × ℂ → ℝ,
      let f := fun x => R ^ 2 * H (τ x)
      (IntegrableOn H Q μ ↔ IntegrableOn f P μ) ∧
      (IntegrableOn (fun x => |H x|) Q μ ↔ IntegrableOn (fun x => |f x|) P μ) ∧
      (∫ x in Q, H x ∂μ) = (∫ x in P, f x ∂μ) ∧
      (∫ x in Q, |H x| ∂μ) = (∫ x in P, |f x| ∂μ)) ∧
    ∀ (omega : ℝ) (ψ₀ : ℝ → ℝ) (F₀ : Model 2 → ℝ),
    let c := fun z : Model 4 =>
      omega / (4 * Real.pi ^ 2) * (deriv ψ₀ (normalRadius z) / normalRadius z) *
        F₀ (baseCoordinates z)
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let F := fun x : Model 2 × ℂ => F₀ x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    (IntegrableOn c A ↔ IntegrableOn F P μ) ∧
    (IntegrableOn (fun z => |c z|) A ↔ IntegrableOn (fun x => |F x|) P μ) ∧
    (∫ z in A, c z) = (∫ x in P, F x ∂μ) ∧
    (∫ z in A, |c z|) = (∫ x in P, |F x| ∂μ) ∧
    (let δ := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) 1)
     let ν := (volume.restrict B).prod δ
     (IntegrableOn c A ↔ Integrable F ν) ∧
     (IntegrableOn (fun z => |c z|) A ↔ Integrable (fun x => |F x|) ν) ∧
     (∫ z in A, c z) = (∫ x, F x ∂ν) ∧
     (∫ z in A, |c z|) = (∫ x, |F x| ∂ν)) ∧
    (∀ (G T : Model 2 → ℝ),
      (∀ x ∈ B, F₀ x = G x * Real.sign (T x)) →
      (∀ x ∈ B, T x ≠ 0) →
      let b := fun z : Model 4 =>
        omega / (4 * Real.pi ^ 2) * (deriv ψ₀ (normalRadius z) / normalRadius z) *
          G (baseCoordinates z)
      let ε := fun z : Model 4 => Real.sign (T (baseCoordinates z))
      EqOn (fun z => b z * ε z) c A ∧
      EqOn (fun z => |b z|) (fun z => |c z|) A ∧
      (IntegrableOn (fun z => b z * ε z) A ↔ IntegrableOn F P μ) ∧
      (IntegrableOn (fun z => |b z|) A ↔ IntegrableOn (fun x => |F x|) P μ) ∧
      (∫ z in A, b z * ε z) = (∫ x in P, F x ∂μ) ∧
      (∫ z in A, |b z|) = (∫ x in P, |F x| ∂μ)) ∧
    ∀ (j J : Model 4 → ℝ),
      (∀ z ∈ A, j z * |J z| = c z) →
      (IntegrableOn (fun z => j z * |J z|) A ↔ IntegrableOn F P μ) ∧
      (IntegrableOn (fun z => |j z| * |J z|) A ↔
        IntegrableOn (fun x => |F x|) P μ) ∧
      (∫ z in A, j z * |J z|) = (∫ x in P, F x ∂μ) ∧
      (∫ z in A, |j z| * |J z|) = (∫ x in P, |F x| ∂μ) := by
  intro K d B R hB hR A μ P Q σ τ
  obtain ⟨hA, _, _, hcoord, hsplit⟩ :=
    the_punctured_normal_coefficient_splits_over_the_actual_base_coordinates d B R hB hR
  have hP : MeasurableSet P := hB.prod Metric.isClosed_closedBall.measurableSet
  have he : MeasurableEmbedding σ := dilation_embedding R hR
  have hinv : LeftInverse τ σ := by
    intro x
    change (x.1, R • R⁻¹ • x.2) = x
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hm : MeasurePreserving σ (μ.restrict Q) (ENNReal.ofReal (R ^ 2) • μ.restrict P) :=
    restrict_dilation B R hR
  have hscale := scale_both μ P Q R hR σ τ he hinv hm
  obtain ⟨e, hecoord, _, _, hp, _⟩ := hcoord
  have hproject :
      let p := fun z : Model 4 => (baseCoordinates z, R⁻¹ • (⟨z 2,z 3⟩ : ℂ))
      MeasurePreserving p (volume.restrict A) (ENNReal.ofReal (R ^ 2) • μ.restrict P) ∧
      MeasurableEmbedding p := by
    intro p
    have hpσ : p = σ ∘ e := by
      funext z
      change (baseCoordinates z, R⁻¹ • (⟨z 2,z 3⟩ : ℂ)) =
        ((e z).1, R⁻¹ • (e z).2)
      rw [(hecoord z).1, (hecoord z).2.1]
    rw [hpσ]
    exact ⟨hm.comp hp, he.comp e.toHomeomorph.measurableEmbedding⟩
  refine ⟨hA, hP, hm, hproject, hscale, ?_⟩
  intro omega ψ₀ F₀ c k F
  let H := fun x : Model 2 × ℂ =>
    omega / (4 * Real.pi ^ 2) * (deriv ψ₀ ‖x.2‖ / ‖x.2‖) * F₀ x.1
  have hF : (fun x => R ^ 2 * H (τ x)) = F :=
    coefficient_on_disk R hR omega ψ₀ F₀
  have hnorm :
      (IntegrableOn H Q μ ↔ IntegrableOn F P μ) ∧
      (IntegrableOn (fun x => |H x|) Q μ ↔ IntegrableOn (fun x => |F x|) P μ) ∧
      (∫ x in Q, H x ∂μ) = (∫ x in P, F x ∂μ) ∧
      (∫ x in Q, |H x| ∂μ) = (∫ x in P, |F x| ∂μ) := by
    rw [← hF]
    exact hscale H
  obtain ⟨hi, ha, hs, ht, horient, hchart⟩ := hsplit omega ψ₀ F₀
  obtain ⟨hi', ha', hs', ht'⟩ :=
    compose_transfers A P Q μ c (fun z => |c z|) H F hi ha hs ht hnorm
  refine ⟨hi', ha', hs', ht', ?_, ?_, ?_⟩
  · intro δ ν
    obtain ⟨hiν, haν, hsν, htν⟩ :=
      normalized_measures B (Metric.closedBall (0 : ℂ) 1) F
    exact ⟨hi'.trans hiν, ha'.trans haν, hs'.trans hsν, ht'.trans htν⟩
  · intro G T hG hT b ε
    obtain ⟨heq, habs, h₁, h₂, h₃, h₄⟩ := horient G T hG hT
    exact ⟨heq, habs, compose_transfers A P Q μ (fun z => b z * ε z)
      (fun z => |b z|) H F h₁ h₂ h₃ h₄ hnorm⟩
  · intro j J hj
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hchart j J hj
    exact compose_transfers A P Q μ (fun z => j z * |J z|)
      (fun z => |j z| * |J z|) H F h₁ h₂ h₃ h₄ hnorm

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K)
    (B : Set (Model 2)) (R : ℝ),
    MeasurableSet B → 0 < R →
    let A := {z : Model 4 | baseCoordinates z ∈ B ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let μ := (volume : Measure (Model 2)).prod (volume : Measure ℂ)
    let P := B ×ˢ Metric.closedBall (0 : ℂ) 1
    let Q := B ×ˢ Metric.closedBall (0 : ℂ) R
    let σ := fun x : Model 2 × ℂ => (x.1, R⁻¹ • x.2)
    let τ := fun x : Model 2 × ℂ => (x.1, R • x.2)
    MeasurableSet A ∧ MeasurableSet P ∧
    MeasurePreserving σ (μ.restrict Q) (ENNReal.ofReal (R ^ 2) • μ.restrict P) ∧
    (let p := fun z : Model 4 => (baseCoordinates z, R⁻¹ • (⟨z 2,z 3⟩ : ℂ))
     MeasurePreserving p (volume.restrict A) (ENNReal.ofReal (R ^ 2) • μ.restrict P) ∧
     MeasurableEmbedding p) ∧
    (∀ H : Model 2 × ℂ → ℝ,
      let f := fun x => R ^ 2 * H (τ x)
      (IntegrableOn H Q μ ↔ IntegrableOn f P μ) ∧
      (IntegrableOn (fun x => |H x|) Q μ ↔ IntegrableOn (fun x => |f x|) P μ) ∧
      (∫ x in Q, H x ∂μ) = (∫ x in P, f x ∂μ) ∧
      (∫ x in Q, |H x| ∂μ) = (∫ x in P, |f x| ∂μ)) ∧
    ∀ (omega : ℝ) (ψ₀ : ℝ → ℝ) (F₀ : Model 2 → ℝ),
    let c := fun z : Model 4 =>
      omega / (4 * Real.pi ^ 2) * (deriv ψ₀ (normalRadius z) / normalRadius z) *
        F₀ (baseCoordinates z)
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let F := fun x : Model 2 × ℂ => F₀ x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    (IntegrableOn c A ↔ IntegrableOn F P μ) ∧
    (IntegrableOn (fun z => |c z|) A ↔ IntegrableOn (fun x => |F x|) P μ) ∧
    (∫ z in A, c z) = (∫ x in P, F x ∂μ) ∧
    (∫ z in A, |c z|) = (∫ x in P, |F x| ∂μ) ∧
    (let δ := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) 1)
     let ν := (volume.restrict B).prod δ
     (IntegrableOn c A ↔ Integrable F ν) ∧
     (IntegrableOn (fun z => |c z|) A ↔ Integrable (fun x => |F x|) ν) ∧
     (∫ z in A, c z) = (∫ x, F x ∂ν) ∧
     (∫ z in A, |c z|) = (∫ x, |F x| ∂ν)) ∧
    (∀ (G T : Model 2 → ℝ),
      (∀ x ∈ B, F₀ x = G x * Real.sign (T x)) →
      (∀ x ∈ B, T x ≠ 0) →
      let b := fun z : Model 4 =>
        omega / (4 * Real.pi ^ 2) * (deriv ψ₀ (normalRadius z) / normalRadius z) *
          G (baseCoordinates z)
      let ε := fun z : Model 4 => Real.sign (T (baseCoordinates z))
      EqOn (fun z => b z * ε z) c A ∧
      EqOn (fun z => |b z|) (fun z => |c z|) A ∧
      (IntegrableOn (fun z => b z * ε z) A ↔ IntegrableOn F P μ) ∧
      (IntegrableOn (fun z => |b z|) A ↔ IntegrableOn (fun x => |F x|) P μ) ∧
      (∫ z in A, b z * ε z) = (∫ x in P, F x ∂μ) ∧
      (∫ z in A, |b z|) = (∫ x in P, |F x| ∂μ)) ∧
    ∀ (j J : Model 4 → ℝ),
      (∀ z ∈ A, j z * |J z| = c z) →
      (IntegrableOn (fun z => j z * |J z|) A ↔ IntegrableOn F P μ) ∧
      (IntegrableOn (fun z => |j z| * |J z|) A ↔
        IntegrableOn (fun x => |F x|) P μ) ∧
      (∫ z in A, j z * |J z|) = (∫ x in P, F x ∂μ) ∧
      (∫ z in A, |j z| * |J z|) = (∫ x in P, |F x| ∂μ) := the_punctured_normal_coefficient_normalizes_on_the_closed_unit_disk

end KnotHolonomy.ProofExecution20261113.OriginalThePuncturedNormalCoefficientNormalizesOnTheClosedUnitDisk
