import KnotHolonomy.ProofExecution20261113.OriginalModelFourSplitsOverTheProperSource
import KnotHolonomy.FullContracts20261013.ASDGeometry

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
open OriginalModelFourSplitsOverTheProperSource

namespace KnotHolonomy.ProofExecution20261113.OriginalThePuncturedNormalCoefficientSplitsOverTheActualBaseCoordinates

private theorem coordinates
    (e : Model 4 ≃L[ℝ] Model 2 × ℂ)
    (he : ∀ z, e z = (WithLp.toLp 2 ![z 0,z 1], ⟨z 2,z 3⟩)) :
    (∀ z, (e z).1 = baseCoordinates z ∧ (e z).2 = ⟨z 2,z 3⟩ ∧
      ‖(e z).2‖ = normalRadius z) ∧
    (∀ x, baseCoordinates (e.symm x) = x.1 ∧ normalRadius (e.symm x) = ‖x.2‖) := by
  have hs : ∀ z, (e z).1 = baseCoordinates z ∧ (e z).2 = ⟨z 2,z 3⟩ ∧
      ‖(e z).2‖ = normalRadius z := by
    intro z
    rw [he z]
    refine ⟨?_, rfl, ?_⟩
    · ext i
      fin_cases i <;>
        norm_num [baseCoordinates, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    · change ‖(⟨z 2,z 3⟩ : ℂ)‖ = normalRadius z
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [normalRadius, pow_two]
  refine ⟨hs, ?_⟩
  intro x
  have h := hs (e.symm x)
  rw [e.apply_symm_apply] at h
  exact ⟨h.1.symm, h.2.2.symm⟩

private theorem split_region
    (e : Model 4 ≃L[ℝ] Model 2 × ℂ)
    (hs : ∀ z, (e z).1 = baseCoordinates z ∧ (e z).2 = ⟨z 2,z 3⟩ ∧
      ‖(e z).2‖ = normalRadius z)
    (B : Set (Model 2)) (R : ℝ) (hB : MeasurableSet B) :
    let A := {z : Model 4 | baseCoordinates z ∈ B ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let D := Metric.closedBall (0 : ℂ) R
    let Q := B ×ˢ (D \ {0})
    MeasurableSet A ∧ A = e ⁻¹' Q ∧
    Q =ᵐ[(volume : Measure (Model 2)).prod (volume : Measure ℂ)] (B ×ˢ D) := by
  intro A D Q
  have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hQ : MeasurableSet Q := hB.prod (hD.diff (measurableSet_singleton _))
  have hA : A = e ⁻¹' Q := by
    ext z
    change (baseCoordinates z ∈ B ∧ 0 < normalRadius z ∧ normalRadius z ≤ R) ↔
      ((e z).1 ∈ B ∧ (e z).2 ∈ D ∧ (e z).2 ∉ ({0} : Set ℂ))
    rw [← (hs z).2.2, (hs z).1]
    simp only [D, Metric.mem_closedBall, dist_zero_right, norm_pos_iff,
      mem_singleton_iff]
    exact and_congr_right fun _ => and_comm
  have hnull : D \ {0} =ᵐ[(volume : Measure ℂ)] D := by
    filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
    exact propext (show z ∈ D \ {0} ↔ z ∈ D by simp [hz])
  refine ⟨?_, hA, Measure.set_prod_ae_eq (EventuallyEq.refl _ _) hnull⟩
  rw [hA]
  exact hQ.preimage e.continuous.measurable

private theorem split_measure
    (e : Model 4 ≃L[ℝ] Model 2 × ℂ)
    (μ : Measure (Model 2 × ℂ)) (hv : MeasurePreserving e volume μ)
    (A : Set (Model 4)) (P Q : Set (Model 2 × ℂ))
    (hA : A = e ⁻¹' Q) (hQ : Q =ᵐ[μ] P) :
    MeasurePreserving e (volume.restrict A) (μ.restrict P) ∧
    (∀ H : Model 4 → ℝ,
      (IntegrableOn H A ↔ IntegrableOn (fun x => H (e.symm x)) P μ) ∧
      (∫ z in A, H z) = (∫ x in P, H (e.symm x) ∂μ)) := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have h : MeasurePreserving e (volume.restrict A) (μ.restrict P) := by
    rw [hA, ← Measure.restrict_congr_set hQ]
    exact hv.restrict_preimage_emb he Q
  refine ⟨h, ?_⟩
  intro H
  let g := fun x => H (e.symm x)
  have hg : g ∘ e = H := by
    funext z
    simp only [comp_apply, g, e.symm_apply_apply]
  have hi : Integrable (g ∘ e) (volume.restrict A) ↔ Integrable g (μ.restrict P) :=
    h.integrable_comp_emb he
  have hint : (∫ z in A, (g ∘ e) z) = ∫ x in P, g x ∂μ :=
    h.integral_comp he g
  rw [hg] at hi hint
  exact ⟨hi, hint⟩

private theorem axis_null
    (e : Model 4 ≃L[ℝ] Model 2 × ℂ)
    (hs : ∀ z, (e z).1 = baseCoordinates z ∧ (e z).2 = ⟨z 2,z 3⟩ ∧
      ‖(e z).2‖ = normalRadius z)
    (hv : MeasurePreserving e volume
      ((volume : Measure (Model 2)).prod (volume : Measure ℂ)))
    (B : Set (Model 2)) (R : ℝ)
    (hA : {z : Model 4 | baseCoordinates z ∈ B ∧
      0 < normalRadius z ∧ normalRadius z ≤ R} =
      e ⁻¹' (B ×ˢ (Metric.closedBall (0 : ℂ) R \ {0})))
    (hQ : B ×ˢ (Metric.closedBall (0 : ℂ) R \ {0}) =ᵐ[
      (volume : Measure (Model 2)).prod (volume : Measure ℂ)]
      (B ×ˢ Metric.closedBall (0 : ℂ) R)) :
    {z : Model 4 | baseCoordinates z ∈ B ∧
      0 < normalRadius z ∧ normalRadius z ≤ R} =ᵐ[volume]
    {z : Model 4 | baseCoordinates z ∈ B ∧ normalRadius z ≤ R} := by
  have hfull : {z : Model 4 | baseCoordinates z ∈ B ∧ normalRadius z ≤ R} =
      e ⁻¹' (B ×ˢ Metric.closedBall (0 : ℂ) R) := by
    ext z
    change (baseCoordinates z ∈ B ∧ normalRadius z ≤ R) ↔
      ((e z).1 ∈ B ∧ (e z).2 ∈ Metric.closedBall (0 : ℂ) R)
    rw [Metric.mem_closedBall, dist_zero_right, (hs z).1, (hs z).2.2]
  rw [hA, hfull]
  exact hv.quasiMeasurePreserving.preimage_ae_eq hQ

private theorem transfer_density
    (e : Model 4 ≃L[ℝ] Model 2 × ℂ)
    (A : Set (Model 4)) (μ : Measure (Model 2 × ℂ)) (P : Set (Model 2 × ℂ))
    (ht : ∀ H : Model 4 → ℝ,
      (IntegrableOn H A ↔ IntegrableOn (fun x => H (e.symm x)) P μ) ∧
      (∫ z in A, H z) = (∫ x in P, H (e.symm x) ∂μ))
    (c : Model 4 → ℝ) (F : Model 2 × ℂ → ℝ)
    (hc : ∀ x, c (e.symm x) = F x) :
    (IntegrableOn c A ↔ IntegrableOn F P μ) ∧
    (IntegrableOn (fun z => |c z|) A ↔ IntegrableOn (fun x => |F x|) P μ) ∧
    (∫ z in A, c z) = (∫ x in P, F x ∂μ) ∧
    (∫ z in A, |c z|) = (∫ x in P, |F x| ∂μ) := by
  have h := ht c
  have ha := ht (fun z => |c z|)
  have he : (fun x => c (e.symm x)) = F := funext hc
  have hab : (fun x => |c (e.symm x)|) = fun x => |F x| := by
    funext x
    rw [hc]
  rw [he] at h
  rw [hab] at ha
  exact ⟨h.1, ha.1, h.2, ha.2⟩

private theorem transfer_chart
    (A : Set (Model 4)) (μ : Measure (Model 2 × ℂ)) (P : Set (Model 2 × ℂ))
    (hA : MeasurableSet A) (c : Model 4 → ℝ) (F : Model 2 × ℂ → ℝ)
    (hi : IntegrableOn c A ↔ IntegrableOn F P μ)
    (ha : IntegrableOn (fun z => |c z|) A ↔ IntegrableOn (fun x => |F x|) P μ)
    (hs : (∫ z in A, c z) = (∫ x in P, F x ∂μ))
    (ht : (∫ z in A, |c z|) = (∫ x in P, |F x| ∂μ))
    (j J : Model 4 → ℝ)
    (hj : ∀ z ∈ A, j z * |J z| = c z) :
    (IntegrableOn (fun z => j z * |J z|) A ↔ IntegrableOn F P μ) ∧
    (IntegrableOn (fun z => |j z| * |J z|) A ↔
      IntegrableOn (fun x => |F x|) P μ) ∧
    (∫ z in A, j z * |J z|) = (∫ x in P, F x ∂μ) ∧
    (∫ z in A, |j z| * |J z|) = (∫ x in P, |F x| ∂μ) := by
  have he : EqOn (fun z => j z * |J z|) c A := hj
  have he' : EqOn (fun z => |j z| * |J z|) (fun z => |c z|) A := by
    intro z hz
    change |j z| * |J z| = |c z|
    rw [← hj z hz, abs_mul, abs_abs]
  exact ⟨(integrableOn_congr_fun he hA).trans hi,
    (integrableOn_congr_fun he' hA).trans ha,
    (setIntegral_congr_fun hA he).trans hs,
    (setIntegral_congr_fun hA he').trans ht⟩

private theorem read_orientation
    (B : Set (Model 2)) (A : Set (Model 4))
    (hbase : ∀ z ∈ A, baseCoordinates z ∈ B)
    (a : Model 4 → ℝ) (F₀ G T : Model 2 → ℝ)
    (hF : ∀ x ∈ B, F₀ x = G x * Real.sign (T x))
    (hT : ∀ x ∈ B, T x ≠ 0) :
    let c := fun z => a z * F₀ (baseCoordinates z)
    let b := fun z => a z * G (baseCoordinates z)
    let ε := fun z => Real.sign (T (baseCoordinates z))
    EqOn (fun z => b z * ε z) c A ∧
    EqOn (fun z => |b z|) (fun z => |c z|) A := by
  intro c b ε
  have h : EqOn (fun z => b z * ε z) c A := by
    intro z hz
    change a z * G (baseCoordinates z) * Real.sign (T (baseCoordinates z)) =
      a z * F₀ (baseCoordinates z)
    rw [hF _ (hbase z hz), mul_assoc]
  refine ⟨h, ?_⟩
  intro z hz
  have hu : |ε z| = 1 := by
    change |Real.sign (T (baseCoordinates z))| = 1
    rcases lt_or_gt_of_ne (hT _ (hbase z hz)) with hl | hg
    · rw [Real.sign_of_neg hl, abs_neg, abs_one]
    · rw [Real.sign_of_pos hg, abs_one]
  have he : b z * ε z = c z := h hz
  change |b z| = |c z|
  rw [← he, abs_mul (b z) (ε z), hu, mul_one]

private theorem oriented_integrals
    (A : Set (Model 4)) (μ : Measure (Model 2 × ℂ)) (P : Set (Model 2 × ℂ))
    (hA : MeasurableSet A) (c b ε : Model 4 → ℝ) (F : Model 2 × ℂ → ℝ)
    (he : EqOn (fun z => b z * ε z) c A)
    (ha : EqOn (fun z => |b z|) (fun z => |c z|) A)
    (hi : IntegrableOn c A ↔ IntegrableOn F P μ)
    (hi' : IntegrableOn (fun z => |c z|) A ↔ IntegrableOn (fun x => |F x|) P μ)
    (hs : (∫ z in A, c z) = (∫ x in P, F x ∂μ))
    (ht : (∫ z in A, |c z|) = (∫ x in P, |F x| ∂μ)) :
    (IntegrableOn (fun z => b z * ε z) A ↔ IntegrableOn F P μ) ∧
    (IntegrableOn (fun z => |b z|) A ↔ IntegrableOn (fun x => |F x|) P μ) ∧
    (∫ z in A, b z * ε z) = (∫ x in P, F x ∂μ) ∧
    (∫ z in A, |b z|) = (∫ x in P, |F x| ∂μ) := by
  exact ⟨(integrableOn_congr_fun he hA).trans hi,
    (integrableOn_congr_fun ha hA).trans hi',
    (setIntegral_congr_fun hA he).trans hs,
    (setIntegral_congr_fun hA ha).trans ht⟩

private theorem inverse_product_measure
    (e : Model 4 ≃L[ℝ] Model 2 × ℂ)
    (A : Set (Model 4)) (B : Set (Model 2)) (D : Set ℂ)
    (hp : MeasurePreserving e (volume.restrict A)
      (((volume : Measure (Model 2)).prod (volume : Measure ℂ)).restrict (B ×ˢ D))) :
    let ν := (volume.restrict B).prod (volume.restrict D)
    MeasurePreserving e.symm ν (volume.restrict A) ∧
    (∀ H : Model 4 → ℝ,
      (IntegrableOn H A ↔ Integrable (fun x => H (e.symm x)) ν) ∧
      (∫ z in A, H z) = (∫ x, H (e.symm x) ∂ν)) := by
  intro ν
  have hm : ν = ((volume : Measure (Model 2)).prod (volume : Measure ℂ)).restrict
      (B ×ˢ D) := by
    unfold ν
    rw [Measure.prod_restrict]
  have hi : MeasurePreserving e.symm ν (volume.restrict A) := by
    rw [hm]
    exact hp.symm e.toHomeomorph.toMeasurableEquiv
  have he : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  refine ⟨hi, ?_⟩
  intro H
  exact ⟨(hi.integrable_comp_emb (g := H) he).symm, (hi.integral_comp he H).symm⟩

theorem the_punctured_normal_coefficient_splits_over_the_actual_base_coordinates :
  ∀ {K : Representative} (d : ImmersedDisk K)
    (B : Set (Model 2)) (R : ℝ),
    MeasurableSet B → 0 < R →
    let A := {z : Model 4 | baseCoordinates z ∈ B ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let μ := (volume : Measure (Model 2)).prod (volume : Measure ℂ)
    let P := B ×ˢ Metric.closedBall (0 : ℂ) R
    MeasurableSet A ∧ MeasurableSet P ∧
    (A =ᵐ[volume] {z : Model 4 | baseCoordinates z ∈ B ∧ normalRadius z ≤ R}) ∧
    (∃ e : Model 4 ≃L[ℝ] Model 2 × ℂ,
      (∀ z, (e z).1 = baseCoordinates z ∧ (e z).2 = ⟨z 2,z 3⟩ ∧
        ‖(e z).2‖ = normalRadius z) ∧
      (∀ x, baseCoordinates (e.symm x) = x.1 ∧ normalRadius (e.symm x) = ‖x.2‖) ∧
      MeasurePreserving e volume μ ∧
      MeasurePreserving e (volume.restrict A) (μ.restrict P) ∧
      (let ν := (volume.restrict B).prod (volume.restrict (Metric.closedBall (0 : ℂ) R))
       MeasurePreserving e.symm ν (volume.restrict A) ∧
       (∀ H : Model 4 → ℝ,
         (IntegrableOn H A ↔ Integrable (fun x => H (e.symm x)) ν) ∧
         (∫ z in A, H z) = (∫ x, H (e.symm x) ∂ν))) ∧
      (∀ H : Model 4 → ℝ,
        (IntegrableOn H A ↔ IntegrableOn (fun x => H (e.symm x)) P μ) ∧
        (∫ z in A, H z) = (∫ x in P, H (e.symm x) ∂μ))) ∧
    ∀ (omega : ℝ) (ψ₀ : ℝ → ℝ) (F₀ : Model 2 → ℝ),
    let c := fun z : Model 4 =>
      omega / (4 * Real.pi ^ 2) * (deriv ψ₀ (normalRadius z) / normalRadius z) *
        F₀ (baseCoordinates z)
    let F := fun x : Model 2 × ℂ =>
      omega / (4 * Real.pi ^ 2) * (deriv ψ₀ ‖x.2‖ / ‖x.2‖) * F₀ x.1
    (IntegrableOn c A ↔ IntegrableOn F P μ) ∧
    (IntegrableOn (fun z => |c z|) A ↔ IntegrableOn (fun x => |F x|) P μ) ∧
    (∫ z in A, c z) = (∫ x in P, F x ∂μ) ∧
    (∫ z in A, |c z|) = (∫ x in P, |F x| ∂μ) ∧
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
  intro K d B R hB _hR A μ P
  obtain ⟨e, he, hv, _⟩ :=
    the_model_four_integral_splits_over_the_proper_source d
  obtain ⟨hs, hinv⟩ := coordinates e he
  obtain ⟨hA, hpre, hQ⟩ := split_region e hs B R hB
  have hP : MeasurableSet P := hB.prod Metric.isClosed_closedBall.measurableSet
  have hnull := axis_null e hs hv B R hpre hQ
  obtain ⟨hp, ht⟩ := split_measure e μ hv A P
    (B ×ˢ (Metric.closedBall (0 : ℂ) R \ {0})) hpre hQ
  have hprod := inverse_product_measure e A B (Metric.closedBall (0 : ℂ) R) hp
  refine ⟨hA, hP, hnull, ⟨e, hs, hinv, hv, hp, hprod, ht⟩, ?_⟩
  intro omega ψ₀ F₀ c F
  have hc : ∀ x, c (e.symm x) = F x := by
    intro x
    dsimp only [c, F]
    rw [(hinv x).1, (hinv x).2]
  obtain ⟨hi, ha, hi', ha'⟩ := transfer_density e A μ P ht c F hc
  refine ⟨hi, ha, hi', ha', ?_, transfer_chart A μ P hA c F hi ha hi' ha'⟩
  intro G T hG hT b ε
  let a := fun z : Model 4 =>
    omega / (4 * Real.pi ^ 2) * (deriv ψ₀ (normalRadius z) / normalRadius z)
  have hbase : ∀ z ∈ A, baseCoordinates z ∈ B := fun _ hz => hz.1
  obtain ⟨heq, habs⟩ := read_orientation B A hbase a F₀ G T hG hT
  exact ⟨heq, habs, oriented_integrals A μ P hA c b ε F heq habs hi ha hi' ha'⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K)
    (B : Set (Model 2)) (R : ℝ),
    MeasurableSet B → 0 < R →
    let A := {z : Model 4 | baseCoordinates z ∈ B ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let μ := (volume : Measure (Model 2)).prod (volume : Measure ℂ)
    let P := B ×ˢ Metric.closedBall (0 : ℂ) R
    MeasurableSet A ∧ MeasurableSet P ∧
    (A =ᵐ[volume] {z : Model 4 | baseCoordinates z ∈ B ∧ normalRadius z ≤ R}) ∧
    (∃ e : Model 4 ≃L[ℝ] Model 2 × ℂ,
      (∀ z, (e z).1 = baseCoordinates z ∧ (e z).2 = ⟨z 2,z 3⟩ ∧
        ‖(e z).2‖ = normalRadius z) ∧
      (∀ x, baseCoordinates (e.symm x) = x.1 ∧ normalRadius (e.symm x) = ‖x.2‖) ∧
      MeasurePreserving e volume μ ∧
      MeasurePreserving e (volume.restrict A) (μ.restrict P) ∧
      (let ν := (volume.restrict B).prod (volume.restrict (Metric.closedBall (0 : ℂ) R))
       MeasurePreserving e.symm ν (volume.restrict A) ∧
       (∀ H : Model 4 → ℝ,
         (IntegrableOn H A ↔ Integrable (fun x => H (e.symm x)) ν) ∧
         (∫ z in A, H z) = (∫ x, H (e.symm x) ∂ν))) ∧
      (∀ H : Model 4 → ℝ,
        (IntegrableOn H A ↔ IntegrableOn (fun x => H (e.symm x)) P μ) ∧
        (∫ z in A, H z) = (∫ x in P, H (e.symm x) ∂μ))) ∧
    ∀ (omega : ℝ) (ψ₀ : ℝ → ℝ) (F₀ : Model 2 → ℝ),
    let c := fun z : Model 4 =>
      omega / (4 * Real.pi ^ 2) * (deriv ψ₀ (normalRadius z) / normalRadius z) *
        F₀ (baseCoordinates z)
    let F := fun x : Model 2 × ℂ =>
      omega / (4 * Real.pi ^ 2) * (deriv ψ₀ ‖x.2‖ / ‖x.2‖) * F₀ x.1
    (IntegrableOn c A ↔ IntegrableOn F P μ) ∧
    (IntegrableOn (fun z => |c z|) A ↔ IntegrableOn (fun x => |F x|) P μ) ∧
    (∫ z in A, c z) = (∫ x in P, F x ∂μ) ∧
    (∫ z in A, |c z|) = (∫ x in P, |F x| ∂μ) ∧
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
      (∫ z in A, |j z| * |J z|) = (∫ x in P, |F x| ∂μ) := the_punctured_normal_coefficient_splits_over_the_actual_base_coordinates

end KnotHolonomy.ProofExecution20261113.OriginalThePuncturedNormalCoefficientSplitsOverTheActualBaseCoordinates
