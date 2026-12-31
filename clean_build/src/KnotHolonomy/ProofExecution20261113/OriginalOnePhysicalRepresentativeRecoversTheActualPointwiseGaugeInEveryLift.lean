import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedStrongGaugeReadsTheRawFieldAndTheSameResidualAlmostEverywhere
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000

open KnotHolonomy.ProofExecution20261113
open Set Filter MeasureTheory
open scoped Classical _root_.Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Q" => Quaternion ℝ

open OriginalTheSelectedStrongGaugeReadsTheRawFieldAndTheSameResidualAlmostEverywhere
open private recoverAtUnit from
  KnotHolonomy.ProofExecution20261113.OriginalTheSelectedStrongGaugeReadsTheRawFieldAndTheSameResidualAlmostEverywhere

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalRepresentativeRecoversTheActualPointwiseGaugeInEveryLift

-- The witness for a value is local in physical space. In particular it does
-- not mention a normalized chart, a scale, a frame, or a chosen subsequence.
private def witnessed (raw : E4 → Q) (x : E4) (q : Q) : Prop :=
  ∃ U : Set E4, IsOpen U ∧ x ∈ U ∧
    ∃ f : E4 → Q, ContinuousOn f U ∧
      (f =ᵐ[volume.restrict U] raw) ∧ f x = q

-- Compare the two continuous functions on the open intersection only.
-- Neither one is assumed continuous at any point outside its own domain.
private theorem agreeOnIntersection
    (raw f g : E4 → Q)
    (U V : Set E4)
    (hU : IsOpen U)
    (hV : IsOpen V)
    (hf : ContinuousOn f U)
    (hg : ContinuousOn g V)
    (hfr : f =ᵐ[volume.restrict U] raw)
    (hgr : g =ᵐ[volume.restrict V] raw) :
    EqOn f g (U ∩ V) := by
  have hleft : f =ᵐ[volume.restrict (U ∩ V)] raw :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hfr
  have hright : g =ᵐ[volume.restrict (U ∩ V)] raw :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hgr
  exact Measure.eqOn_open_of_ae_eq (hleft.trans hright.symm)
    (hU.inter hV) (hf.mono inter_subset_left) (hg.mono inter_subset_right)

private theorem witnessedUnique
    (raw : E4 → Q)
    (x : E4)
    (p q : Q)
    (hp : witnessed raw x p)
    (hq : witnessed raw x q) :
    p = q := by
  obtain ⟨U, hU, hxU, f, hf, hfr, rfl⟩ := hp
  obtain ⟨V, hV, hxV, g, hg, hgr, rfl⟩ := hq
  exact agreeOnIntersection raw f g U V hU hV hf hg hfr hgr ⟨hxU, hxV⟩

private def physicalValue (raw : E4 → Q) (x : E4) : Q :=
  if h : ∃ q, witnessed raw x q then Classical.choose h else 0

private theorem physicalValueOfWitness
    (raw : E4 → Q)
    (x : E4)
    (q : Q)
    (h : witnessed raw x q) :
    physicalValue raw x = q := by
  have hex : ∃ p, witnessed raw x p := ⟨q, h⟩
  unfold physicalValue
  rw [dite_eq_left hex]
  exact witnessedUnique raw x _ q (Classical.choose_spec hex) h

private theorem physicalValueOnOpen
    (raw : E4 → Q)
    (U : Set E4)
    (hU : IsOpen U)
    (f : E4 → Q)
    (hf : ContinuousOn f U)
    (hr : f =ᵐ[volume.restrict U] raw) :
    EqOn (physicalValue raw) f U := by
  intro x hx
  exact physicalValueOfWitness raw x (f x) ⟨U, hU, hx, f, hf, hr, rfl⟩

-- Work with the literal failure set. The restriction to U is taken before
-- applying the image theorem, since differentiability is only known on U.
private def failure (raw H : E4 → Q) (U : Set E4) (χ : E4 → E4) : Set E4 :=
  {z | z ∈ U ∧ H z ≠ raw (χ z)}

private theorem failureNull
    (raw H : E4 → Q)
    (U : Set E4)
    (χ : E4 → E4)
    (hae : ∀ᵐ z ∂volume.restrict U, H z = raw (χ z)) :
    volume (failure raw H U χ) = 0 := by
  have himp : ∀ᵐ z ∂volume, z ∈ U → H z = raw (χ z) :=
    ae_imp_of_ae_restrict hae
  apply measure_mono_null _ (ae_iff.mp himp)
  intro z hz
  exact fun h => hz.2 (h hz.1)

private theorem failureImageNull
    (raw H : E4 → Q)
    (U : Set E4)
    (χ : E4 → E4)
    (hχ : DifferentiableOn ℝ χ U)
    (hae : ∀ᵐ z ∂volume.restrict U, H z = raw (χ z)) :
    volume (χ '' failure raw H U χ) = 0 := by
  have hsub : failure raw H U χ ⊆ U := fun _ hz => hz.1
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (μ := volume) (hχ.mono hsub) (failureNull raw H U χ hae)

-- Even if χ is many-to-one, each bad point of an inverse branch has
-- a specific preimage in the same failure set. No change of density or
-- measurability of the failure set is used.
private theorem branchFailureSubset
    (raw H : E4 → Q)
    (U V : Set E4)
    (χ ι : E4 → E4)
    (hm : MapsTo ι V U)
    (hr : ∀ y ∈ V, χ (ι y) = y) :
    {y | ¬ (y ∈ V → (H ∘ ι) y = raw y)} ⊆ χ '' failure raw H U χ := by
  intro y hy
  change ¬ (y ∈ V → H (ι y) = raw y) at hy
  have hyV : y ∈ V := by
    by_contra hn
    exact hy fun h => (hn h).elim
  refine ⟨ι y, ⟨hm hyV, ?_⟩, hr y hyV⟩
  intro he
  rw [hr y hyV] at he
  exact hy (fun _ => he)

private theorem branchReadsRaw
    (raw H : E4 → Q)
    (U V : Set E4)
    (χ ι : E4 → E4)
    (hV : IsOpen V)
    (hχ : DifferentiableOn ℝ χ U)
    (hm : MapsTo ι V U)
    (hr : ∀ y ∈ V, χ (ι y) = y)
    (hae : ∀ᵐ z ∂volume.restrict U, H z = raw (χ z)) :
    (H ∘ ι) =ᵐ[volume.restrict V] raw := by
  apply (ae_restrict_iff' hV.measurableSet).mpr
  exact ae_iff.mpr (measure_mono_null
    (branchFailureSubset raw H U V χ ι hm hr)
    (failureImageNull raw H U χ hχ hae))

private theorem readAtBranch
    (raw H : E4 → Q)
    (U V : Set E4)
    (χ ι : E4 → E4)
    (z : E4)
    (hχ : DifferentiableOn ℝ χ U)
    (hV : IsOpen V)
    (hz : χ z ∈ V)
    (hι : ContinuousOn ι V)
    (hm : MapsTo ι V U)
    (hr : ∀ y ∈ V, χ (ι y) = y)
    (hzι : ι (χ z) = z)
    (hc : ContinuousOn H U)
    (hae : ∀ᵐ t ∂volume.restrict U, H t = raw (χ t)) :
    physicalValue raw (χ z) = H z := by
  have hcont : ContinuousOn (H ∘ ι) V := hc.comp hι hm
  have hraw := branchReadsRaw raw H U V χ ι hV hχ hm hr hae
  calc
    physicalValue raw (χ z) = (H ∘ ι) (χ z) :=
      physicalValueOnOpen raw V hV (H ∘ ι) hcont hraw hz
    _ = H z := congrArg H hzι

private theorem readInLift
    (raw H : E4 → Q)
    (U : Set E4) (χ : E4 → E4)
    (hχ : DifferentiableOn ℝ χ U)
    (hbranch : ∀ z ∈ U, ∃ V : Set E4, IsOpen V ∧ χ z ∈ V ∧
      ∃ ι : E4 → E4, ContinuousOn ι V ∧ MapsTo ι V U ∧
        (∀ y ∈ V, χ (ι y) = y) ∧ ι (χ z) = z)
    (hc : ContinuousOn H U)
    (hae : ∀ᵐ z ∂volume.restrict U, H z = raw (χ z)) :
    ∀ z ∈ U, physicalValue raw (χ z) = H z := by
  intro z hz
  obtain ⟨V, hV, hx, ι, hι, hm, hr, hzι⟩ := hbranch z hz
  exact readAtBranch raw H U V χ ι z hχ hV hx hι hm hr hzι hc hae

-- Recover both the lifted representative and all four residual rows
-- on one full-measure set. Only the first component has a continuous
-- realization in physical coordinates.
private theorem recoverFieldAndRows
    (raw : E4 → Q)
    (U : Set E4)
    (χ : E4 → E4)
    (hU : IsOpen U)
    (A : E4 → Q ≃ₗᵢ[ℝ] Q)
    (Y F : E4 → Q)
    (T R : Fin 4 → E4 → Q)
    (hb : ∀ z ∈ U, ‖Y z‖ = 1 ∧ 1 / 2 ≤ ‖F z‖)
    (hf : ∀ᵐ z ∂volume.restrict U, F z = A z (raw (χ z)) * (Y z)⁻¹)
    (ht : ∀ᵐ z ∂volume.restrict U, ∀ i, T i z = R i z * (Y z)⁻¹) :
    ∀ᵐ z ∂volume.restrict U,
      (A z).symm (F z * Y z) = raw (χ z) ∧
        ∀ i, T i z * Y z = R i z := by
  filter_upwards [ae_restrict_mem hU.measurableSet, hf, ht] with z hz hfield hrows
  obtain ⟨hunit, hlow⟩ := hb z hz
  obtain ⟨heq, hres, _, _⟩ :=
    recoverAtUnit (Y z) (F z) (A z (raw (χ z)))
      (fun i => T i z) (fun i => R i z) hunit hfield hrows hlow
  refine ⟨?_, hres⟩
  rw [heq, LinearIsometryEquiv.symm_apply_apply]

-- The unit relation is pointwise, so after selecting the value in
-- physical space the normalization also holds off the original ae set.
private theorem normalizedValue
    (a : Q ≃ₗᵢ[ℝ] Q)
    (y f q : Q)
    (hu : ‖y‖ = 1)
    (hl : 1 / 2 ≤ ‖f‖)
    (hq : q = a.symm (f * y)) :
    a q = f * y ∧
      ‖q‖ = ‖f‖ ∧ 1 / 2 ≤ ‖q‖ ∧
      (‖f‖⁻¹ • f) * y = ‖a q‖⁻¹ • a q := by
  have hprod : a q = f * y := by
    rw [hq, a.apply_symm_apply]
  have hnorm : ‖a q‖ = ‖f‖ := by
    rw [hprod, norm_mul, hu, mul_one]
  have hqnorm : ‖q‖ = ‖f‖ :=
    (a.norm_map q).symm.trans hnorm
  refine ⟨hprod, hqnorm, hl.trans_eq hqnorm.symm, ?_⟩
  rw [smul_mul_assoc, hnorm, hprod]

private theorem liftedField
    (raw : E4 → Q)
    (U : Set E4) (χ : E4 → E4)
    (hU : IsOpen U)
    (hχ : DifferentiableOn ℝ χ U)
    (hbranch : ∀ z ∈ U, ∃ V : Set E4, IsOpen V ∧ χ z ∈ V ∧
      ∃ ι : E4 → E4, ContinuousOn ι V ∧ MapsTo ι V U ∧
        (∀ y ∈ V, χ (ι y) = y) ∧ ι (χ z) = z)
    (A : E4 → Q ≃ₗᵢ[ℝ] Q)
    (Y F : E4 → Q)
    (T R : Fin 4 → E4 → Q)
    (hb : ∀ z ∈ U, ‖Y z‖ = 1 ∧ 1 / 2 ≤ ‖F z‖)
    (hc : ContinuousOn (fun z => (A z).symm (F z * Y z)) U)
    (hf : ∀ᵐ z ∂volume.restrict U, F z = A z (raw (χ z)) * (Y z)⁻¹)
    (ht : ∀ᵐ z ∂volume.restrict U, ∀ i, T i z = R i z * (Y z)⁻¹) :
    (∀ᵐ z ∂volume.restrict U, ∀ i, T i z * Y z = R i z) ∧
    ∀ z ∈ U, A z (physicalValue raw (χ z)) = F z * Y z ∧
      ‖physicalValue raw (χ z)‖ = ‖F z‖ ∧
      1 / 2 ≤ ‖physicalValue raw (χ z)‖ ∧
      (‖F z‖⁻¹ • F z) * Y z =
        ‖A z (physicalValue raw (χ z))‖⁻¹ • A z (physicalValue raw (χ z)) := by
  have hpair := recoverFieldAndRows raw U χ hU A Y F T R hb hf ht
  have hrecovered :
      ∀ᵐ z ∂volume.restrict U, (A z).symm (F z * Y z) = raw (χ z) :=
    hpair.mono (fun _ h => h.1)
  have hread := readInLift raw (fun z => (A z).symm (F z * Y z))
    U χ hχ hbranch hc hrecovered
  refine ⟨hpair.mono (fun _ h => h.2), ?_⟩
  intro z hz
  exact normalizedValue (A z) (Y z) (F z) (physicalValue raw (χ z))
    (hb z hz).1 (hb z hz).2 (hread z hz)

theorem one_physical_representative_recovers_the_actual_pointwise_gauge_in_every_lift :
∀ raw : E4 → Q, ∃ g : E4 → Q,
    (∀ U : Set E4, IsOpen U → ∀ f : E4 → Q, ContinuousOn f U →
      (f =ᵐ[volume.restrict U] raw) → EqOn g f U) ∧
    ∀ (U : Set E4) (χ : E4 → E4), IsOpen U → DifferentiableOn ℝ χ U →
      (∀ z ∈ U, ∃ V : Set E4, IsOpen V ∧ χ z ∈ V ∧
        ∃ ι : E4 → E4, ContinuousOn ι V ∧ MapsTo ι V U ∧
          (∀ y ∈ V, χ (ι y) = y) ∧ ι (χ z) = z) →
      ∀ (A : E4 → Q ≃ₗᵢ[ℝ] Q) (Y F : E4 → Q) (T R : Fin 4 → E4 → Q),
        (∀ z ∈ U, ‖Y z‖ = 1 ∧ 1 / 2 ≤ ‖F z‖) →
        ContinuousOn (fun z => (A z).symm (F z * Y z)) U →
        (∀ᵐ z ∂volume.restrict U, F z = A z (raw (χ z)) * (Y z)⁻¹) →
        (∀ᵐ z ∂volume.restrict U, ∀ i, T i z = R i z * (Y z)⁻¹) →
        (∀ᵐ z ∂volume.restrict U, ∀ i, T i z * Y z = R i z) ∧
        ∀ z ∈ U, A z (g (χ z)) = F z * Y z ∧
          ‖g (χ z)‖ = ‖F z‖ ∧ 1 / 2 ≤ ‖g (χ z)‖ ∧
          (‖F z‖⁻¹ • F z) * Y z = ‖A z (g (χ z))‖⁻¹ • A z (g (χ z)) := by
  intro raw
  refine ⟨physicalValue raw, physicalValueOnOpen raw, ?_⟩
  intro U χ hU hχ hbranch A Y F T R hb hc hf ht
  exact liftedField raw U χ hU hχ hbranch A Y F T R hb hc hf ht

private theorem checkedExpected :
  ∀ raw : E4 → Q, ∃ g : E4 → Q,
    (∀ U : Set E4, IsOpen U → ∀ f : E4 → Q, ContinuousOn f U →
      (f =ᵐ[volume.restrict U] raw) → EqOn g f U) ∧
    ∀ (U : Set E4) (χ : E4 → E4), IsOpen U → DifferentiableOn ℝ χ U →
      (∀ z ∈ U, ∃ V : Set E4, IsOpen V ∧ χ z ∈ V ∧
        ∃ ι : E4 → E4, ContinuousOn ι V ∧ MapsTo ι V U ∧
          (∀ y ∈ V, χ (ι y) = y) ∧ ι (χ z) = z) →
      ∀ (A : E4 → Q ≃ₗᵢ[ℝ] Q) (Y F : E4 → Q) (T R : Fin 4 → E4 → Q),
        (∀ z ∈ U, ‖Y z‖ = 1 ∧ 1 / 2 ≤ ‖F z‖) →
        ContinuousOn (fun z => (A z).symm (F z * Y z)) U →
        (∀ᵐ z ∂volume.restrict U, F z = A z (raw (χ z)) * (Y z)⁻¹) →
        (∀ᵐ z ∂volume.restrict U, ∀ i, T i z = R i z * (Y z)⁻¹) →
        (∀ᵐ z ∂volume.restrict U, ∀ i, T i z * Y z = R i z) ∧
        ∀ z ∈ U, A z (g (χ z)) = F z * Y z ∧
          ‖g (χ z)‖ = ‖F z‖ ∧ 1 / 2 ≤ ‖g (χ z)‖ ∧
          (‖F z‖⁻¹ • F z) * Y z = ‖A z (g (χ z))‖⁻¹ • A z (g (χ z)) := one_physical_representative_recovers_the_actual_pointwise_gauge_in_every_lift

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalRepresentativeRecoversTheActualPointwiseGaugeInEveryLift
