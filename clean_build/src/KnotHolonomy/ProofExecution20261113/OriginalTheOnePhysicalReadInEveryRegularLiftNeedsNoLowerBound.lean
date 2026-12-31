import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalRepresentativeRecoversTheActualPointwiseGaugeInEveryLift
import KnotHolonomy.ProofExecution20261113.OriginalOneLocalDeckSumGivesASmoothCompactPhysicalTest

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KnotHolonomy.ProofExecution20261113
open Set Filter MeasureTheory
open scoped Classical _root_.Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Q" => Quaternion ℝ

open OriginalOnePhysicalRepresentativeRecoversTheActualPointwiseGaugeInEveryLift
open private physicalValue physicalValueOnOpen readInLift branchReadsRaw from
  KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalRepresentativeRecoversTheActualPointwiseGaugeInEveryLift

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOnePhysicalReadInEveryRegularLiftNeedsNoLowerBound

/-- Continuity of the inverse frame acting on a moving vector. The only
input about the frame is continuity on each fixed vector. -/
private theorem inverseFrameOn
    (U : Set E4)
    (A : E4 → Q ≃ₗᵢ[ℝ] Q)
    (P : E4 → Q)
    (hA : ∀ u : Q, ContinuousOn (fun z => A z u) U)
    (hP : ContinuousOn P U) :
    ContinuousOn (fun z => (A z).symm (P z)) U := by
  intro x hx
  let v : Q := (A x).symm (P x)
  have hxv : A x v = P x :=
    (A x).apply_symm_apply (P x)
  have hv : Tendsto (fun z => A z v) (𝓝[U] x) (𝓝 (A x v)) :=
    hA v x hx
  have hp : Tendsto P (𝓝[U] x) (𝓝 (P x)) :=
    hP x hx
  have hd : Tendsto (fun z => dist (P z) (A z v))
      (𝓝[U] x) (𝓝 (dist (P x) (A x v))) :=
    hp.dist hv
  rw [hxv, dist_self] at hd
  change Tendsto (fun z => (A z).symm (P z)) (𝓝[U] x) (𝓝 v)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine hd.congr' (Eventually.of_forall ?_)
  intro z
  change dist (P z) (A z v) = dist ((A z).symm (P z)) v
  calc
    dist (P z) (A z v) =
        dist (A z ((A z).symm (P z))) (A z v) := by
          rw [(A z).apply_symm_apply]
    _ = dist ((A z).symm (P z)) v :=
      (A z).dist_map _ _

/-- Restrict the target of the inverse function theorem before reading
the physical field. This keeps every value of the branch inside the
original window, even if the chart is many-to-one there. -/
private theorem sectionThroughPoint
    (U : Set E4)
    (χ : E4 → E4)
    (hU : IsOpen U)
    (x : E4)
    (hx : x ∈ U)
    (hc : ContDiffAt ℝ 1 χ x)
    (hi : (fderiv ℝ χ x).IsInvertible) :
    ∃ V : Set E4, IsOpen V ∧ χ x ∈ V ∧
      ∃ ι : E4 → E4, ContinuousOn ι V ∧ MapsTo ι V U ∧
        (∀ y ∈ V, χ (ι y) = y) ∧ ι (χ x) = x := by
  obtain ⟨D, hD⟩ := hi
  have hd : HasFDerivAt χ (D : E4 →L[ℝ] E4) x := by
    rw [hD]
    exact (hc.differentiableAt one_ne_zero).hasFDerivAt
  let e : OpenPartialHomeomorph E4 E4 :=
    hc.toOpenPartialHomeomorph χ hd one_ne_zero
  have he : (e : E4 → E4) = χ :=
    hc.toOpenPartialHomeomorph_coe hd one_ne_zero
  have hs : x ∈ e.source :=
    hc.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  have ht : χ x ∈ e.target :=
    hc.image_mem_toOpenPartialHomeomorph_target hd one_ne_zero
  have hleft : e.symm (χ x) = x := by
    rw [← he]
    exact e.left_inv hs
  let V : Set E4 := e.target ∩ e.symm ⁻¹' U
  have hV : IsOpen V :=
    e.isOpen_inter_preimage_symm hU
  have hmem : χ x ∈ V := by
    refine ⟨ht, ?_⟩
    change e.symm (χ x) ∈ U
    rw [hleft]
    exact hx
  have hcont : ContinuousOn e.symm V :=
    e.continuousOn_symm.mono inter_subset_left
  have hmaps : MapsTo e.symm V U :=
    fun _ hy => hy.2
  have hright : ∀ y ∈ V, χ (e.symm y) = y := by
    intro y hy
    rw [← he]
    exact e.right_inv hy.1
  exact ⟨V, hV, hmem, e.symm, hcont, hmaps, hright, hleft⟩

/-- On each target patch the section gives a continuous representative
and the image-null argument gives its almost everywhere equality with
the raw field. Countability is needed only for the second conclusion. -/
private theorem readOnPhysicalImage
    (raw H : E4 → Q)
    (U : Set E4)
    (χ : E4 → E4)
    (hd : DifferentiableOn ℝ χ U)
    (hbranch : ∀ z ∈ U, ∃ V : Set E4, IsOpen V ∧ χ z ∈ V ∧
      ∃ ι : E4 → E4, ContinuousOn ι V ∧ MapsTo ι V U ∧
        (∀ y ∈ V, χ (ι y) = y) ∧ ι (χ z) = z)
    (hc : ContinuousOn H U)
    (hae : ∀ᵐ z ∂volume.restrict U, H z = raw (χ z)) :
    ContinuousOn (physicalValue raw) (χ '' U) ∧
      physicalValue raw =ᵐ[volume.restrict (χ '' U)] raw := by
  have hlocal : ∀ x : ↥U, ∃ V : Set E4,
      IsOpen V ∧ χ x ∈ V ∧ V ⊆ χ '' U ∧
        ContinuousOn (physicalValue raw) V ∧
        physicalValue raw =ᵐ[volume.restrict V] raw := by
    intro x
    obtain ⟨V, hV, hx, ι, hι, hm, hr, _⟩ :=
      hbranch x x.property
    have hsub : V ⊆ χ '' U := by
      intro y hy
      exact ⟨ι y, hm hy, hr y hy⟩
    have hcont : ContinuousOn (H ∘ ι) V :=
      hc.comp hι hm
    have heq : (H ∘ ι) =ᵐ[volume.restrict V] raw :=
      branchReadsRaw raw H U V χ ι hV hd hm hr hae
    have hread : EqOn (physicalValue raw) (H ∘ ι) V :=
      physicalValueOnOpen raw V hV (H ∘ ι) hcont heq
    have hphys : ContinuousOn (physicalValue raw) V :=
      hcont.congr hread
    have hrep : physicalValue raw =ᵐ[volume.restrict V] (H ∘ ι) := by
      filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
      exact hread hy
    exact ⟨V, hV, hx, hsub, hphys, hrep.trans heq⟩
  choose V hV using hlocal
  have ho : ∀ x, IsOpen (V x) :=
    fun x => (hV x).1
  have hmem : ∀ x : ↥U, χ x ∈ V x :=
    fun x => (hV x).2.1
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    let x : ↥U := ⟨z, hz⟩
    have hnear : V x ∈ 𝓝 (χ z) :=
      (ho x).mem_nhds (hmem x)
    have hcont : ContinuousOn (physicalValue raw) (V x) :=
      (hV x).2.2.2.1
    exact (hcont.continuousAt hnear).continuousWithinAt
  · have hcover : (⋃ x, V x) = χ '' U := by
      apply Subset.antisymm
      · apply iUnion_subset
        intro x
        exact (hV x).2.2.1
      · rintro _ ⟨z, hz, rfl⟩
        exact mem_iUnion.mpr ⟨⟨z, hz⟩, hmem ⟨z, hz⟩⟩
    obtain ⟨S, hcount, hcountCover⟩ :=
      TopologicalSpace.isOpen_iUnion_countable V ho
    have hunion : (⋃ x ∈ S, V x) = χ '' U :=
      hcountCover.trans hcover
    have hraw : physicalValue raw =ᵐ[volume.restrict (⋃ x ∈ S, V x)] raw := by
      apply (ae_eq_restrict_biUnion_iff V hcount (physicalValue raw) raw).mpr
      intro x _
      exact (hV x).2.2.2.2
    rw [hunion] at hraw
    exact hraw

/-- Undo right multiplication only at the unit quaternion. In
particular this step applies also at zeros of the field. -/
private theorem unframeOnWindow
    (raw : E4 → Q)
    (U : Set E4)
    (χ : E4 → E4)
    (A : E4 → Q ≃ₗᵢ[ℝ] Q)
    (F Y : E4 → Q)
    (hU : IsOpen U)
    (hA : ∀ u : Q, ContinuousOn (fun z => A z u) U)
    (hF : ContinuousOn F U)
    (hY : ContinuousOn Y U)
    (hunit : ∀ z ∈ U, ‖Y z‖ = 1)
    (he : ∀ᵐ z ∂volume.restrict U,
      F z = A z (raw (χ z)) * (Y z)⁻¹) :
    ContinuousOn (fun z => (A z).symm (F z * Y z)) U ∧
      ∀ᵐ z ∂volume.restrict U,
        (A z).symm (F z * Y z) = raw (χ z) := by
  constructor
  · exact inverseFrameOn U A (fun z => F z * Y z) hA (hF.mul hY)
  · filter_upwards [ae_restrict_mem hU.measurableSet, he] with z hz heq
    have hy : Y z ≠ 0 := by
      intro hzero
      have hnorm := hunit z hz
      rw [hzero, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hmul : F z * Y z = A z (raw (χ z)) := by
      calc
        F z * Y z = (A z (raw (χ z)) * (Y z)⁻¹) * Y z := by
          rw [heq]
        _ = A z (raw (χ z)) * ((Y z)⁻¹ * Y z) :=
          mul_assoc _ _ _
        _ = A z (raw (χ z)) := by
          rw [inv_mul_cancel₀ hy, mul_one]
    rw [hmul, LinearIsometryEquiv.symm_apply_apply]

/-- The representative is fixed from the physical data before choosing
any windows, coordinate maps or frames. The lift recovers both its
value and its norm without a prior positive lower bound. -/
theorem the_one_physical_read_in_every_regular_lift_needs_no_lower_bound :
  ∀ (I : Type) (raw : I → E4 → Q),
    ∃ g : I → E4 → Q, ∀ n : I,
      (∀ U : Set E4, IsOpen U → ∀ f : E4 → Q, ContinuousOn f U →
        (f =ᵐ[volume.restrict U] raw n) → EqOn (g n) f U) ∧
      ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Q ≃ₗᵢ[ℝ] Q)
        (F Y : E4 → Q), IsOpen U →
        (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
        (∀ u : Q, ContinuousOn (fun z => A z u) U) →
        ContinuousOn F U → ContinuousOn Y U →
        (∀ z ∈ U, ‖Y z‖ = 1) →
        (∀ᵐ z ∂volume.restrict U,
          F z = A z (raw n (χ z)) * (Y z)⁻¹) →
        ContinuousOn (g n ∘ χ) U ∧
        ContinuousOn (g n) (χ '' U) ∧
        (g n =ᵐ[volume.restrict (χ '' U)] raw n) ∧
        ∀ z ∈ U,
          A z (g n (χ z)) = F z * Y z ∧
          ‖g n (χ z)‖ = ‖F z‖ ∧
          (F z ≠ 0 →
            (‖F z‖⁻¹ • F z) * Y z =
              ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z))) := by
  intro I raw
  refine ⟨fun n => physicalValue (raw n), ?_⟩
  intro n
  constructor
  · exact physicalValueOnOpen (raw n)
  intro U χ A F Y hU hχ hA hF hY hunit he
  let H : E4 → Q := fun z => (A z).symm (F z * Y z)
  have hwindow : ContinuousOn H U ∧
      ∀ᵐ z ∂volume.restrict U, H z = raw n (χ z) :=
    unframeOnWindow (raw n) U χ A F Y hU hA hF hY hunit he
  have hd : DifferentiableOn ℝ χ U := by
    intro z hz
    exact ((hχ z hz).1.differentiableAt one_ne_zero).differentiableWithinAt
  have hbranch : ∀ z ∈ U,
      ∃ V : Set E4, IsOpen V ∧ χ z ∈ V ∧
        ∃ ι : E4 → E4, ContinuousOn ι V ∧ MapsTo ι V U ∧
          (∀ y ∈ V, χ (ι y) = y) ∧ ι (χ z) = z := by
    intro z hz
    obtain ⟨hc, hi⟩ := hχ z hz
    exact sectionThroughPoint U χ hU z hz hc hi
  have hread : ∀ z ∈ U, physicalValue (raw n) (χ z) = H z :=
    readInLift (raw n) H U χ hd hbranch hwindow.1 hwindow.2
  have hpull : ContinuousOn (physicalValue (raw n) ∘ χ) U := by
    apply hwindow.1.congr
    intro z hz
    exact hread z hz
  obtain ⟨hcont, hraw⟩ :=
    readOnPhysicalImage (raw n) H U χ hd hbranch hwindow.1 hwindow.2
  refine ⟨hpull, hcont, hraw, ?_⟩
  intro z hz
  let q : Q := physicalValue (raw n) (χ z)
  have hq : q = (A z).symm (F z * Y z) :=
    hread z hz
  have hproduct : A z q = F z * Y z := by
    rw [hq, LinearIsometryEquiv.apply_symm_apply]
  have hnorm : ‖A z q‖ = ‖F z‖ := by
    calc
      ‖A z q‖ = ‖F z * Y z‖ := congrArg norm hproduct
      _ = ‖F z‖ * ‖Y z‖ := norm_mul _ _
      _ = ‖F z‖ := by rw [hunit z hz, mul_one]
  have hphysical : ‖q‖ = ‖F z‖ :=
    ((A z).norm_map q).symm.trans hnorm
  refine ⟨hproduct, hphysical, ?_⟩
  intro _
  change (‖F z‖⁻¹ • F z) * Y z = ‖A z q‖⁻¹ • A z q
  rw [smul_mul_assoc, hnorm, hproduct]

private theorem checkedExpected :
  ∀ (I : Type) (raw : I → E4 → Q),
    ∃ g : I → E4 → Q, ∀ n : I,
      (∀ U : Set E4, IsOpen U → ∀ f : E4 → Q, ContinuousOn f U →
        (f =ᵐ[volume.restrict U] raw n) → EqOn (g n) f U) ∧
      ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Q ≃ₗᵢ[ℝ] Q)
        (F Y : E4 → Q), IsOpen U →
        (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
        (∀ u : Q, ContinuousOn (fun z => A z u) U) →
        ContinuousOn F U → ContinuousOn Y U →
        (∀ z ∈ U, ‖Y z‖ = 1) →
        (∀ᵐ z ∂volume.restrict U,
          F z = A z (raw n (χ z)) * (Y z)⁻¹) →
        ContinuousOn (g n ∘ χ) U ∧
        ContinuousOn (g n) (χ '' U) ∧
        (g n =ᵐ[volume.restrict (χ '' U)] raw n) ∧
        ∀ z ∈ U,
          A z (g n (χ z)) = F z * Y z ∧
          ‖g n (χ z)‖ = ‖F z‖ ∧
          (F z ≠ 0 →
            (‖F z‖⁻¹ • F z) * Y z =
              ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z))) := the_one_physical_read_in_every_regular_lift_needs_no_lower_bound

end KnotHolonomy.ProofExecution20261113.OriginalTheOnePhysicalReadInEveryRegularLiftNeedsNoLowerBound
