import KnotHolonomy.ProofExecution20261113.OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport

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
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxRecDepth 38000
set_option maxHeartbeats 98000000
open private pullback_by_local_right_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalFullMeasureReadingsAdmitSimultaneousLiftsInEveryCountableNormalizedWindow

universe u v

/-- Read a germ supplied in the opposite direction at the same pair of
points. The projection identity on the new source uses the old right inverse. -/
private theorem reverse_reading
    {M : Type v}
    (p r : Model 4 → M)
    (x t : Model 4)
    (h : ∃ F : OpenPartialHomeomorph (Model 4) (Model 4),
      t ∈ F.source ∧ F t = x ∧
      ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
      ∀ w ∈ F.source, r w = p (F w)) :
    ∃ G : OpenPartialHomeomorph (Model 4) (Model 4),
      x ∈ G.source ∧ G x = t ∧
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
      ∀ w ∈ G.source, p w = r (G w) := by
  obtain ⟨F, ht, heq, hf, hg, hp⟩ := h
  have hx : x ∈ F.target := by
    rw [← heq]
    exact F.map_source ht
  have hback : F.symm x = t := by
    rw [← heq]
    exact F.left_inv ht
  refine ⟨F.symm, hx, hback, hg, hf, ?_⟩
  intro w hw
  have hsw : F.symm w ∈ F.source := F.map_target hw
  calc
    p w = p (F (F.symm w)) := congrArg p (F.right_inv hw).symm
    _ = r (F.symm w) := (hp _ hsw).symm

/-- The normalized map is only smooth on the preimage of the germ source.
Take the preimage of the desired target window relative to this open set. -/
private theorem normalized_window
    (X : Set (Model 4))
    (a b : Model 4 ≃ₜ Model 4)
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (z y : Model 4)
    (hX : IsOpen X) (hz : z ∈ X) (hy : y ∈ X)
    (hs : a z ∈ F.source) (heq : F (a z) = b y)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b.symm)
    (hf : ContDiffOn ℝ ∞ F F.source) :
    let H := fun w => b.symm (F (a w))
    ∃ D : Set (Model 4), IsOpen D ∧ z ∈ D ∧ D ⊆ X ∧
      MapsTo a D F.source ∧ MapsTo H D X := by
  intro H
  let S := a ⁻¹' F.source
  have hS : IsOpen S := F.open_source.preimage a.continuous
  have hmaps : MapsTo a S F.source := fun _ hw => hw
  have hcomp : ContDiffOn ℝ ∞ (fun w => F (a w)) S :=
    hf.comp ha.contDiffOn hmaps
  have hH : ContDiffOn ℝ ∞ H S :=
    hb.comp_contDiffOn hcomp
  have hopen : IsOpen (S ∩ H ⁻¹' X) :=
    hH.continuousOn.isOpen_inter_preimage hS hX
  have hcenter : H z = y := by
    change b.symm (F (a z)) = y
    rw [heq, b.symm_apply_apply]
  have hpre : z ∈ H ⁻¹' X := by
    change H z ∈ X
    rw [hcenter]
    exact hy
  let D := X ∩ (S ∩ H ⁻¹' X)
  have hD : IsOpen D := hX.inter hopen
  have hzD : z ∈ D := ⟨hz, hs, hpre⟩
  have hsub : D ⊆ X := fun _ hw => hw.1
  have hsource : MapsTo a D F.source := fun _ hw => hw.2.1
  have htarget : MapsTo H D X := fun _ hw => hw.2.2
  exact ⟨D, hD, hzD, hsub, hsource, htarget⟩

/-- Check the inverse on the actual image. In particular the differentiability
claim does not require extending the germ across its boundary. -/
private theorem inverse_on_matching_image
    (a b : Model 4 ≃ₜ Model 4)
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (D : Set (Model 4))
    (hsource : MapsTo a D F.source)
    (ha : ContDiff ℝ ∞ a.symm) (hb : ContDiff ℝ ∞ b)
    (hg : ContDiffOn ℝ ∞ F.symm F.target) :
    let H := fun w => b.symm (F (a w))
    let f := fun t => a.symm (F.symm (b t))
    (∀ w ∈ D, f (H w) = w) ∧
      DifferentiableOn ℝ f (H '' D) := by
  intro H f
  have hcancel : ∀ w, b (H w) = F (a w) :=
    fun w => b.apply_symm_apply (F (a w))
  have htarget : MapsTo b (H '' D) F.target := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hcancel]
    exact F.map_source (hsource hw)
  have hinv : ∀ w ∈ D, f (H w) = w := by
    intro w hw
    change a.symm (F.symm (b (H w))) = w
    rw [hcancel, F.left_inv (hsource hw), a.symm_apply_apply]
  have hcomp : ContDiffOn ℝ ∞ (fun t => F.symm (b t)) (H '' D) :=
    hg.comp hb.contDiffOn htarget
  have hdiff : ContDiffOn ℝ ∞ f (H '' D) :=
    ha.comp_contDiffOn hcomp
  exact ⟨hinv, hdiff.differentiableOn (by simp)⟩

/-- One matching pair produces an open patch with good witnesses almost
everywhere. Only the chosen normalized map is used to pull back the null set. -/
private theorem matching_patch
    {M : Type v}
    (X : Set (Model 4))
    (a b : Model 4 ≃ₜ Model 4)
    (p r : Model 4 → M)
    (P : Model 4 → Prop)
    (z y : Model 4)
    (hX : IsOpen X) (hz : z ∈ X) (hy : y ∈ X)
    (ha : ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ a.symm)
    (hb : ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ b.symm)
    (h : ∃ F : OpenPartialHomeomorph (Model 4) (Model 4),
      a z ∈ F.source ∧ F (a z) = b y ∧
      ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
      ∀ w ∈ F.source, p w = r (F w))
    (hP : ∀ᵐ t ∂(volume : Measure (Model 4)).restrict X, P t) :
    ∃ D : Set (Model 4), IsOpen D ∧ z ∈ D ∧ D ⊆ X ∧
      ∀ᵐ w ∂(volume : Measure (Model 4)).restrict D,
        ∃ t ∈ X, r (b t) = p (a w) ∧ P t := by
  obtain ⟨F, hs, heq, hf, hg, hp⟩ := h
  let H := fun w => b.symm (F (a w))
  let f := fun t => a.symm (F.symm (b t))
  obtain ⟨D, hD, hzD, hsub, hsource, hmap⟩ :=
    normalized_window X a b F z y hX hz hy hs heq ha.1 hb.2 hf
  obtain ⟨hinv, hdiff⟩ :=
    inverse_on_matching_image a b F D hsource ha.2 hb.1 hg
  have hgood : ∀ᵐ w ∂(volume : Measure (Model 4)).restrict D, P (H w) :=
    pullback_by_local_right_inverse X D f H hX hD hmap hinv hdiff P hP
  have hread : ∀ w ∈ D, r (b (H w)) = p (a w) := by
    intro w hw
    have hcancel : b (H w) = F (a w) := b.apply_symm_apply _
    rw [hcancel]
    exact (hp (a w) (hsource hw)).symm
  refine ⟨D, hD, hzD, hsub, ?_⟩
  filter_upwards [hgood, ae_restrict_mem hD.measurableSet] with w hw hwD
  exact ⟨H w, hmap hwD, hread w hwD, hw⟩

/-- The locus S need not be measurable. Choose a countable subcover indexed
by points of S, and express the local almost-everywhere conclusions as
implications for ambient volume before intersecting them. -/
private theorem combine_matching_patches
    (X S : Set (Model 4))
    (P : Model 4 → Prop)
    (hlocal : ∀ z ∈ S,
      ∃ D : Set (Model 4), IsOpen D ∧ z ∈ D ∧ D ⊆ X ∧
        ∀ᵐ w ∂(volume : Measure (Model 4)).restrict D, P w) :
    ∀ᵐ w ∂(volume : Measure (Model 4)).restrict X, w ∈ S → P w := by
  classical
  have hex : ∀ z : S,
      ∃ D : Set (Model 4), IsOpen D ∧ z.val ∈ D ∧ D ⊆ X ∧
        ∀ᵐ w ∂(volume : Measure (Model 4)).restrict D, P w :=
    fun z => hlocal z.val z.property
  choose U hU using hex
  have hopen : ∀ z : S, IsOpen (U z) := fun z => (hU z).1
  have hcover : S ⊆ ⋃ z : S, U z := by
    intro w hw
    let z : S := ⟨w, hw⟩
    exact mem_iUnion.mpr ⟨z, (hU z).2.1⟩
  have hL : IsLindelof S := HereditarilyLindelofSpace.isLindelof S
  obtain ⟨T, hcount, hsub⟩ :=
    hL.elim_countable_subcover U hopen hcover
  have hpatch : ∀ z : S, ∀ᵐ w ∂(volume : Measure (Model 4)),
      w ∈ U z → P w := by
    intro z
    exact (ae_restrict_iff' (hopen z).measurableSet).mp (hU z).2.2.2
  have hall : ∀ᵐ w ∂(volume : Measure (Model 4)),
      ∀ z ∈ T, w ∈ U z → P w := by
    apply (ae_ball_iff hcount).mpr
    intro z _
    exact hpatch z
  apply ae_restrict_of_ae
  filter_upwards [hall] with w hw
  intro hwS
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hsub hwS)
  obtain ⟨hzT, hwU⟩ := mem_iUnion.mp hz
  exact hw z hzT hwU

theorem almost_every_source_point_has_a_good_lift_in_each_other_window_whenever_it_has_any_lift :
  ∀ {ι : Type u} [Countable ι] {M : Type v}
    (X : Set (Model 4)) (α : ι → Model 4 ≃ₜ Model 4)
    (proj : ι → Model 4 → M) (P₀ : ι → Model 4 → Prop),
    let q := fun i => proj i ∘ α i
    let Germ := fun i j (z y : Model 4) =>
      ∃ F : OpenPartialHomeomorph (Model 4) (Model 4),
        α i z ∈ F.source ∧ F (α i z) = α j y ∧
        ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
        ∀ w ∈ F.source, proj i w = proj j (F w)
    IsOpen X →
    (∀ i, ContDiff ℝ ∞ (α i) ∧ ContDiff ℝ ∞ (α i).symm) →
    (∀ i j, ∀ z ∈ X, ∀ y ∈ X, q i z = q j y → Germ i j z y ∨ Germ j i y z) →
    (∀ i, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict X, P₀ i z) →
    ∀ i, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
      P₀ i z ∧ ∀ j, (∃ y ∈ X, q j y = q i z) →
        ∃ y ∈ X, q j y = q i z ∧ P₀ j y := by
  intro ι _ M X α proj P₀ q Germ hX hα hG hP i
  let hasMatch := fun (j : ι) (z : Model 4) =>
    ∃ y ∈ X, q j y = q i z
  let good := fun (j : ι) (z : Model 4) =>
    ∃ y ∈ X, q j y = q i z ∧ P₀ j y
  have hone : ∀ j, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
      hasMatch j z → good j z := by
    intro j
    let S := {z | z ∈ X ∧ hasMatch j z}
    have hlocal : ∀ z ∈ S,
        ∃ D : Set (Model 4), IsOpen D ∧ z ∈ D ∧ D ⊆ X ∧
          ∀ᵐ w ∂(volume : Measure (Model 4)).restrict D, good j w := by
      intro z hz
      have hzX : z ∈ X := hz.1
      obtain ⟨y, hy, heq⟩ := hz.2
      have hforward : Germ i j z y := by
        rcases hG i j z hzX y hy heq.symm with h | h
        · exact h
        · exact reverse_reading (proj i) (proj j) (α i z) (α j y) h
      exact matching_patch X (α i) (α j) (proj i) (proj j) (P₀ j)
        z y hX hzX hy (hα i) (hα j) hforward (hP j)
    have hS := combine_matching_patches X S (good j) hlocal
    filter_upwards [hS, ae_restrict_mem hX.measurableSet] with z hz hzX
    intro hm
    exact hz ⟨hzX, hm⟩
  have hall : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
      ∀ j, hasMatch j z → good j z :=
    ae_all_iff.mpr hone
  filter_upwards [hP i, hall] with z hz hgood
  exact ⟨hz, hgood⟩

end KnotHolonomy.ProofExecution20261113.OriginalFullMeasureReadingsAdmitSimultaneousLiftsInEveryCountableNormalizedWindow
