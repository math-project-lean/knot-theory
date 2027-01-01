import KnotHolonomy.ContractRevision20261020.NativeOrbifoldDeckDifferential
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarEnergy

/-! The original deck condition follows from one actual physical tensor,
the exact original fiber deck law, and continuity across the null axis.
This applies to the explicitly constructed covariant lift and preserves
the same physical tensor in every slot. -/
noncomputable section
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeOrbifoldDeckDifferential NativeNormalCoverAlmostEverywhere
open NativeNormalCoverScalarEnergy

private theorem dependentEvaluation_transport {M : Type*} {X V : M → Type*} {p : ℕ}
    (T : ∀ q, (Fin p → X q) → V q) {q r : M} (h : q = r)
    (v : Fin p → X q) (w : Fin p → X r)
    (hv : ∀ j, (h ▸ v j) = w j) : (h ▸ T q v) = T r w := by
  cases h
  have hfun : v = w := funext hv
  subst w
  rfl

private theorem actualTangent_transport {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M]
    {q r : M} (h : q = r) (v : TangentSpace (𝓡 n) q) :
    (h ▸ v) = tangentSpaceCast (𝓡 n) q r v := by
  cases h
  rfl

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

theorem actualTensorLift_deck_offAxis {p : ℕ} (q₀ : ASDGeometry.Complement G)
    (T : CovariantTensor E p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (heq : ∀ (z : OffAxisSource (G := G) nu C.chart) (v : Fin p → Model 4),
      f z.val v = C.fiberIsometry z (T (coverPoint nu C.chart z)
        (fun j => coverTangent nu C.chart z (v j))))
    (k : ℤ) (z : OffAxisSource (G := G) nu C.chart) (v : Fin p → Model 4) :
    f (deckCoordinates nu k z.val) (fun j => fderiv ℝ (deckCoordinates nu k) z.val (v j)) =
      C.isotropy k (f z.val v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let zz := actualDeckOffAxis E C k z
  have hbase := actualDeckOffAxis_base E C k z
  have hT : (hbase.symm ▸ T (coverPoint nu C.chart z) (fun j => coverTangent nu C.chart z (v j))) =
      T (coverPoint nu C.chart zz)
        (fun j => coverTangent nu C.chart zz (fderiv ℝ (deckCoordinates nu k) z.val (v j))) := by
    apply dependentEvaluation_transport (fun q w => T q w) hbase.symm
    intro j
    rw [actualTangent_transport]
    exact (actualCoverTangent_deck E C q₀ k z (v j)).symm
  have hdeck := C.deck_fibers k z zz rfl hbase
    (T (coverPoint nu C.chart z) (fun j => coverTangent nu C.chart z (v j)))
  rw [hT] at hdeck
  change f zz.val (fun j => fderiv ℝ (deckCoordinates nu k) z.val (v j)) = C.isotropy k (f z.val v)
  rw [heq zz,heq z]
  exact hdeck

theorem actualTensorLift_deck {p : ℕ} (T : CovariantTensor E p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G nu C.chart))
    (heq : ∀ (z : OffAxisSource (G := G) nu C.chart) (v : Fin p → Model 4),
      f z.val v = C.fiberIsometry z (T (coverPoint nu C.chart z)
        (fun j => coverTangent nu C.chart z (v j)))) :
    ∀ (k : ℤ) (z : Model 4), z ∈ ASDGeometry.uniformizingSource G nu C.chart →
      ∀ v : Fin p → Model 4,
        f (deckCoordinates nu k z) (fun j => fderiv ℝ (deckCoordinates nu k) z (v j)) =
          C.isotropy k (f z v) := by
  intro k z hz v
  let U := ASDGeometry.uniformizingSource G nu C.chart
  let w : Fin p → Model 4 := fun j => actualDeckLinear nu k (v j)
  have hl : ContinuousOn (fun y => f (deckCoordinates nu k y) w) U :=
    (actualCoverTensorEvaluation w).continuous.comp_continuousOn
      (hf.continuousOn.comp (actualDeckCoordinates_contDiff nu k).continuous.continuousOn
        (C.deck_source k))
  have hr : ContinuousOn (fun y => C.isotropy k (f y v)) U :=
    (C.isotropy k).continuous.comp_continuousOn
      ((actualCoverTensorEvaluation v).continuous.comp_continuousOn hf.continuousOn)
  have hae : (fun y => f (deckCoordinates nu k y) w) =ᵐ[volume.restrict U]
      (fun y => C.isotropy k (f y v)) := by
    filter_upwards [actualOffAxisSource_ae G nu C.chart] with y hy
    simpa only [actualDeckCoordinates_fderiv,w] using
      actualTensorLift_deck_offAxis E C (coverPoint nu C.chart ⟨y,hy⟩) T f heq k ⟨y,hy⟩ v
  have hfull := Measure.eqOn_open_of_ae_eq hae C.uniformizing_open hl hr
  simpa only [actualDeckCoordinates_fderiv,w] using hfull hz

theorem actualOrbifoldSmoothTensorInChart_of_smooth_pullback {p : ℕ}
    (T : CovariantTensor E p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G nu C.chart))
    (heq : ∀ (z : OffAxisSource (G := G) nu C.chart) (v : Fin p → Model 4),
      f z.val v = C.fiberIsometry z (T (coverPoint nu C.chart z)
        (fun j => coverTangent nu C.chart z (v j)))) :
    OrbifoldSmoothTensorInChart E C p T :=
  ⟨f,hf,heq,actualTensorLift_deck E C T f hf heq⟩

#print axioms actualTensorLift_deck_offAxis
#print axioms actualTensorLift_deck
#print axioms actualOrbifoldSmoothTensorInChart_of_smooth_pullback

end KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck
