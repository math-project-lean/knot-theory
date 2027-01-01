import KnotHolonomy.ContractRevision20261020.NativeEndReferenceCalculus

/-!
Literal outward time translations on the original ends. The knot point,
patched cone metric, original end trivialization, and boundary connection
are retained. Translation is taken only by a nonnegative amount so that
all maps remain in the original PositiveTime carrier, and every metric or
reference assertion is restricted to the unchanged exact t > 1 tail.
-/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeEndTranslation
open KnotHolonomy.FullContracts20261013
open NativeEndFrameRegularity NativeEndParameterGeometry NativeEndReferenceCalculus
open PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

/-- Translation of the original positive time, with its positivity proof. -/
def nativePositiveTimeShift (c : ℝ) (hc : 0 ≤ c) (t : Completion.PositiveTime) :
    Completion.PositiveTime :=
  ⟨t.val+c, lt_of_lt_of_le t.property (le_add_of_nonneg_right hc)⟩

theorem nativePositiveTimeShift_contMDiff (c : ℝ) (hc : 0 ≤ c) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (nativePositiveTimeShift c hc) := by
  apply (ContMDiff.subtypeVal_comp_iff Completion.positiveTimeOpen
    (nativePositiveTimeShift c hc)).mp
  exact (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ))
    (U := Completion.positiveTimeOpen)).add contMDiff_const

theorem nativePositiveTimeShift_mfderiv (c : ℝ) (hc : 0 ≤ c)
    (t : Completion.PositiveTime) (v : TangentSpace 𝓘(ℝ,ℝ) t) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (nativePositiveTimeShift c hc) t v = v := by
  have hv : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (Subtype.val : Completion.PositiveTime → ℝ) t :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ))
      (U := Completion.positiveTimeOpen) (n := ∞)) t).mdifferentiableAt (by simp)
  have hs := ((nativePositiveTimeShift_contMDiff c hc) t).mdifferentiableAt (by simp)
  have hvo : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (Subtype.val : Completion.PositiveTime → ℝ) (nativePositiveTimeShift c hc t) :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ))
      (U := Completion.positiveTimeOpen) (n := ∞)) _).mdifferentiableAt (by simp)
  have hchain := congrArg (fun L => L v) (mfderiv_comp t hvo hs)
  have hreal : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (fun s : Completion.PositiveTime => s.val+c) t v = v := by
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      ((Subtype.val : Completion.PositiveTime → ℝ)+(fun _ => c)) t v = v
    rw [mfderiv_add hv mdifferentiableAt_const, ContinuousLinearMap.add_apply,
      mfderiv_const, ContinuousLinearMap.zero_apply, add_zero]
    exact actualPositiveTime_mfderiv_val t v
  calc
    _ = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : Completion.PositiveTime → ℝ)
        (nativePositiveTimeShift c hc t)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (nativePositiveTimeShift c hc) t v) :=
      (actualPositiveTime_mfderiv_val _ _).symm
    _ = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
        ((Subtype.val : Completion.PositiveTime → ℝ) ∘ nativePositiveTimeShift c hc) t v :=
      hchain.symm
    _ = v := hreal

/-- The actual end parameter is translated without changing its sphere point. -/
def nativeEndShift (c : ℝ) (hc : 0 ≤ c)
    (p : UnitS3 × Completion.PositiveTime) : UnitS3 × Completion.PositiveTime :=
  (p.1,nativePositiveTimeShift c hc p.2)

theorem nativeEndShift_contMDiff (c : ℝ) (hc : 0 ≤ c) :
    ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞
      (nativeEndShift c hc) :=
  contMDiff_fst.prodMk ((nativePositiveTimeShift_contMDiff c hc).comp contMDiff_snd)

theorem nativeEndShift_mfderiv (c : ℝ) (hc : 0 ≤ c)
    (p : UnitS3 × Completion.PositiveTime) (v : TangentSpace Completion.ambientEndModel p) :
    mfderiv Completion.ambientEndModel Completion.ambientEndModel
      (nativeEndShift c hc) p v = (v.1,v.2) := by
  have hs := ((nativePositiveTimeShift_contMDiff c hc) p.2).mdifferentiableAt (by simp)
  change mfderiv Completion.ambientEndModel Completion.ambientEndModel
    (fun q : UnitS3 × Completion.PositiveTime =>
      (q.1,(nativePositiveTimeShift c hc ∘ Prod.snd) q)) p v = _
  rw [mfderiv_prodMk mdifferentiableAt_fst (hs.comp p mdifferentiableAt_snd)]
  change (mfderiv Completion.ambientEndModel (𝓡 3) Prod.fst p v,
    mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ)
      (nativePositiveTimeShift c hc ∘ Prod.snd) p v) = (v.1,v.2)
  apply Prod.ext
  · rw [mfderiv_fst]
    rfl
  · change mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ)
      (nativePositiveTimeShift c hc ∘ Prod.snd) p v = v.2
    rw [mfderiv_comp p hs mdifferentiableAt_snd]
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (nativePositiveTimeShift c hc) p.2
      (mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ) Prod.snd p v) = v.2
    rw [mfderiv_snd]
    exact nativePositiveTimeShift_mfderiv c hc p.2 v.2

theorem nativeEndShift_tail (c : ℝ) (hc : 0 ≤ c)
    (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val) :
    1 < (nativeEndShift c hc p).2.val :=
  lt_of_lt_of_le ht (le_add_of_nonneg_right hc)

theorem nativeEndShift_signedTime (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (p : UnitS3 × Completion.PositiveTime) :
    ASDGeometry.signedEndTime side (nativeEndShift c hc p).2 =
      ASDGeometry.signedEndTime side p.2 + ASDGeometry.endTimeSign side*c := by
  unfold ASDGeometry.signedEndTime nativeEndShift nativePositiveTimeShift
  exact mul_add _ _ _

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
include G

theorem nativeOpenEnd_offAxis_iff (side : Bool) (p : UnitS3 × Completion.PositiveTime) :
    ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d) ↔
      p.1 ∉ range (ASDGeometry.endKnot (K := K) side) := by
  cases side with
  | false =>
      change p ∉ Completion.innerOpenEnd d ⁻¹' range (Completion.surfaceMap d) ↔ _
      rw [G.innerOpenEnd_surface_preimage]
      rfl
  | true =>
      change p ∉ Completion.outerOpenEnd d ⁻¹' range (Completion.surfaceMap d) ↔ _
      rw [G.outerOpenEnd_surface_preimage]
      rfl

theorem nativeEndShift_offAxis_iff (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (p : UnitS3 × Completion.PositiveTime) :
    ASDGeometry.openEndMap (d := d) side (nativeEndShift c hc p) ∉
        range (Completion.surfaceMap d) ↔
      ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d) := by
  rw [nativeOpenEnd_offAxis_iff G, nativeOpenEnd_offAxis_iff G]
  rfl

theorem nativeEndShift_boundary (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    ASDGeometry.endBoundaryPoint G side (nativeEndShift c hc p)
      ((nativeEndShift_offAxis_iff G side c hc p).mpr hp) =
      ASDGeometry.endBoundaryPoint G side p hp := by
  apply Subtype.ext
  rfl

/-- Metric invariance on the exact original product tails, with the genuine
translation differential used in both occurrences of the original endVector. -/
theorem nativeEndShift_metric (nu : ℕ) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G nu D) (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (u v : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    D.metric.tensor (ASDGeometry.endPoint G side (nativeEndShift c hc p)
        ((nativeEndShift_offAxis_iff G side c hc p).mpr hp))
      (ASDGeometry.endVector G side (nativeEndShift c hc p)
        ((nativeEndShift_offAxis_iff G side c hc p).mpr hp)
        (mfderiv Completion.ambientEndModel Completion.ambientEndModel
          (nativeEndShift c hc) p u))
      (ASDGeometry.endVector G side (nativeEndShift c hc p)
        ((nativeEndShift_offAxis_iff G side c hc p).mpr hp)
        (mfderiv Completion.ambientEndModel Completion.ambientEndModel
          (nativeEndShift c hc) p v)) =
    D.metric.tensor (ASDGeometry.endPoint G side p hp)
      (ASDGeometry.endVector G side p hp u) (ASDGeometry.endVector G side p hp v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [hD.2.2 side (nativeEndShift c hc p) (nativeEndShift_tail c hc p ht),
    hD.2.2 side p ht, nativeEndShift_mfderiv, nativeEndShift_mfderiv]
  rfl

universe u
variable (E : ASDSectors.FramedSU2Bundle.{u} d G)

/-- The SAME original reference connection after translation acts on the
translated coefficient section with the original boundary coefficient.
The result is its exact differential law, not merely a pointwise matrix norm. -/
theorem nativeEndShift_reference
    (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E)
    (hA : ASDReference.EndReferenceCondition E B A)
    (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (v : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ASDReference.endCoefficient E side
      (ASDGeometry.endPoint G side (nativeEndShift c hc p)
        ((nativeEndShift_offAxis_iff G side c hc p).mpr hp))
      (A.val.val s (ASDGeometry.endPoint G side (nativeEndShift c hc p)
        ((nativeEndShift_offAxis_iff G side c hc p).mpr hp))
        (ASDGeometry.endVector G side (nativeEndShift c hc p)
          ((nativeEndShift_offAxis_iff G side c hc p).mpr hp)
          (mfderiv Completion.ambientEndModel Completion.ambientEndModel
            (nativeEndShift c hc) p v))) =
      mvfderiv Completion.ambientEndModel
        (ASDReference.endSection E side s ∘ nativeEndShift c hc) p v +
      WithLp.toLp 2 (fun i => ∑ j : Fin 2,
        ((B side).val (ASDGeometry.endBoundaryPoint G side p hp)
          (ASDGeometry.endSpatialVector G side p hp v)) i j *
            ASDReference.endSection E side s (nativeEndShift c hc p) j) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hshift := (nativeEndShift_offAxis_iff G side c hc p).mpr hp
  have h := hA side s hs (nativeEndShift c hc p) (nativeEndShift_tail c hc p ht) hshift
    (mfderiv Completion.ambientEndModel Completion.ambientEndModel (nativeEndShift c hc) p v)
  have hs' := (endSection_contMDiffAt E side s hs (nativeEndShift c hc p)
    hshift).mdifferentiableAt (by simp)
  have ht' := ((nativeEndShift_contMDiff c hc) p).mdifferentiableAt (by simp)
  rw [mvfderiv_comp p hs' ht', ContinuousLinearMap.comp_apply]
  rw [nativeEndShift_mfderiv] at h ⊢
  exact h

end KnotHolonomy.ContractRevision20261020.NativeEndTranslation
