import KnotHolonomy.Family.KnotNormalFrame
import KnotHolonomy.Family.KnotComplement

/-!
Actual paths in the original smooth sphere-knot complement.  Only the
existing manifold Sard theorem and normalized straight segments are used.
No knot-group presentation, exterior replacement, or new geometric input
is introduced. SOURCE DRAFT until a matching kernel-on receipt passes.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold MeasureTheory
open scoped Manifold ContDiff Topology

namespace KnotHolonomy.ContractRevision20261031.ActualKnotComplementPaths
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalFrame

local instance : MeasurableSpace E4 := borel E4
local instance : BorelSpace E4 := ⟨rfl⟩

private def spanCone (K : Representative) (p : E4) (x : Circle × (ℝ × ℝ)) : E4 :=
  x.2.1 • ambientPosition K x.1 + x.2.2 • p

private theorem spanCone_contMDiff (K : Representative) (p : E4) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, E4) ∞ (spanCone K p) :=
  ((contDiff_fst.contMDiff.comp contMDiff_snd).smul
    ((ambientPosition_contMDiff K).comp contMDiff_fst)).add
      ((contDiff_snd.contMDiff.comp contMDiff_snd).smul contMDiff_const)

private theorem spanCone_range_null (K : Representative) (p : E4) :
    MeasureTheory.Measure.addHaar (range (spanCone K p)) = 0 := by
  have hcrit : ∀ x : Circle × (ℝ × ℝ),
      ¬ Surjective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ))
        𝓘(ℝ, E4) (spanCone K p) x) := by
    intro x hs
    have hle := LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ))
        𝓘(ℝ, E4) (spanCone K p) x).toLinearMap) hs
    change Module.finrank ℝ E4 ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × (ℝ × ℝ)) at hle
    norm_num [E4, Module.finrank_prod] at hle
  have hnull := addHaar_image_manifold_criticalPoints_eq_zero
    (ν := MeasureTheory.Measure.addHaar) (spanCone_contMDiff K p)
  simpa only [show {x | ¬ Surjective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ))
    𝓘(ℝ, E4) (spanCone K p) x)} = univ from Set.eq_univ_of_forall hcrit,
    image_univ] using hnull

/-- One actual ambient point simultaneously avoids the two bad span cones. -/
theorem exists_common_avoiding (K : Representative) (p q : E4) :
    ∃ c : E4,
      (∀ z : Circle, ∀ a b : ℝ, c ≠ a • ambientPosition K z + b • p) ∧
      (∀ z : Circle, ∀ a b : ℝ, c ≠ a • ambientPosition K z + b • q) := by
  have hnull := measure_union_null (spanCone_range_null K p) (spanCone_range_null K q)
  obtain ⟨c, hc⟩ := (interior_eq_empty_iff_dense_compl.mp
    (Measure.interior_eq_empty_of_null hnull)).nonempty
  refine ⟨c, ?_, ?_⟩
  · intro z a b h
    exact hc (Or.inl ⟨(z, (a, b)), h.symm⟩)
  · intro z a b h
    exact hc (Or.inr ⟨(z, (a, b)), h.symm⟩)

private def segmentVector (p c : E4) (t : unitInterval) : E4 :=
  (1 - (t : ℝ)) • p + (t : ℝ) • c

private theorem solve_segment (p c v : E4) (t r : ℝ) (ht : t ≠ 0)
    (h : (1-t) • p + t • c = r • v) :
    c = (r / t) • v + ((t-1) / t) • p := by
  have hc : t • c = r • v - (1-t) • p := eq_sub_of_add_eq' h
  calc
    c = t⁻¹ • (t • c) := by simp [smul_smul, ht]
    _ = t⁻¹ • (r • v - (1-t) • p) := congrArg (fun w : E4 => t⁻¹ • w) hc
    _ = (r / t) • v + ((t-1) / t) • p := by
      rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 1 <;> congr 1 <;> ring

private theorem segment_nonzero (K : Representative) (p : Complement K) (c : E4)
    (hc : ∀ z : Circle, ∀ a b : ℝ,
      c ≠ a • ambientPosition K z + b • ((p : S3) : E4))
    (t : unitInterval) : segmentVector ((p : S3) : E4) c t ≠ 0 := by
  intro hz
  by_cases ht : (t : ℝ) = 0
  · have hp : ((p : S3) : E4) = 0 := by simpa [segmentVector, ht] using hz
    have hn := norm_eq_of_mem_sphere (p : S3)
    rw [hp, norm_zero] at hn
    norm_num at hn
  · have h := solve_segment ((p : S3) : E4) c (ambientPosition K 1)
      (t : ℝ) 0 ht (by simpa [segmentVector] using hz)
    exact hc 1 (0 / (t : ℝ)) (((t : ℝ)-1)/(t : ℝ)) h

private def normalizedSegment (K : Representative) (p : Complement K) (c : E4)
    (hc : ∀ z : Circle, ∀ a b : ℝ,
      c ≠ a • ambientPosition K z + b • ((p : S3) : E4))
    (t : unitInterval) : Complement K := by
  let w := segmentVector ((p : S3) : E4) c t
  have hw : w ≠ 0 := segment_nonzero K p c hc t
  have hn : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let s : S3 := ⟨‖w‖⁻¹ • w, by simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
  refine ⟨s, ?_⟩
  rintro ⟨z, hz⟩
  have hzv : ambientPosition K z = ‖w‖⁻¹ • w := congrArg Subtype.val hz
  by_cases ht : (t : ℝ) = 0
  · apply p.property
    refine ⟨z, Subtype.ext ?_⟩
    simpa [w, segmentVector, ht, ambientPosition, norm_eq_of_mem_sphere (p : S3)] using hzv
  · have he : w = ‖w‖ • ambientPosition K z := by
      rw [hzv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
    exact hc z (‖w‖ / (t : ℝ)) (((t : ℝ)-1)/(t : ℝ))
      (solve_segment ((p : S3) : E4) c (ambientPosition K z) (t : ℝ) ‖w‖ ht he)

private theorem normalizedSegment_continuous (K : Representative) (p : Complement K)
    (c : E4) (hc : ∀ z : Circle, ∀ a b : ℝ,
      c ≠ a • ambientPosition K z + b • ((p : S3) : E4)) :
    Continuous (normalizedSegment K p c hc) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hw : Continuous (segmentVector ((p : S3) : E4) c) := by
    unfold segmentVector
    fun_prop
  exact (hw.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (segment_nonzero K p c hc t))).smul hw

private theorem normalizedSegment_zero (K : Representative) (p : Complement K)
    (c : E4) (hc : ∀ z : Circle, ∀ a b : ℝ,
      c ≠ a • ambientPosition K z + b • ((p : S3) : E4)) :
    normalizedSegment K p c hc 0 = p := by
  apply Subtype.ext
  apply Subtype.ext
  simp [normalizedSegment, segmentVector, norm_eq_of_mem_sphere (p : S3)]

/-- Any two points of the original knot complement have an actual path. -/
theorem actualComplement_joined (K : Representative) (p q : Complement K) : Joined p q := by
  obtain ⟨c, hp, hq⟩ := exists_common_avoiding K ((p : S3) : E4) ((q : S3) : E4)
  let γp : Path p (normalizedSegment K p c hp 1) :=
    ⟨⟨normalizedSegment K p c hp, normalizedSegment_continuous K p c hp⟩,
      normalizedSegment_zero K p c hp, rfl⟩
  let γq : Path q (normalizedSegment K q c hq 1) :=
    ⟨⟨normalizedSegment K q c hq, normalizedSegment_continuous K q c hq⟩,
      normalizedSegment_zero K q c hq, rfl⟩
  have he : normalizedSegment K p c hp 1 = normalizedSegment K q c hq 1 := by
    apply Subtype.ext
    apply Subtype.ext
    simp [normalizedSegment, segmentVector]
  have hjoin : Joined (normalizedSegment K p c hp 1) q := by
    rw [he]
    exact ⟨γq.symm⟩
  exact (show Joined p (normalizedSegment K p c hp 1) from ⟨γp⟩).trans hjoin

/-- Path connectedness is proved for the literal open complement. -/
theorem actualComplement_pathConnected (K : Representative) :
    PathConnectedSpace (Complement K) :=
  ⟨complement_nonempty K, actualComplement_joined K⟩

/-- The connectedness needed for weak scalar constancy on this same carrier. -/
theorem actualComplement_connected (K : Representative) :
    ConnectedSpace (Complement K) := by
  letI := actualComplement_pathConnected K
  infer_instance

#print axioms exists_common_avoiding
#print axioms actualComplement_joined
#print axioms actualComplement_pathConnected
#print axioms actualComplement_connected
end KnotHolonomy.ContractRevision20261031.ActualKnotComplementPaths
end
