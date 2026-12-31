import KnotHolonomy.ProofExecution20261113.OriginalSeamParametersCarryTheirOrderedNormalDisk
import KnotHolonomy.FullContracts20261013.ASDAdjoint
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverRotations

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 42000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open CompatibleCover NormalCone
open ASDAdjoint

open private blockSplit base_value from
  KnotHolonomy.ProofExecution20261113.OriginalSeamParametersCarryTheirOrderedNormalDisk

namespace KnotHolonomy.ProofExecution20261113.OriginalSplitNormalChangesRestrictToSmoothFourCoordinateChanges

/-- The continuous linear splitting used for the seam charts agrees with
the two coordinate maps of the ASD contract in their original order. -/
private theorem identifyBlocks :
    (⇑blockSplit) = fun t => (ASDGeometry.baseCoordinates t,
      ASDGeometry.normalProjection t) := by
  funext t
  apply Prod.ext
  · change WithLp.toLp 2 ![t 0, t 1] = ASDGeometry.baseCoordinates t
    exact (base_value t).symm
  · change WithLp.toLp 2 ![t 2, t 3] = ASDGeometry.normalProjection t
    ext i
    fin_cases i <;> simp [ASDGeometry.normalProjection, EuclideanSpace.inner_single_left]

private theorem coordinateTests (t : Model 4) :
    (ASDGeometry.normalProjection t = 0 ↔ t 2 = 0 ∧ t 3 = 0) ∧
    ‖ASDGeometry.normalProjection t‖ = ASDGeometry.normalRadius t := by
  have he : ASDGeometry.normalProjection t = (blockSplit t).2 := by
    rw [identifyBlocks]
  rw [he]
  constructor
  · constructor
    · intro hz
      exact ⟨congrArg (fun v : Model 2 => v 0) hz,
        congrArg (fun v : Model 2 => v 1) hz⟩
    · rintro ⟨ha, hb⟩
      change (WithLp.toLp 2 ![t 2,t 3] : Model 2) = 0
      ext i
      fin_cases i <;> simp [ha, hb]
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl

/-- Read the physical cover in split coordinates. This uses its
radius-preserving normal map, including the zero normal vector. -/
private theorem splitCovered (ν : ℕ) (t : Model 4) :
    ASDGeometry.normalUniformizingCoordinates ν t =
      blockSplit.symm (ASDGeometry.baseCoordinates t,
        coverMap ν (ASDGeometry.normalProjection t)) := by
  rw [base_value]
  unfold ASDGeometry.normalUniformizingCoordinates
  generalize coverMap ν (ASDGeometry.normalProjection t) = v
  change ASDGeometry.tangentialProjection t + ASDGeometry.normalInclusion v =
    WithLp.toLp 2 ![t 0, t 1, v 0, v 1]
  ext i
  fin_cases i <;>
    simp [ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
      EuclideanSpace.inner_single_left]

/-- First conjugate by the global splitting, then restrict both ends.
These descriptions are exact, so the restriction loses no point of
the given open sets that is matched by the product chart. -/
private theorem restrictConjugate
    (e : Model 4 ≃L[ℝ] Model 2 × Model 2)
    (V : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2))
    (hV : ContDiffOn ℝ ∞ V V.source)
    (hi : ContDiffOn ℝ ∞ V.symm V.target)
    (U U' : Set (Model 4)) (ho : IsOpen U) (ho' : IsOpen U') :
    ∃ D : OpenPartialHomeomorph (Model 4) (Model 4),
      (∀ t, t ∈ D.source ↔ e t ∈ V.source ∧ t ∈ U ∧ D t ∈ U') ∧
      (∀ t, t ∈ D.target ↔ e t ∈ V.target ∧ D.symm t ∈ U ∧ t ∈ U') ∧
      (∀ t, e (D t) = V (e t)) ∧
      (∀ t, e (D.symm t) = V.symm (e t)) ∧
      ContDiffOn ℝ ∞ D D.source ∧ ContDiffOn ℝ ∞ D.symm D.target := by
  let P := e.toHomeomorph.toOpenPartialHomeomorph
  let L := (P.trans V).trans P.symm
  let R := L.restrOpen U ho
  let D := (R.symm.restrOpen U' ho').symm
  have hs (t : Model 4) : t ∈ L.source ↔ e t ∈ V.source := by
    change ((t ∈ (univ : Set (Model 4)) ∧ e t ∈ V.source) ∧
      V (e t) ∈ (univ : Set (Model 2 × Model 2))) ↔ _
    simp
  have ht (t : Model 4) : t ∈ L.target ↔ e t ∈ V.target := by
    change (t ∈ (univ : Set (Model 4)) ∧ e t ∈ V.target ∧
      V.symm (e t) ∈ (univ : Set (Model 2 × Model 2))) ↔ _
    simp
  have hsD (t : Model 4) :
      t ∈ D.source ↔ e t ∈ V.source ∧ t ∈ U ∧ D t ∈ U' := by
    change ((t ∈ L.source ∧ t ∈ U) ∧ D t ∈ U') ↔ _
    rw [hs, and_assoc]
  have htD (t : Model 4) :
      t ∈ D.target ↔ e t ∈ V.target ∧ D.symm t ∈ U ∧ t ∈ U' := by
    change ((t ∈ L.target ∧ D.symm t ∈ U) ∧ t ∈ U') ↔ _
    rw [ht, and_assoc]
  have hsrc : MapsTo e D.source V.source := fun t ht' => ((hsD t).mp ht').1
  have htgt : MapsTo e D.target V.target := fun t ht' => ((htD t).mp ht').1
  refine ⟨D, hsD, htD, ?_, ?_, ?_, ?_⟩
  · intro t
    exact e.apply_symm_apply (V (e t))
  · intro t
    exact e.apply_symm_apply (V.symm (e t))
  · exact e.symm.contDiff.comp_contDiffOn (hV.comp e.contDiff.contDiffOn hsrc)
  · exact e.symm.contDiff.comp_contDiffOn (hi.comp e.contDiff.contDiffOn htgt)

/-- Both directions of the normal law are valid on the axis. The phase
quotient requires a nonzero input and recovers the chosen branch there. -/
private theorem normalLaws (ν : ℕ) (c : Circle) (s t : Model 4)
    (he : ASDGeometry.normalProjection t =
      normalRotation c (ASDGeometry.normalProjection s)) :
    ASDGeometry.normalProjection s =
      normalRotation c⁻¹ (ASDGeometry.normalProjection t) ∧
    ASDGeometry.normalRadius t = ASDGeometry.normalRadius s ∧
    (ASDGeometry.normalProjection t = 0 ↔ ASDGeometry.normalProjection s = 0) ∧
    (ASDGeometry.normalProjection t ≠ 0 ↔ ASDGeometry.normalProjection s ≠ 0) ∧
    (t 2 = 0 ∧ t 3 = 0 ↔ s 2 = 0 ∧ s 3 = 0) ∧
    coverMap ν (ASDGeometry.normalProjection t) =
      normalRotation (c ^ ν) (coverMap ν (ASDGeometry.normalProjection s)) ∧
    coverMap ν (ASDGeometry.normalProjection s) =
      normalRotation ((c ^ ν)⁻¹) (coverMap ν (ASDGeometry.normalProjection t)) ∧
    (ASDGeometry.normalProjection s ≠ 0 →
      normalPhase (ASDGeometry.normalProjection t) =
        c * normalPhase (ASDGeometry.normalProjection s) ∧
      normalPhase (ASDGeometry.normalProjection t) /
        normalPhase (ASDGeometry.normalProjection s) = c) := by
  have hi : ASDGeometry.normalProjection s =
      normalRotation c⁻¹ (ASDGeometry.normalProjection t) := by
    rw [he, ← normalRotation_mul, inv_mul_cancel, normalRotation_one]
  have hn : ‖ASDGeometry.normalProjection t‖ = ‖ASDGeometry.normalProjection s‖ := by
    rw [he, normalRotation_norm]
  have hz : ASDGeometry.normalProjection t = 0 ↔ ASDGeometry.normalProjection s = 0 := by
    rw [← norm_eq_zero, hn, norm_eq_zero]
  refine ⟨hi, ?_, hz, not_congr hz, ?_, ?_, ?_, ?_⟩
  · rw [← (coordinateTests t).2, ← (coordinateTests s).2, hn]
  · rw [← (coordinateTests t).1, ← (coordinateTests s).1, hz]
  · rw [he, coverMap_rotation]
  · rw [hi, coverMap_rotation, inv_pow]
  · intro hs
    rw [he, normalPhase_rotation c hs, mul_div_cancel_right]
    exact ⟨rfl, rfl⟩

/-- Restricting to the punctured plane on either side gives the same
partial homeomorphism. In the next step these two sets will be identified
with the preimages of the physical complement. -/
private theorem restrictPunctured
    (D : OpenPartialHomeomorph (Model 4) (Model 4))
    (hd : ContDiffOn ℝ ∞ D D.source)
    (hi : ContDiffOn ℝ ∞ D.symm D.target)
    (hp : ∀ t ∈ D.source,
      ASDGeometry.normalProjection (D t) ≠ 0 ↔ ASDGeometry.normalProjection t ≠ 0) :
    ∃ R : OpenPartialHomeomorph (Model 4) (Model 4),
      R.source = {t ∈ D.source | ASDGeometry.normalProjection t ≠ 0} ∧
      R.target = {t ∈ D.target | ASDGeometry.normalProjection t ≠ 0} ∧
      (∀ t, R t = D t) ∧ (∀ t, R.symm t = D.symm t) ∧
      ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target := by
  let S := {t : Model 4 | ASDGeometry.normalProjection t ≠ 0}
  have ho : IsOpen S :=
    isOpen_ne_fun ASDGeometry.normalProjection.continuous continuous_const
  let R := D.restrOpen S ho
  have ht : R.target = {t ∈ D.target | ASDGeometry.normalProjection t ≠ 0} := by
    ext t
    change (t ∈ D.target ∧ D.symm t ∈ S) ↔ t ∈ D.target ∧ ASDGeometry.normalProjection t ≠ 0
    constructor
    · rintro ⟨hm, hn⟩
      have he := (hp (D.symm t) (D.map_target hm)).mpr hn
      rw [D.right_inv hm] at he
      exact ⟨hm, he⟩
    · rintro ⟨hm, hn⟩
      refine ⟨hm, (hp (D.symm t) (D.map_target hm)).mp ?_⟩
      rw [D.right_inv hm]
      exact hn
  exact ⟨R, rfl, ht, fun _ => rfl, fun _ => rfl,
    hd.mono (show R.source ⊆ D.source from fun _ ht' => ht'.1),
    hi.mono (show R.target ⊆ D.target from fun _ ht' => ht'.1)⟩

theorem splitNormalChangesRestrictToSmoothFourCoordinateChanges :
∀ (ν : ℕ)
    (V : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2))
    (h : Model 2 → Circle),
    ContDiffOn ℝ ∞ V V.source →
    ContDiffOn ℝ ∞ V.symm V.target →
    ContDiffOn ℝ ∞ (fun p : Model 2 × Model 2 => (h p.1 : ℂ)) V.source →
    (∀ p ∈ V.source, (V p).2 = normalRotation (h p.1) p.2) →
    ∀ U U' : Set (Model 4), IsOpen U → IsOpen U' →
    ∀ z w : Model 4, z ∈ U → w ∈ U' →
    let blocks := fun t : Model 4 =>
      (ASDGeometry.baseCoordinates t, ASDGeometry.normalProjection t)
    blocks z ∈ V.source → V (blocks z) = blocks w →
    ∃ D : OpenPartialHomeomorph (Model 4) (Model 4),
      z ∈ D.source ∧ D z = w ∧ w ∈ D.target ∧ D.symm w = z ∧
      D.source ⊆ U ∧ D.target ⊆ U' ∧
      ContDiffOn ℝ ∞ D D.source ∧ ContDiffOn ℝ ∞ D.symm D.target ∧
      let a := fun t : Model 4 => h (ASDGeometry.baseCoordinates t)
      ContDiffOn ℝ ∞ (fun t => (a t : ℂ)) D.source ∧
      ContDiffOn ℝ ∞ (fun t => (a (D.symm t) : ℂ)) D.target ∧
      (∀ t, t ∈ D.source ↔ blocks t ∈ V.source ∧ t ∈ U ∧ D t ∈ U') ∧
      (∀ t, t ∈ D.target ↔ blocks t ∈ V.target ∧ D.symm t ∈ U ∧ t ∈ U') ∧
      (∀ t, blocks (D t) = V (blocks t)) ∧
      (∀ t, blocks (D.symm t) = V.symm (blocks t)) ∧
      (∀ t ∈ D.source,
        ASDGeometry.baseCoordinates (D t) = (V (blocks t)).1 ∧
        ASDGeometry.normalProjection (D t) =
          normalRotation (a t) (ASDGeometry.normalProjection t) ∧
        ASDGeometry.normalProjection t =
          normalRotation (a t)⁻¹ (ASDGeometry.normalProjection (D t)) ∧
        ASDGeometry.normalRadius (D t) = ASDGeometry.normalRadius t ∧
        (ASDGeometry.normalProjection (D t) = 0 ↔ ASDGeometry.normalProjection t = 0) ∧
        (ASDGeometry.normalProjection (D t) ≠ 0 ↔ ASDGeometry.normalProjection t ≠ 0) ∧
        ((D t) 2 = 0 ∧ (D t) 3 = 0 ↔ t 2 = 0 ∧ t 3 = 0) ∧
        coverMap ν (ASDGeometry.normalProjection (D t)) =
          normalRotation (a t ^ ν) (coverMap ν (ASDGeometry.normalProjection t)) ∧
        coverMap ν (ASDGeometry.normalProjection t) =
          normalRotation ((a t ^ ν)⁻¹) (coverMap ν (ASDGeometry.normalProjection (D t))) ∧
        (ASDGeometry.normalProjection t ≠ 0 →
          normalPhase (ASDGeometry.normalProjection (D t)) =
            a t * normalPhase (ASDGeometry.normalProjection t) ∧
          normalPhase (ASDGeometry.normalProjection (D t)) /
            normalPhase (ASDGeometry.normalProjection t) = a t)) ∧
      (∀ t ∈ D.target,
        ASDGeometry.baseCoordinates (D.symm t) = (V.symm (blocks t)).1 ∧
        ASDGeometry.normalProjection (D.symm t) =
          normalRotation (a (D.symm t))⁻¹ (ASDGeometry.normalProjection t) ∧
        ASDGeometry.normalRadius (D.symm t) = ASDGeometry.normalRadius t ∧
        coverMap ν (ASDGeometry.normalProjection (D.symm t)) =
          normalRotation ((a (D.symm t) ^ ν)⁻¹) (coverMap ν (ASDGeometry.normalProjection t))) ∧
      (∃ R : OpenPartialHomeomorph (Model 4) (Model 4),
        R.source = {t ∈ D.source | ASDGeometry.normalProjection t ≠ 0} ∧
        R.target = {t ∈ D.target | ASDGeometry.normalProjection t ≠ 0} ∧
        (∀ t, R t = D t) ∧ (∀ t, R.symm t = D.symm t) ∧
        ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target) ∧
      let pack := fun x v : Model 2 =>
        (WithLp.toLp 2 ![x 0, x 1, v 0, v 1] : Model 4)
      (∀ t : Model 4, ASDGeometry.normalUniformizingCoordinates ν t =
        pack (blocks t).1 (coverMap ν (blocks t).2)) ∧
      (∀ t ∈ D.source, ASDGeometry.normalUniformizingCoordinates ν (D t) =
        pack (V (blocks t)).1 (normalRotation (a t ^ ν) (coverMap ν (blocks t).2))) ∧
      ∀ t ∈ D.target, ASDGeometry.normalUniformizingCoordinates ν (D.symm t) =
        pack (V.symm (blocks t)).1
          (normalRotation ((a (D.symm t) ^ ν)⁻¹) (coverMap ν (blocks t).2)) := by
  intro ν V h hV hi hh hrot U U' ho ho' z w hz hw blocks hsz hzw
  obtain ⟨D, hs, ht, hf, hb, hd, hdi⟩ :=
    restrictConjugate blockSplit V hV hi U U' ho ho'
  have he : (⇑blockSplit) = blocks := identifyBlocks
  rw [he] at hs ht hf hb
  have hmatch : D z = w := by
    apply blockSplit.injective
    rw [he, hf, hzw]
  have hzs : z ∈ D.source :=
    (hs z).mpr ⟨hsz, hz, hmatch.symm ▸ hw⟩
  have hwt : w ∈ D.target := hmatch ▸ D.map_source hzs
  have hwz : D.symm w = z := by
    rw [← hmatch, D.left_inv hzs]
  have hm : MapsTo blocks D.source V.source := fun t hst => ((hs t).mp hst).1
  have hsplit : ContDiff ℝ ∞ blocks := by
    rw [← he]
    exact blockSplit.contDiff
  have ha : ContDiffOn ℝ ∞ (fun t => (h (ASDGeometry.baseCoordinates t) : ℂ))
      D.source := hh.comp hsplit.contDiffOn hm
  refine ⟨D, hzs, hmatch, hwt, hwz,
    fun t hst => ((hs t).mp hst).2.1,
    fun t htt => ((ht t).mp htt).2.2, hd, hdi, ?_⟩
  intro a
  have hait : ContDiffOn ℝ ∞ (fun t => (a (D.symm t) : ℂ)) D.target :=
    ha.comp hdi (fun _ hmem => D.map_target hmem)
  have hbase (t : Model 4) :
      ASDGeometry.baseCoordinates (D t) = (V (blocks t)).1 :=
    congrArg Prod.fst (hf t)
  have hbaseInv (t : Model 4) :
      ASDGeometry.baseCoordinates (D.symm t) = (V.symm (blocks t)).1 :=
    congrArg Prod.fst (hb t)
  have hn (t : Model 4) (hmem : t ∈ D.source) :
      ASDGeometry.normalProjection (D t) =
        normalRotation (a t) (ASDGeometry.normalProjection t) :=
    (congrArg Prod.snd (hf t)).trans (hrot (blocks t) (hm hmem))
  have hback (t : Model 4) (hmem : t ∈ D.target) :
      ASDGeometry.normalProjection (D.symm t) =
        normalRotation (a (D.symm t))⁻¹ (ASDGeometry.normalProjection t) := by
    have hi' := (normalLaws ν _ _ _ (hn (D.symm t) (D.map_target hmem))).1
    rw [D.right_inv hmem] at hi'
    exact hi'
  have hcoverBack (t : Model 4) (hmem : t ∈ D.target) :
      coverMap ν (ASDGeometry.normalProjection (D.symm t)) =
        normalRotation ((a (D.symm t) ^ ν)⁻¹) (coverMap ν (ASDGeometry.normalProjection t)) := by
    rw [hback t hmem, coverMap_rotation, inv_pow]
  refine ⟨ha, hait, hs, ht, hf, hb, ?_, ?_, ?_, ?_⟩
  · intro t hmem
    exact ⟨hbase t, hn t hmem, normalLaws ν _ _ _ (hn t hmem)⟩
  · intro t hmem
    refine ⟨hbaseInv t, hback t hmem, ?_, hcoverBack t hmem⟩
    rw [← (coordinateTests (D.symm t)).2, ← (coordinateTests t).2,
      hback t hmem, normalRotation_norm]
  · apply restrictPunctured D hd hdi
    intro t hmem
    exact (normalLaws ν _ _ _ (hn t hmem)).2.2.2.1
  · intro pack
    have hp (t : Model 4) : ASDGeometry.normalUniformizingCoordinates ν t =
        pack (ASDGeometry.baseCoordinates t) (coverMap ν (ASDGeometry.normalProjection t)) :=
      splitCovered ν t
    refine ⟨hp, ?_, ?_⟩
    · intro t hmem
      rw [hp, hbase, hn t hmem, coverMap_rotation]
    · intro t hmem
      rw [hp, hbaseInv, hcoverBack t hmem]

end KnotHolonomy.ProofExecution20261113.OriginalSplitNormalChangesRestrictToSmoothFourCoordinateChanges
