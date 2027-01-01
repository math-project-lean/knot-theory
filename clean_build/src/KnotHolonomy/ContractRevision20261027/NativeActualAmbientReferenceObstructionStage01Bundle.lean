import KnotHolonomy.ContractRevision20261025.NativeGivenGeometryEndMetricBundle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2SeedBundle
import Mathlib.Analysis.Calculus.MeanValue
import KnotHolonomy.ContractRevision20261027.NativeActualFullCoverGeometryBundle

/-! Exact-body original ambient-reference obstruction qualification candidate.
Original proof/type/private/option/guard bytes are copied unchanged.
Only import headers, comments, and anonymous scope boundaries are new.
Each original file scope is closed as at its original EOF.
This owner is UNEXECUTED; SOURCE/AUDIT/SAME_SOURCE and all owner gates
must be run by the unchanged frozen provider. Formal adoption is separate. -/

/- BEGIN EXACT BODY 1: KnotHolonomy.ContractRevision20261027.NativeActualCompactFrameScalar -/
section

/-!
An actual smooth positive scalar on the ORIGINAL completed ambient space. It
is exactly one on both entire original ends, including time zero. On the
compact side of the original outer seam it is greater than one arbitrarily
close to the boundary. The scalar uses the genuine seam inverse and an actual
smooth supported cutoff; no new ambient manifold, time, or collar is chosen.

This supplies the scalar ingredient for auditing whether the original
end-frame hypotheses imply compact-side frame compatibility. No reference
connection or full FramedSU2Bundle counterexample is claimed in this module.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood

namespace KnotHolonomy.ContractRevision20261027.NativeActualCompactFrameScalar

variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d)

private theorem existsActualOuterScalarCutoff :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ chi : Ambient d → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ) ∞ chi ∧
      (∀ q, chi q ∈ Icc (0 : ℝ) 1) ∧
      tsupport chi ⊆ originalSeamOpen G true ∧
      ∀ᶠ q in 𝓝ˢ (originalClosedEnd d true), chi q = 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  let U := originalSeamOpen G true
  let C := originalClosedEnd d true
  have hC : IsClosed C := originalClosedEnd_isClosed d true
  have hCU : C ⊆ U := originalClosedEnd_subset_seam G true
  have hd : Disjoint ((U : Set (Ambient d))ᶜ) C :=
    Set.disjoint_left.mpr (fun q hq hc => hq (hCU hc))
  obtain ⟨f, hfzero, hfone, hfbound⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      U.isOpen.isClosed_compl hC hd (n := (⊤ : ℕ∞))
  refine ⟨f, f.contMDiff, hfbound, ?_, hfone⟩
  intro q hq
  by_contra hout
  have hz : (f : Ambient d → ℝ) =ᶠ[𝓝 q] (0 : Ambient d → ℝ) :=
    hfzero.filter_mono (nhds_le_nhdsSet hout)
  exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hq

def actualOuterScalarCutoff : Ambient d → ℝ :=
  (existsActualOuterScalarCutoff G).choose

theorem actualOuterScalarCutoff_properties :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (actualOuterScalarCutoff G) ∧
      (∀ q, actualOuterScalarCutoff G q ∈ Icc (0 : ℝ) 1) ∧
      tsupport (actualOuterScalarCutoff G) ⊆ originalSeamOpen G true ∧
      ∀ᶠ q in 𝓝ˢ (originalClosedEnd d true), actualOuterScalarCutoff G q = 1 :=
  (existsActualOuterScalarCutoff G).choose_spec

/-- Actual signed seam time, totalized only as the original partial inverse. -/
def actualOuterSignedTime (q : Ambient d) : ℝ :=
  ((originalSeamHomeomorph G true).symm q).2.val

theorem actualOuterSignedTime_smoothOn :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ (actualOuterSignedTime G)
      (originalSeamOpen G true) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : SeamTime d → ℝ) :=
    contMDiff_subtype_val
  have ht := (hv.comp contMDiff_snd).comp_contMDiffOn
    (originalSeamHomeomorph_symm_contMDiffOn G true)
  rw [originalSeamHomeomorph_target] at ht
  change ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ (actualOuterSignedTime G)
    (range (originalSeamMap d true))
  exact ht.congr (fun _ _ => rfl)

theorem actualOuterSignedTime_seam (p : UnitS3 × SeamTime d) :
    actualOuterSignedTime G (originalSeamMap d true p) = p.2.val := by
  change ((originalSeamHomeomorph G true).symm
    ((originalSeamHomeomorph G true) p)).2.val = _
  rw [(originalSeamHomeomorph G true).left_inv (mem_univ p)]

/-- Smooth flat-at-zero but nonconstant compact-side scale. -/
def actualCompactOuterScalar (q : Ambient d) : ℝ :=
  1 + actualOuterScalarCutoff G q * expNegInvGlue (-actualOuterSignedTime G q)

theorem actualCompactOuterScalar_positive (q : Ambient d) :
    0 < actualCompactOuterScalar G q := by
  have hc := (actualOuterScalarCutoff_properties G).2.1 q
  have he := expNegInvGlue.nonneg (-actualOuterSignedTime G q)
  dsimp only [actualCompactOuterScalar]
  linarith [mul_nonneg hc.1 he]

theorem actualCompactOuterScalar_smooth :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (actualCompactOuterScalar G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q
  by_cases hq : q ∈ tsupport (actualOuterScalarCutoff G)
  · have hU : q ∈ originalSeamOpen G true :=
      (actualOuterScalarCutoff_properties G).2.2.1 hq
    have ht := (actualOuterSignedTime_smoothOn G).contMDiffAt
      ((originalSeamOpen G true).isOpen.mem_nhds hU)
    exact contMDiffAt_const.add
      (((actualOuterScalarCutoff_properties G).1 q).mul
        ((show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff).comp_contMDiffAt ht.neg))
  · have hz := notMem_tsupport_iff_eventuallyEq.mp hq
    apply (contMDiffAt_const : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞
      (fun _ : Ambient d => (1 : ℝ)) q).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    change actualOuterScalarCutoff G y = 0 at hy
    simp only [actualCompactOuterScalar, hy, zero_mul, add_zero]

/-- Both entire original ends, with time zero retained. -/
theorem actualCompactOuterScalar_end (side : Bool) (p : UnitS3 × EndTime) :
    actualCompactOuterScalar G (originalEndWithZero d side p) = 1 := by
  cases side
  · have hc : actualOuterScalarCutoff G (originalEndWithZero d false p) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have ho := (actualOuterScalarCutoff_properties G).2.2.1 h
      have hi := originalClosedEnd_subset_seam G false (by
        rw [originalClosedEnd_eq_range]
        exact mem_range_self p)
      exact Set.disjoint_left.mp (originalSeam_ranges_disjoint d) ho hi
    simp only [actualCompactOuterScalar, hc, zero_mul, add_zero]
  · rw [← originalSeamMap_nonnegative_time d true p]
    rw [actualCompactOuterScalar, actualOuterSignedTime_seam]
    have ht : -(seamTimeOfEndTime d p.2).val ≤ 0 := neg_nonpos.mpr p.2.property
    rw [expNegInvGlue.zero_of_nonpos ht, mul_zero, add_zero]

/-- The actual scale exceeds one on arbitrarily narrow ORIGINAL compact
outer collars; no compact-time reparametrization is introduced. -/
theorem actualCompactOuterScalar_compact_nontrivial (r : ℝ) (hr : 0 < r) :
    ∃ p : UnitS3 × CollarTime (globalCollarWidth d),
      0 < p.2.val ∧ p.2.val < r ∧
      1 < actualCompactOuterScalar G (ambientCore d (globalOuterCollar d p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let s : UnitS3 := K (Circle.exp 0)
  let t0 : SeamTime d := seamTimeOfEndTime d endTimeZero
  have hC : originalSeamMap d true (s, t0) ∈ originalClosedEnd d true := by
    rw [originalSeamMap_nonnegative_time d true (s, endTimeZero),
      originalClosedEnd_eq_range]
    exact mem_range_self _
  have hbone : ∀ᶠ q in 𝓝 (originalSeamMap d true (s, t0)),
      actualOuterScalarCutoff G q = 1 :=
    (actualOuterScalarCutoff_properties G).2.2.2.filter_mono (nhds_le_nhdsSet hC)
  have hf : Continuous (fun t : SeamTime d => originalSeamMap d true (s, t)) :=
    (original_seam_immersion G true).contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hone : ∀ᶠ t : SeamTime d in 𝓝 t0,
      actualOuterScalarCutoff G (originalSeamMap d true (s, t)) = 1 :=
    hf.continuousAt hbone
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp hone
  let t : ℝ := min (r / 2) (min (eps / 2) (globalCollarWidth d / 2))
  have ht : 0 < t := lt_min (half_pos hr)
    (lt_min (half_pos heps) (half_pos (globalCollarWidth_properties d).1))
  have htr : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hteps : t < eps :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self heps)
  have htw : t < globalCollarWidth d :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
      (half_lt_self (globalCollarWidth_properties d).1)
  let ts : SeamTime d := ⟨-t, by change -globalCollarWidth d < -t; linarith⟩
  let tc : CollarTime (globalCollarWidth d) := ⟨t, ht.le, htw⟩
  have hdist : ts ∈ Metric.ball t0 eps := by
    change dist (-t) (0 : ℝ) < eps
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos ht] using hteps
  have hchi := hball hdist
  have heq : originalSeamMap d true (s, ts) = ambientCore d (globalOuterCollar d (s, tc)) := by
    change (if h : -t ≤ 0 then ambientCore d
      (globalOuterCollar d (s, compactSeamTime d ts h)) else _) = _
    rw [dif_pos (neg_nonpos.mpr ht.le)]
    have htime : compactSeamTime d ts (neg_nonpos.mpr ht.le) = tc := by
      apply Subtype.ext
      simp only [compactSeamTime, ts, tc, neg_neg]
    rw [htime]
  refine ⟨(s, tc), ht, htr, ?_⟩
  rw [← heq, actualCompactOuterScalar, hchi, one_mul, actualOuterSignedTime_seam]
  change 1 < 1 + expNegInvGlue (- -t)
  rw [neg_neg]
  exact lt_add_of_pos_right 1 (expNegInvGlue.pos_of_pos ht)

end KnotHolonomy.ContractRevision20261027.NativeActualCompactFrameScalar
end
end

/- BEGIN EXACT BODY 2: KnotHolonomy.ContractRevision20261027.NativeActualScaledAmbientGeometry -/
section

/-!
An actual smooth global scaled chart for the product complex two-plane bundle
on the ORIGINAL completed ambient manifold. The scale is the concrete smooth
positive function already constructed on the original seam. The total-space
topology and the physical Hermitian metric are the usual product ones; the
chart is allowed to be nonunitary on the compact side, exactly as in the
original FramedSU2BundleData contract. Its inverse is literally scale • v.

This module supplies the actual fiber/vector/smooth-bundle data. It does not
assert a reference, and does not replace the fixed E in any proved contract.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualCompactFrameScalar

namespace KnotHolonomy.ContractRevision20261027.NativeActualScaledAmbientGeometry

variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)

abbrev ActualScaledAmbientFiber := Bundle.Trivial (Ambient d) SU2Model

/-- The canonical product topology is explicitly bound, as for the qualified
original nonzero-domain × SU2Model frame supplier. -/
local instance actualCanonicalProductTopology : TopologicalSpace (Ambient d × SU2Model) :=
  @instTopologicalSpaceProd (Ambient d) SU2Model inferInstance inferInstance

/-- Exactly mathlib's original trivial-bundle total topology. -/
local instance actualCanonicalTotalTopology :
    TopologicalSpace (TotalSpace SU2Model (ActualScaledAmbientFiber (d := d))) :=
  @Bundle.Trivial.topologicalSpace (Ambient d) SU2Model inferInstance inferInstance

/-- Forward chart coordinates divide by the actual scale; the inverse frame
multiplies by that same scale. -/
def actualScaledAmbientProductHomeomorph :
    Ambient d × SU2Model ≃ₜ Ambient d × SU2Model where
  toFun p := (p.1, (actualCompactOuterScalar G p.1)⁻¹ • p.2)
  invFun p := (p.1, actualCompactOuterScalar G p.1 • p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · change actualCompactOuterScalar G p.1 • ((actualCompactOuterScalar G p.1)⁻¹ • p.2) = p.2
      rw [smul_smul, mul_inv_cancel₀ (actualCompactOuterScalar_positive G p.1).ne', one_smul]
  right_inv p := by
    apply Prod.ext
    · rfl
    · change (actualCompactOuterScalar G p.1)⁻¹ • (actualCompactOuterScalar G p.1 • p.2) = p.2
      rw [smul_smul, inv_mul_cancel₀ (actualCompactOuterScalar_positive G p.1).ne', one_smul]
  continuous_toFun := by
    letI := G.ambientCharts
    letI := G.ambientManifold
    exact continuous_fst.prodMk
      ((((actualCompactOuterScalar_smooth G).continuous.comp continuous_fst).inv₀
        (fun p => (actualCompactOuterScalar_positive G p.1).ne')).smul continuous_snd)
  continuous_invFun := by
    letI := G.ambientCharts
    letI := G.ambientManifold
    exact continuous_fst.prodMk
      (((actualCompactOuterScalar_smooth G).continuous.comp continuous_fst).smul continuous_snd)

def actualScaledAmbientTotalHomeomorph :
    TotalSpace SU2Model (ActualScaledAmbientFiber (d := d)) ≃ₜ Ambient d × SU2Model :=
  (Bundle.Trivial.homeomorphProd (Ambient d) SU2Model).trans
    (actualScaledAmbientProductHomeomorph G)

def actualScaledAmbientTrivialization :
    Trivialization SU2Model
      (TotalSpace.proj : TotalSpace SU2Model (ActualScaledAmbientFiber (d := d)) → Ambient d) :=
  { (actualScaledAmbientTotalHomeomorph G).toOpenPartialHomeomorph with
    baseSet := univ
    open_baseSet := isOpen_univ
    source_eq := by simp
    target_eq := by simp
    proj_toFun := fun _ _ => rfl }

theorem actualScaledAmbientTrivialization_apply
    (p : TotalSpace SU2Model (ActualScaledAmbientFiber (d := d))) :
    actualScaledAmbientTrivialization G p =
      (p.proj, (actualCompactOuterScalar G p.proj)⁻¹ • p.snd) := rfl

instance actualScaledAmbientTrivialization_complexLinear :
    (actualScaledAmbientTrivialization G).IsLinear ℂ where
  linear p _ :=
    ⟨fun v w => smul_add _ v w, fun c v => smul_comm _ c v⟩

instance actualScaledAmbientTrivialization_realLinear :
    (actualScaledAmbientTrivialization G).IsLinear ℝ where
  linear p _ :=
    ⟨fun v w => smul_add _ v w, fun c v => smul_comm _ c v⟩

def actualScaledAmbientFiberBundle :
    FiberBundle SU2Model (ActualScaledAmbientFiber (d := d)) where
  totalSpaceMk_isInducing' p :=
    (Bundle.Trivial.homeomorphProd (Ambient d) SU2Model).symm.isInducing.comp
      (isInducing_const_prod.2 .id)
  trivializationAtlas' := {actualScaledAmbientTrivialization G}
  trivializationAt' := fun _ => actualScaledAmbientTrivialization G
  mem_baseSet_trivializationAt' := fun p => mem_univ p
  trivialization_mem_atlas' := fun _ => mem_singleton _

private theorem scaledSelfTransition (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 SU2Model]
    [(actualScaledAmbientTrivialization G).IsLinear 𝕜] (p : Ambient d) :
    (actualScaledAmbientTrivialization G).coordChangeL 𝕜
      (actualScaledAmbientTrivialization G) p = ContinuousLinearEquiv.refl 𝕜 SU2Model := by
  apply ContinuousLinearEquiv.ext
  funext v
  rw [Trivialization.coordChangeL_apply' _ _ ⟨mem_univ p, mem_univ p⟩ v]
  exact congrArg Prod.snd ((actualScaledAmbientTrivialization G).toOpenPartialHomeomorph.right_inv
    (show (p, v) ∈ (actualScaledAmbientTrivialization G).target from mem_univ _))

theorem actualScaledAmbientComplexVectorBundle :
    letI := actualScaledAmbientFiberBundle G
    VectorBundle ℂ SU2Model (ActualScaledAmbientFiber (d := d)) := by
  letI := actualScaledAmbientFiberBundle G
  refine { trivialization_linear' := ?_, continuousOn_coordChange' := ?_ }
  · rintro e ⟨he⟩
    change e = actualScaledAmbientTrivialization G at he
    subst e
    infer_instance
  · rintro e f ⟨he⟩ ⟨hf⟩
    change e = actualScaledAmbientTrivialization G at he
    change f = actualScaledAmbientTrivialization G at hf
    subst e
    subst f
    simp only [scaledSelfTransition G ℂ]
    exact continuous_const.continuousOn

theorem actualScaledAmbientRealVectorBundle :
    letI := actualScaledAmbientFiberBundle G
    VectorBundle ℝ SU2Model (ActualScaledAmbientFiber (d := d)) := by
  letI := actualScaledAmbientFiberBundle G
  refine { trivialization_linear' := ?_, continuousOn_coordChange' := ?_ }
  · rintro e ⟨he⟩
    change e = actualScaledAmbientTrivialization G at he
    subst e
    infer_instance
  · rintro e f ⟨he⟩ ⟨hf⟩
    change e = actualScaledAmbientTrivialization G at he
    change f = actualScaledAmbientTrivialization G at hf
    subst e
    subst f
    simp only [scaledSelfTransition G ℝ]
    exact continuous_const.continuousOn

theorem actualScaledAmbientSmoothVectorBundle :
    letI := G.ambientCharts
    letI := actualScaledAmbientFiberBundle G
    letI := actualScaledAmbientRealVectorBundle G
    ContMDiffVectorBundle ∞ SU2Model (ActualScaledAmbientFiber (d := d)) (𝓡 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := actualScaledAmbientFiberBundle G
  letI := actualScaledAmbientRealVectorBundle G
  refine { contMDiffOn_coordChangeL := ?_ }
  rintro e f ⟨he⟩ ⟨hf⟩
  change e = actualScaledAmbientTrivialization G at he
  change f = actualScaledAmbientTrivialization G at hf
  subst e
  subst f
  simp only [scaledSelfTransition G ℝ]
  exact contMDiff_const.contMDiffOn

theorem actualScaledAmbientTrivialization_memAtlas :
    letI := actualScaledAmbientFiberBundle G
    MemTrivializationAtlas (actualScaledAmbientTrivialization G) := by
  letI := actualScaledAmbientFiberBundle G
  exact ⟨mem_singleton _⟩

theorem actualScaledAmbientTrivialization_symmL (p : Ambient d) (v : SU2Model) :
    (actualScaledAmbientTrivialization G).symmL ℂ p v = actualCompactOuterScalar G p • v := by
  rw [Trivialization.symmL_apply _ (mem_univ p) v]
  have h := (actualScaledAmbientTrivialization G).symm_apply_apply_mk
    (mem_univ p) (actualCompactOuterScalar G p • v)
  rw [actualScaledAmbientTrivialization_apply] at h
  simp only [smul_smul, inv_mul_cancel₀ (actualCompactOuterScalar_positive G p).ne', one_smul] at h
  exact h

/-- The physical fiber vector is smooth for the actual scaled atlas. -/
theorem actualScaledAmbientPhysical_smooth :
    letI := G.ambientCharts
    letI := actualScaledAmbientFiberBundle G
    letI := actualScaledAmbientRealVectorBundle G
    letI := actualScaledAmbientSmoothVectorBundle G
    letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
      (F := SU2Model) (E := ActualScaledAmbientFiber (d := d))
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun p : TotalSpace SU2Model (ActualScaledAmbientFiber (d := d)) => p.snd) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := actualScaledAmbientFiberBundle G
  letI := actualScaledAmbientRealVectorBundle G
  letI := actualScaledAmbientSmoothVectorBundle G
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := ActualScaledAmbientFiber (d := d))
  letI := actualScaledAmbientTrivialization_memAtlas G
  have hc := ((actualScaledAmbientTrivialization G).contMDiff_iff (n := ∞)
    (fun p : TotalSpace SU2Model (ActualScaledAmbientFiber (d := d)) =>
      (show p ∈ (actualScaledAmbientTrivialization G).source from mem_univ p))).mp
        (contMDiff_id (I := (𝓡 4).prod 𝓘(ℝ, SU2Model)))
  have hs := ((actualCompactOuterScalar_smooth G).comp hc.1).smul hc.2
  apply hs.congr
  intro p
  symm
  change actualCompactOuterScalar G p.proj •
    ((actualCompactOuterScalar G p.proj)⁻¹ • p.snd) = p.snd
  rw [smul_smul, mul_inv_cancel₀ (actualCompactOuterScalar_positive G p.proj).ne', one_smul]

theorem actualScaledAmbientNormSquare_smooth :
    letI := G.ambientCharts
    letI := actualScaledAmbientFiberBundle G
    letI := actualScaledAmbientRealVectorBundle G
    letI := actualScaledAmbientSmoothVectorBundle G
    letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
      (F := SU2Model) (E := ActualScaledAmbientFiber (d := d))
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ) ∞
      (fun p : TotalSpace SU2Model (ActualScaledAmbientFiber (d := d)) => ‖p.snd‖ ^ 2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := actualScaledAmbientFiberBundle G
  letI := actualScaledAmbientRealVectorBundle G
  letI := actualScaledAmbientSmoothVectorBundle G
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := ActualScaledAmbientFiber (d := d))
  exact (contDiff_norm_sq ℂ).contMDiff.comp (actualScaledAmbientPhysical_smooth G)

theorem actualScaledAmbientFirstGram (p : Ambient d) :
    inner ℂ ((actualScaledAmbientTrivialization G).symmL ℂ p
      (EuclideanSpace.basisFun (Fin 2) ℂ 0))
      ((actualScaledAmbientTrivialization G).symmL ℂ p
        (EuclideanSpace.basisFun (Fin 2) ℂ 0)) =
      (actualCompactOuterScalar G p : ℂ) ^ 2 := by
  simp only [actualScaledAmbientTrivialization_symmL]
  rw [inner_self_eq_norm_sq_to_K,
    norm_smul, (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one 0,
    mul_one, Real.norm_eq_abs, abs_of_pos (actualCompactOuterScalar_positive G p)]
  rfl

end KnotHolonomy.ContractRevision20261027.NativeActualScaledAmbientGeometry
end
end

/- BEGIN EXACT BODY 3: KnotHolonomy.ContractRevision20261027.NativeActualOriginalModelDeterminant -/
section

/-!
The complex continuous alternating model determinant is pulled back from an
actual original SU(2) fiber at its prescribed outer time-zero frame. Its
coordinate formula, normalization and nonvanishing follow from the original
bundle's literal fields. This fixes a model determinant for an admissible
product-bundle witness without postulating new determinant data.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalModelDeterminant

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

def actualOriginalModelDeterminant : SU2Model [⋀^Fin 2]→L[ℂ] ℂ := by
  letI := G.ambientCharts
  let p : UnitS3 × EndTime := (K 1, endTimeZero)
  exact (E.bundle.determinant (outerEnd d p)).compContinuousLinearMap
    (E.outer.symmL ℂ (outerEnd d p))

theorem actualOriginalModelDeterminant_frame (v w : SU2Model) :
    letI := G.ambientCharts
    actualOriginalModelDeterminant G E ![v, w] =
      E.bundle.determinant (outerEnd d (K 1, endTimeZero))
        ![E.outer.symmL ℂ (outerEnd d (K 1, endTimeZero)) v,
          E.outer.symmL ℂ (outerEnd d (K 1, endTimeZero)) w] := by
  letI := G.ambientCharts
  rw [actualOriginalModelDeterminant, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have he : (E.outer.symmL ℂ (outerEnd d (K 1, endTimeZero))) ∘ ![v, w] =
      ![E.outer.symmL ℂ (outerEnd d (K 1, endTimeZero)) v,
        E.outer.symmL ℂ (outerEnd d (K 1, endTimeZero)) w] := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (E.bundle.determinant (outerEnd d (K 1, endTimeZero))) he

theorem actualOriginalModelDeterminant_apply (v w : SU2Model) :
    actualOriginalModelDeterminant G E ![v, w] = v 0 * w 1 - v 1 * w 0 := by
  letI := G.ambientCharts
  rw [actualOriginalModelDeterminant_frame]
  exact E.outer_determinant (K 1, endTimeZero) v w

private theorem originalFrameNormSquare (v : SU2Model) :
    letI := G.ambientCharts
    ‖E.outer.symmL ℂ (outerEnd d (K 1, endTimeZero)) v‖ ^ 2 = ‖v‖ ^ 2 := by
  letI := G.ambientCharts
  have h := congrArg (RCLike.re : ℂ → ℝ) (E.outer_unitary (K 1, endTimeZero) v v)
  simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using h

theorem actualOriginalModelDeterminant_normalized (v w : SU2Model) :
    ‖actualOriginalModelDeterminant G E ![v, w]‖ ^ 2 =
      ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2 := by
  letI := G.ambientCharts
  rw [actualOriginalModelDeterminant_frame, E.bundle.determinant_normalized,
    originalFrameNormSquare G E v, originalFrameNormSquare G E w,
    E.outer_unitary (K 1, endTimeZero) v w]

theorem actualOriginalModelDeterminant_nonzero : actualOriginalModelDeterminant G E ≠ 0 := by
  intro h
  have hv := congrArg (fun D : SU2Model [⋀^Fin 2]→L[ℂ] ℂ =>
    D ![EuclideanSpace.basisFun (Fin 2) ℂ 0, EuclideanSpace.basisFun (Fin 2) ℂ 1]) h
  rw [actualOriginalModelDeterminant_apply] at hv
  norm_num [EuclideanSpace.basisFun_apply] at hv

/-- Smoothness for actual physical model sections, proved by the literal
coordinate polynomial of the same pulled-back determinant. -/
theorem actualOriginalModelDeterminant_smooth
    (s t : Ambient d → SU2Model)
    (hs : letI := G.ambientCharts; ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ s)
    (ht : letI := G.ambientCharts; ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ t) :
    letI := G.ambientCharts
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun q => actualOriginalModelDeterminant G E ![s q, t q]) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := (KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.modelDeterminant.contMDiff.comp hs).clm_apply ht
  apply h.congr
  intro q
  simp only [Function.comp_apply, actualOriginalModelDeterminant_apply,
    KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.modelDeterminant_apply]

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalModelDeterminant
end
end

/- BEGIN EXACT BODY 4: KnotHolonomy.ContractRevision20261027.NativeActualScaledSU2Bundle -/
section

/-!
A concrete member of the ORIGINAL FramedSU2Bundle type on the original ambient
manifold. Its physical metric is the standard Hermitian metric on ℂ², its
determinant is the normalized original model determinant, and both prescribed
frames use the actual positive compact-side scale. The scale equals one on
both whole original ends, so every original end-unitary and determinant-one
field is proved literally, with the original EndTime including zero.

This is an admissible witness for an audit of universally quantified reference
existence. It is not substituted for a fixed E to prove any existing theorem.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261027.NativeActualCompactFrameScalar
open KnotHolonomy.ContractRevision20261027.NativeActualScaledAmbientGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalModelDeterminant

namespace KnotHolonomy.ContractRevision20261027.NativeActualScaledSU2Bundle

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

local instance actualCanonicalProductTopology : TopologicalSpace (Ambient d × SU2Model) :=
  @instTopologicalSpaceProd (Ambient d) SU2Model inferInstance inferInstance

local instance actualCanonicalTotalTopology :
    TopologicalSpace (TotalSpace SU2Model (ActualScaledAmbientFiber (d := d))) :=
  @Bundle.Trivial.topologicalSpace (Ambient d) SU2Model inferInstance inferInstance

/-- The complete literal native rank-two Hermitian bundle carrier. -/
def actualScaledNativeSU2Bundle : letI := G.ambientCharts; NativeSU2Bundle.{0} (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := actualScaledAmbientFiberBundle G
  letI := actualScaledAmbientComplexVectorBundle G
  letI := actualScaledAmbientRealVectorBundle G
  letI := actualScaledAmbientSmoothVectorBundle G
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := ActualScaledAmbientFiber (d := d))
  refine {
    Fiber := ActualScaledAmbientFiber (d := d)
    normedFiber := fun _ => inferInstance
    hermitianFiber := fun _ => inferInstance
    realNormedFiber := fun _ => inferInstance
    scalarTower := fun _ => inferInstance
    totalTopology := inferInstance
    fiberBundle := actualScaledAmbientFiberBundle G
    complexVectorBundle := actualScaledAmbientComplexVectorBundle G
    realVectorBundle := actualScaledAmbientRealVectorBundle G
    smoothVectorBundle := actualScaledAmbientSmoothVectorBundle G
    normSquare_smooth := actualScaledAmbientNormSquare_smooth G
    determinant := fun _ => actualOriginalModelDeterminant G E
    determinant_nonzero := fun _ => actualOriginalModelDeterminant_nonzero G E
    determinant_normalized := fun _ v w => actualOriginalModelDeterminant_normalized G E v w
    determinant_smooth := ?_
  }
  intro s t hs ht
  have hs' := (actualScaledAmbientPhysical_smooth G).comp hs
  have ht' := (actualScaledAmbientPhysical_smooth G).comp ht
  exact actualOriginalModelDeterminant_smooth G E s t hs' ht'

/-- Both frames are actual charts in the actual smooth atlas. Their original
end-unitary/determinant-one fields hold for every original nonnegative time. -/
def actualScaledFramedSU2Bundle : FramedSU2Bundle.{0} d G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  refine {
    bundle := actualScaledNativeSU2Bundle G E
    outer := actualScaledAmbientTrivialization G
    inner := actualScaledAmbientTrivialization G
    outerLinear := actualScaledAmbientTrivialization_complexLinear G
    innerLinear := actualScaledAmbientTrivialization_complexLinear G
    outerAtlas := actualScaledAmbientTrivialization_memAtlas G
    innerAtlas := actualScaledAmbientTrivialization_memAtlas G
    outer_end := subset_univ _
    inner_end := subset_univ _
    outer_unitary := ?_
    inner_unitary := ?_
    outer_determinant := ?_
    inner_determinant := ?_
  }
  · intro p v w
    have h := actualCompactOuterScalar_end G true p
    change actualCompactOuterScalar G (outerEnd d p) = 1 at h
    change inner ℂ ((actualScaledAmbientTrivialization G).symmL ℂ (outerEnd d p) v)
      ((actualScaledAmbientTrivialization G).symmL ℂ (outerEnd d p) w) = inner ℂ v w
    simp only [actualScaledAmbientTrivialization_symmL, h, one_smul]
  · intro p v w
    have h := actualCompactOuterScalar_end G false p
    change actualCompactOuterScalar G (innerEndMap d p) = 1 at h
    change inner ℂ ((actualScaledAmbientTrivialization G).symmL ℂ (innerEndMap d p) v)
      ((actualScaledAmbientTrivialization G).symmL ℂ (innerEndMap d p) w) = inner ℂ v w
    simp only [actualScaledAmbientTrivialization_symmL, h, one_smul]
  · intro p v w
    have h := actualCompactOuterScalar_end G true p
    change actualCompactOuterScalar G (outerEnd d p) = 1 at h
    change actualOriginalModelDeterminant G E
      ![(actualScaledAmbientTrivialization G).symmL ℂ (outerEnd d p) v,
        (actualScaledAmbientTrivialization G).symmL ℂ (outerEnd d p) w] = _
    simp only [actualScaledAmbientTrivialization_symmL, h, one_smul,
      actualOriginalModelDeterminant_apply]
  · intro p v w
    have h := actualCompactOuterScalar_end G false p
    change actualCompactOuterScalar G (innerEndMap d p) = 1 at h
    change actualOriginalModelDeterminant G E
      ![(actualScaledAmbientTrivialization G).symmL ℂ (innerEndMap d p) v,
        (actualScaledAmbientTrivialization G).symmL ℂ (innerEndMap d p) w] = _
    simp only [actualScaledAmbientTrivialization_symmL, h, one_smul,
      actualOriginalModelDeterminant_apply]

theorem actualScaledFramedSU2Bundle_outer_symmL (q : Ambient d) (v : SU2Model) :
    letI := G.ambientCharts
    (actualScaledFramedSU2Bundle G E).outer.symmL ℂ q v =
      actualCompactOuterScalar G q • v := by
  letI := G.ambientCharts
  exact actualScaledAmbientTrivialization_symmL G q v

theorem actualScaledFramedSU2Bundle_inner_symmL (q : Ambient d) (v : SU2Model) :
    letI := G.ambientCharts
    (actualScaledFramedSU2Bundle G E).inner.symmL ℂ q v =
      actualCompactOuterScalar G q • v := by
  letI := G.ambientCharts
  exact actualScaledAmbientTrivialization_symmL G q v

/-- The actual original first-frame Gram coefficient is precisely the square
of the concrete scale on the whole original ambient space. -/
theorem actualScaledFramedSU2Bundle_outer_firstGram (q : Ambient d) :
    letI := G.ambientCharts
    inner ℂ ((actualScaledFramedSU2Bundle G E).outer.symmL ℂ q
      (EuclideanSpace.basisFun (Fin 2) ℂ 0))
      ((actualScaledFramedSU2Bundle G E).outer.symmL ℂ q
        (EuclideanSpace.basisFun (Fin 2) ℂ 0)) =
      (actualCompactOuterScalar G q : ℂ) ^ 2 := by
  letI := G.ambientCharts
  exact actualScaledAmbientFirstGram G q

end KnotHolonomy.ContractRevision20261027.NativeActualScaledSU2Bundle
end
end

/- BEGIN EXACT BODY 5: KnotHolonomy.ContractRevision20261027.NativeActualCompactFrameVariation -/
section

/-!
The actual compact-side scale has a nonzero Gram derivative arbitrarily close
to the ORIGINAL outer boundary. This is derived from its proved actual values
and the mean value theorem along the original signed seam, not postulated as
an extra condition on a bundle. The total extension of the seam curve below
is used only where its real argument belongs to the original SeamTime.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261027.NativeActualCompactFrameScalar

namespace KnotHolonomy.ContractRevision20261027.NativeActualCompactFrameVariation

variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)

def actualOuterSeamRealCurve (s : UnitS3) : ℝ → Ambient d :=
  Function.extend (Subtype.val : SeamTime d → ℝ)
    (fun t => (originalSeamHomeomorph G true) (s, t))
    (fun _ => outerEnd d (s, endTimeZero))

theorem actualOuterSeamRealCurve_apply (s : UnitS3) (t : SeamTime d) :
    actualOuterSeamRealCurve G s t.val = originalSeamMap d true (s, t) :=
  Subtype.val_injective.extend_apply _ _ t

theorem actualOuterSeamRealCurve_smoothAt (s : UnitS3) (t : ℝ)
    (ht : -globalCollarWidth d < t) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt 𝓘(ℝ) (𝓡 4) ∞ (actualOuterSeamRealCurve G s) t := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let u : SeamTime d := ⟨t, ht⟩
  apply (contMDiffAt_subtype_iff (x := u)).mp
  have he : (fun v : SeamTime d => actualOuterSeamRealCurve G s v.val) =
      (fun v : SeamTime d => originalSeamMap d true (s, v)) := by
    funext v
    exact actualOuterSeamRealCurve_apply G s v
  rw [he]
  exact ((original_seam_immersion G true).contMDiff.comp
    (contMDiff_const.prodMk contMDiff_id)).contMDiffAt

theorem actualOuterSeamRealCurve_compact (s : UnitS3) (t : ℝ)
    (ht : -globalCollarWidth d < t) (ht0 : t ≤ 0) :
    actualOuterSeamRealCurve G s t =
      ambientCore d (globalOuterCollar d (s, ⟨-t, neg_nonneg.mpr ht0, by linarith⟩)) := by
  let u : SeamTime d := ⟨t, ht⟩
  change actualOuterSeamRealCurve G s u.val = _
  rw [actualOuterSeamRealCurve_apply]
  change (if h : t ≤ 0 then ambientCore d
    (globalOuterCollar d (s, compactSeamTime d u h)) else _) = _
  rw [dif_pos ht0]
  rfl

theorem actualOuterSeamRealCurve_zero (s : UnitS3) :
    actualOuterSeamRealCurve G s 0 = outerEnd d (s, endTimeZero) := by
  change actualOuterSeamRealCurve G s (seamTimeOfEndTime d endTimeZero).val = _
  rw [actualOuterSeamRealCurve_apply]
  exact originalSeamMap_nonnegative_time d true (s, endTimeZero)

/-- The literal squared Gram coefficient of a frame multiplied by the actual
positive real scalar. -/
def actualCompactOuterGram (q : Ambient d) : ℂ :=
  (actualCompactOuterScalar G q : ℂ) ^ 2

theorem actualCompactOuterGram_smooth :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (actualCompactOuterGram G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := Complex.ofRealCLM.contMDiff.comp ((actualCompactOuterScalar_smooth G).pow 2)
  apply h.congr
  intro q
  exact (Complex.ofReal_pow (actualCompactOuterScalar G q) 2).symm

theorem actualCompactOuterGram_end (s : UnitS3) :
    actualCompactOuterGram G (outerEnd d (s, endTimeZero)) = 1 := by
  have hs := actualCompactOuterScalar_end G true (s, endTimeZero)
  change actualCompactOuterScalar G (outerEnd d (s, endTimeZero)) = 1 at hs
  simp only [actualCompactOuterGram, hs, Complex.ofReal_one, one_pow]

/-- A genuine nonzero ambient derivative is supplied at an actual compact
collar point for every positive width. No derivative is assumed as input. -/
theorem actualCompactOuterGram_derivative_variation (r : ℝ) (hr : 0 < r) :
    letI := G.ambientCharts
    ∃ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r ∧
      ∃ z : TangentSpace (𝓡 4) (ambientCore d (globalOuterCollar d p)),
        mvfderiv (𝓡 4) (actualCompactOuterGram G)
          (ambientCore d (globalOuterCollar d p)) z ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  by_contra h
  push_neg at h
  obtain ⟨p, hp0, hpr, hpval⟩ := actualCompactOuterScalar_compact_nontrivial G r hr
  let t : ℝ := p.2.val
  have ht0 : 0 < t := hp0
  have htδ : t < globalCollarWidth d := p.2.property.2
  let f : ℝ → ℂ := actualCompactOuterGram G ∘ actualOuterSeamRealCurve G p.1
  have hf (a : ℝ) (ha : a ∈ Icc (-t) 0) :
      ContDiffAt ℝ ∞ f a := by
    have haδ : -globalCollarWidth d < a := by linarith [ha.1]
    exact ((actualCompactOuterGram_smooth G).contMDiffAt.comp a
      (actualOuterSeamRealCurve_smoothAt G p.1 a haδ)).contDiffAt
  have hz (a : ℝ) (ha : a ∈ Ico (-t) 0) : HasDerivAt f 0 a := by
    have haδ : -globalCollarWidth d < a := by linarith [ha.1]
    let qa : UnitS3 × CollarTime (globalCollarWidth d) :=
      (p.1, ⟨-a, by linarith [ha.2], by linarith⟩)
    have hqar : qa.2.val < r := by
      change -a < r
      linarith [ha.1]
    have heq : actualOuterSeamRealCurve G p.1 a =
        ambientCore d (globalOuterCollar d qa) :=
      actualOuterSeamRealCurve_compact G p.1 a haδ ha.2.le
    have hzero : mvfderiv (𝓡 4) (actualCompactOuterGram G)
        (actualOuterSeamRealCurve G p.1 a) = 0 := by
      rw [heq]
      ext v
      exact h qa hqar v
    have hc := mvfderiv_comp a
      ((actualCompactOuterGram_smooth G).contMDiffAt.mdifferentiableAt (by simp))
      ((actualOuterSeamRealCurve_smoothAt G p.1 a haδ).mdifferentiableAt (by simp))
    rw [hzero, ContinuousLinearMap.zero_comp] at hc
    have hev := congrArg
      (fun L : TangentSpace 𝓘(ℝ) a →L[ℝ] ℂ =>
        L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm 1)) hc
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hev
    change (fderiv ℝ f a)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) a)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm 1)) = 0 at hev
    rw [ContinuousLinearEquiv.apply_symm_apply] at hev
    have hd : deriv f a = 0 := by
      simpa only [f, fderiv_apply_one_eq_deriv] using hev
    have hdiff := (hf a ⟨ha.1, ha.2.le⟩).differentiableAt (by simp)
    exact hd ▸ hdiff.hasDerivAt
  have hcont : ContinuousOn f (Icc (-t) 0) :=
    fun a ha => (hf a ha).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun a ha => (hz a ha).hasDerivWithinAt)
    0 (show (0 : ℝ) ∈ Icc (-t) 0 from ⟨by linarith, le_rfl⟩)
  have hleft : actualOuterSeamRealCurve G p.1 (-t) =
      ambientCore d (globalOuterCollar d p) := by
    apply (actualOuterSeamRealCurve_compact G p.1 (-t) (by linarith) (by linarith)).trans
    apply congrArg (fun u => ambientCore d (globalOuterCollar d u))
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp only [neg_neg, t]
  change actualCompactOuterGram G (actualOuterSeamRealCurve G p.1 0) =
    actualCompactOuterGram G (actualOuterSeamRealCurve G p.1 (-t)) at hconst
  rw [actualOuterSeamRealCurve_zero, actualCompactOuterGram_end, hleft] at hconst
  have he := congrArg Complex.re hconst
  simp only [actualCompactOuterGram, ← Complex.ofReal_pow, Complex.one_re,
    Complex.ofReal_re] at he
  nlinarith

end KnotHolonomy.ContractRevision20261027.NativeActualCompactFrameVariation
end
end

/- BEGIN EXACT BODY 6: KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceNecessity -/
section

/-!
An exact necessity audit for the ORIGINAL ambient framed-reference predicate.
The original compatibility laws are stated on globally smooth sections. We
localize them by an actual smooth bump and native connection locality, then
apply them to the literal original end trivializations on their true baseSets.
Thus a connection satisfying the original compact-collar parallelism must
annihilate every derivative of those actual frame Gram coefficients there.

This is not a construction of a reference, nor an extra assumption imposed on
E, nor a change to either original frame. The original end-unitarity fields
only cover the completed ends; this module keeps the compact-collar necessity
explicit so it cannot be silently inferred from the end fields.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility
open ASDCharacteristicNumbers

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceNecessity

section LocalCompatibility
universe u
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  (F : NativeSU2Bundle.{u} M)

/-- Actual local sections are globalized without changing their germ. -/
private theorem globalSectionGerm (U : Set M) (hU : IsOpen U) (x : M) (hx : x ∈ U)
    (s : (y : M) → F.Fiber y)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace SU2Model F.Fiber)) U) :
    ∃ t : (y : M) → F.Fiber y,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun y => (⟨y, t y⟩ : TotalSpace SU2Model F.Fiber)) ∧
      ∀ᶠ y in 𝓝 x, t y = s y := by
  have hd : Disjoint Uᶜ ({x} : Set M) := by
    apply Set.disjoint_left.mpr
    intro y hy hyx
    exact hy (by simpa only [Set.mem_singleton_iff.mp hyx] using hx)
  obtain ⟨b, hbzero, hbone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      hU.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : M → ℝ) ⊆ U := by
    intro y hy
    by_contra hout
    have he : (b : M → ℝ) =ᶠ[𝓝 y] (0 : M → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  refine ⟨fun y => b y • s y,
    ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn hU hbsupp hs, ?_⟩
  have hone : ∀ᶠ y in 𝓝 x, b y = 1 :=
    hbone.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))
  filter_upwards [hone] with y hy
  rw [hy, one_smul]

/-- The original global Hermitian law implies its genuine local-section law;
no local compatibility is added as a new assumption. -/
theorem actualLocalHermitianIdentity
    (A : CovariantDerivative (𝓡 4) SU2Model F.Fiber)
    (hA : ∀ s t : (y : M) → F.Fiber y,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun y => (⟨y, s y⟩ : TotalSpace SU2Model F.Fiber)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun y => (⟨y, t y⟩ : TotalSpace SU2Model F.Fiber)) →
      ∀ (x : M) (v : TangentSpace (𝓡 4) x),
      mvfderiv (𝓡 4) (fun y => inner ℂ (s y) (t y)) x v =
        inner ℂ (A s x v) (t x) + inner ℂ (s x) (A t x v))
    (U : Set M) (hU : IsOpen U) (x : M) (hx : x ∈ U)
    (s t : (y : M) → F.Fiber y)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace SU2Model F.Fiber)) U)
    (ht : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun y => (⟨y, t y⟩ : TotalSpace SU2Model F.Fiber)) U)
    (v : TangentSpace (𝓡 4) x) :
    mvfderiv (𝓡 4) (fun y => inner ℂ (s y) (t y)) x v =
      inner ℂ (A s x v) (t x) + inner ℂ (s x) (A t x v) := by
  obtain ⟨s', hs', hsgerm⟩ := globalSectionGerm F U hU x hx s hs
  obtain ⟨t', ht', htgerm⟩ := globalSectionGerm F U hU x hx t ht
  have hsder := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hs'.contMDiffAt.mdifferentiableAt (by simp))
    ((hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    Filter.univ_mem hsgerm
  have htder := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (ht'.contMDiffAt.mdifferentiableAt (by simp))
    ((ht.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    Filter.univ_mem htgerm
  have hg : (fun y => inner ℂ (s' y) (t' y)) =ᶠ[𝓝 x]
      (fun y => inner ℂ (s y) (t y)) := by
    filter_upwards [hsgerm, htgerm] with y hys hyt
    rw [hys, hyt]
  have hh := hA s' t' hs' ht' x v
  rw [actual_mvfderiv_congr hg, hsder, htder,
    hsgerm.self_of_nhds, htgerm.self_of_nhds] at hh
  exact hh

/-- Smoothness is supplied by the actual original chart in its own atlas. -/
theorem actualFrameSection_smoothOn
    (e : Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model F.Fiber → M))
    [e.IsLinear ℂ] [MemTrivializationAtlas e] (v : SU2Model) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun y => (⟨y, e.symmL ℂ y v⟩ : TotalSpace SU2Model F.Fiber)) e.baseSet := by
  exact (actualFrameInverseTotal_contMDiffOn F e).comp
    (contMDiffOn_id.prodMk
      (contMDiffOn_const : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
        (fun _ : M => v) e.baseSet)) (fun y hy => hy)

end LocalCompatibility

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- Literal Gram-derivative identity in either given original frame, proved
from original global compatibility rather than assumed on the frame. -/
theorem actualAmbientFrameGramDerivative (A : ASDReference.AmbientConnection E)
    (hA : ASDReference.AmbientSU2Condition E A)
    (e : letI := G.ambientCharts;
      Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
    [e.IsLinear ℂ] [MemTrivializationAtlas e]
    (x : Ambient d) (hx : x ∈ e.baseSet) (v w : SU2Model) :
    letI := G.ambientCharts
    ∀ z : TangentSpace (𝓡 4) x,
    mvfderiv (𝓡 4) (fun y => inner ℂ (e.symmL ℂ y v) (e.symmL ℂ y w)) x z =
      inner ℂ (A (fun y => e.symmL ℂ y v) x z) (e.symmL ℂ x w) +
        inner ℂ (e.symmL ℂ x v) (A (fun y => e.symmL ℂ y w) x z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro z
  exact actualLocalHermitianIdentity E.bundle A hA.2.1 e.baseSet e.open_baseSet x hx
    (fun y => e.symmL ℂ y v) (fun y => e.symmL ℂ y w)
    (actualFrameSection_smoothOn E.bundle e v)
    (actualFrameSection_smoothOn E.bundle e w) z

/-- A genuine reference forces zero Gram derivatives on a positive-width
original compact collar in BOTH prescribed original frames. -/
theorem actualAmbientFramedReference_compactGram
    (A : ASDReference.AmbientConnection E) (hA : AmbientFramedReference E A) :
    letI := G.ambientCharts
    ∃ r : ℝ, 0 < r ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
        ∀ (v w : SU2Model) (z : TangentSpace (𝓡 4) (ambientCore d (globalOuterCollar d p))),
        mvfderiv (𝓡 4)
          (fun y => inner ℂ (E.outer.symmL ℂ y v) (E.outer.symmL ℂ y w))
          (ambientCore d (globalOuterCollar d p)) z = 0) ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
        ∀ (v w : SU2Model) (z : TangentSpace (𝓡 4) (ambientCore d (globalInnerCollar d p))),
        mvfderiv (𝓡 4)
          (fun y => inner ℂ (E.inner.symmL ℂ y v) (E.inner.symmL ℂ y w))
          (ambientCore d (globalInnerCollar d p)) z = 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨hSU, _, r, hr, ho, hi⟩ := hA
  refine ⟨r, hr, ?_, ?_⟩
  · intro p hp v w z
    obtain ⟨hx, hz⟩ := ho p hp
    rw [actualAmbientFrameGramDerivative G E A hSU E.outer _ hx v w z,
      hz v, hz w]
    simp
  · intro p hp v w z
    obtain ⟨hx, hz⟩ := hi p hp
    rw [actualAmbientFrameGramDerivative G E A hSU E.inner _ hx v w z,
      hz v, hz w]
    simp

/-- An actual nonzero Gram derivative arbitrarily close on the compact side
rules out the original predicate. This diagnostic keeps the given E and frame;
it neither declares such variation to exist nor changes the requested goal. -/
theorem noAmbientFramedReference_of_compactOuterGramVariation
    (hvariation : letI := G.ambientCharts;
      ∀ r : ℝ, 0 < r →
      ∃ (p : UnitS3 × CollarTime (globalCollarWidth d)), p.2.val < r ∧
        ∃ (v w : SU2Model) (z : TangentSpace (𝓡 4) (ambientCore d (globalOuterCollar d p))),
        mvfderiv (𝓡 4)
          (fun y => inner ℂ (E.outer.symmL ℂ y v) (E.outer.symmL ℂ y w))
          (ambientCore d (globalOuterCollar d p)) z ≠ 0) :
    ¬ ∃ A : ASDReference.AmbientConnection E, AmbientFramedReference E A := by
  letI := G.ambientCharts
  rintro ⟨A, hA⟩
  obtain ⟨r, hr, ho, _⟩ := actualAmbientFramedReference_compactGram G E A hA
  obtain ⟨p, hp, v, w, z, hz⟩ := hvariation r hr
  exact hz (ho p hp v w z)

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceNecessity
end
end

/- BEGIN EXACT BODY 7: KnotHolonomy.ContractRevision20261027.NativeActualReducedLineCoordinates -/
section

/-!
Actual unit coordinates on the literal reduced fiber of the SAME constructed
Raw. The original range of surfaceProjection is retained. Its unit vector is
the already constructed original ambient section normalized in E's original
Hermitian metric; no independently chosen line or metric is introduced.

Both original end units are retained at every original nonnegative time.
The resulting fiber isometries are an input to constructing the smooth line
bundle on the original induced total topology. This file does not assert a
new total-space topology, a characteristic integer, reference independence,
or any bulk characteristic formula.

Candidate. Native SOURCE and all-owned audit are separate root-owned gates.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeAmbientSection NativeActualSectionNormalSupport
open NativeActualRelativeNormalReduction NativeActualSectionUnitaryFrame
open NativeActualBoundaryRelativeReduction
open KnotHolonomy.ContractRevision20261027.NativeActualJointRaw
open ASDCharacteristicNumbers

namespace KnotHolonomy.ContractRevision20261027.NativeActualReducedLineCoordinates

private def unitSpanFrame {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v : V) (hv : ‖v‖ = 1) : ℂ ≃ₗᵢ[ℂ] (ℂ ∙ v) := by
  have hn : v ≠ 0 := by
    intro h
    have hz := hv
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  refine { toLinearEquiv := LinearEquiv.toSpanNonzeroSingleton ℂ V v hn
           norm_map' := ?_ }
  intro c
  change ‖c • v‖ = ‖c‖
  rw [norm_smul, hv, mul_one]

private theorem projection_congr {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (P Q : Submodule ℂ V)
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] (h : P = Q) :
    P.starProjection = Q.starProjection := by
  subst Q
  rfl

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- The literal embedded surface point in the actual section's nonzero locus. -/
def actualReducedSurfacePoint (p : Surface d) : actualSectionNonzeroDomain G E :=
  ⟨surfaceMap d p, actualSectionNonzeroDomain_surface G E ⟨p, rfl⟩⟩

/-- The physical unit vector, before restricting its type to the projection range. -/
def actualReducedUnitVector (p : Surface d) : E.AmbientFiber (surfaceMap d p) :=
  actualRelativeUnitSection G E (actualReducedSurfacePoint G E p)

theorem actualReducedUnitVector_norm (p : Surface d) :
    ‖actualReducedUnitVector G E p‖ = 1 :=
  actualRelativeUnitSection_norm G E (actualReducedSurfacePoint G E p)

theorem actualReducedUnitVector_ne_zero (p : Surface d) :
    actualReducedUnitVector G E p ≠ 0 := by
  intro h
  have hn := actualReducedUnitVector_norm G E p
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

local notation "R" => actualBoundaryNormalReduction G E nu ell B hB

/-- Equality of the actual projection with the projection onto this SAME unit
vector, on every original completed-surface point. -/
theorem actualReducedSurfaceProjection (p : Surface d) :
    surfaceProjection E R p = (ℂ ∙ actualReducedUnitVector G E p).starProjection := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change (ℂ ∙ actualRelativeAmbientSection G E (surfaceMap d p)).starProjection =
    (ℂ ∙ actualReducedUnitVector G E p).starProjection
  apply projection_congr
  exact (actualRelativeUnitSection_span G E (actualReducedSurfacePoint G E p)).symm

/-- The subtype carrier is the original actual projection range, identified
with its physically constructed unit span rather than replaced by a new line. -/
theorem actualReducedRange (p : Surface d) :
    LinearMap.range (surfaceProjection E R p).toLinearMap =
      ℂ ∙ actualReducedUnitVector G E p := by
  rw [actualReducedSurfaceProjection G E nu ell B hB p]
  exact Submodule.range_starProjection _

/-- The actual physical projector is Hermitian pairing with the same unit. -/
theorem actualReducedSurfaceProjection_apply (p : Surface d)
    (v : E.AmbientFiber (surfaceMap d p)) :
    surfaceProjection E R p v =
      inner ℂ (actualReducedUnitVector G E p) v • actualReducedUnitVector G E p := by
  rw [actualReducedSurfaceProjection G E nu ell B hB p]
  exact Submodule.starProjection_unit_singleton ℂ (actualReducedUnitVector_norm G E p) v

/-- A complex linear isometry onto the literal original reduced fiber. -/
def actualReducedLineFrame (p : Surface d) : ℂ ≃ₗᵢ[ℂ] ReducedFiber E R p :=
  (unitSpanFrame (actualReducedUnitVector G E p) (actualReducedUnitVector_norm G E p)).trans
    (LinearIsometryEquiv.ofEq _ _ (actualReducedRange G E nu ell B hB p).symm)

/-- No fiberwise choice is made: the coordinates are the inverse of the actual
unit-section scalar multiplication. -/
def actualReducedLineCoordinates (p : Surface d) : ReducedFiber E R p ≃ₗᵢ[ℂ] ℂ :=
  (actualReducedLineFrame G E nu ell B hB p).symm

theorem actualReducedLineFrame_apply (p : Surface d) (c : ℂ) :
    (actualReducedLineFrame G E nu ell B hB p c : E.AmbientFiber (surfaceMap d p)) =
      c • actualReducedUnitVector G E p := rfl

theorem actualReducedLineFrame_norm (p : Surface d) (c : ℂ) :
    ‖actualReducedLineFrame G E nu ell B hB p c‖ = ‖c‖ :=
  (actualReducedLineFrame G E nu ell B hB p).norm_map c

theorem actualReducedLineCoordinates_smul_unit (p : Surface d) (v : ReducedFiber E R p) :
    actualReducedLineCoordinates G E nu ell B hB p v • actualReducedUnitVector G E p =
      (v : E.AmbientFiber (surfaceMap d p)) := by
  exact congrArg Subtype.val ((actualReducedLineFrame G E nu ell B hB p).apply_symm_apply v)

/-- The forward coordinate has the actual physical inner-product formula. -/
theorem actualReducedLineCoordinates_apply (p : Surface d) (v : ReducedFiber E R p) :
    actualReducedLineCoordinates G E nu ell B hB p v =
      inner ℂ (actualReducedUnitVector G E p) (v : E.AmbientFiber (surfaceMap d p)) := by
  rw [← actualReducedLineCoordinates_smul_unit G E nu ell B hB p v,
    inner_smul_right, inner_self_eq_norm_sq_to_K, actualReducedUnitVector_norm G E p]
  simp

/-- The fixed unit is a value of the actual isometry in the actual range. -/
def actualReducedLineUnit (p : Surface d) : ReducedFiber E R p :=
  actualReducedLineFrame G E nu ell B hB p 1

theorem actualReducedLineUnit_val (p : Surface d) :
    (actualReducedLineUnit G E nu ell B hB p : E.AmbientFiber (surfaceMap d p)) =
      actualReducedUnitVector G E p := by
  rw [actualReducedLineUnit, actualReducedLineFrame_apply, one_smul]

theorem actualReducedLineUnit_norm (p : Surface d) :
    ‖actualReducedLineUnit G E nu ell B hB p‖ = 1 := by
  rw [actualReducedLineUnit, actualReducedLineFrame_norm, norm_one]

theorem actualReducedLineCoordinates_unit (p : Surface d) :
    actualReducedLineCoordinates G E nu ell B hB p
      (actualReducedLineUnit G E nu ell B hB p) = 1 :=
  (actualReducedLineFrame G E nu ell B hB p).symm_apply_apply 1

private theorem unit_outer_of_eq (q : Ambient d)
    (hq : q ∈ actualSectionNonzeroDomain G E) (p : UnitS3 × EndTime)
    (he : q = outerEnd d p) :
    letI := G.ambientCharts
    actualRelativeUnitSection G E ⟨q, hq⟩ =
      E.outer.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  subst q
  exact actualRelativeUnitSection_outerEnd G E p hq

private theorem unit_inner_of_eq (q : Ambient d)
    (hq : q ∈ actualSectionNonzeroDomain G E) (p : UnitS3 × EndTime)
    (he : q = innerEndMap d p) :
    letI := G.ambientCharts
    actualRelativeUnitSection G E ⟨q, hq⟩ =
      E.inner.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  subst q
  exact actualRelativeUnitSection_innerEnd G E p hq

private theorem projection_outer_of_eq (q : Ambient d)
    (hq : q ∈ (R).neighborhood) (p : UnitS3 × EndTime)
    (he : q = outerEnd d p) (v : SU2Model) :
    letI := G.ambientCharts
    (R).projection ⟨q, hq⟩ (E.outer.symmL ℂ q v) =
      E.outer.symmL ℂ q ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  subst q
  exact actualBoundaryNormalReduction_outerEnd G E nu ell B hB p hq v

private theorem projection_inner_of_eq (q : Ambient d)
    (hq : q ∈ (R).neighborhood) (p : UnitS3 × EndTime)
    (he : q = innerEndMap d p) (v : SU2Model) :
    letI := G.ambientCharts
    (R).projection ⟨q, hq⟩ (E.inner.symmL ℂ q v) =
      E.inner.symmL ℂ q ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  subst q
  exact actualBoundaryNormalReduction_innerEnd G E nu ell B hB p hq v

/-- The literal original first-frame unit at every original outer time. -/
theorem actualReducedLineUnit_outerEnd (p : Circle × EndTime) :
    letI := G.ambientCharts
    (actualReducedLineUnit G E nu ell B hB (outerSurfaceEnd d p) :
      E.AmbientFiber (surfaceMap d (outerSurfaceEnd d p))) =
    E.outer.symmL ℂ (surfaceMap d (outerSurfaceEnd d p))
      (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualReducedLineUnit_val]
  change actualRelativeUnitSection G E
    ⟨surfaceMap d (outerSurfaceEnd d p), _⟩ = _
  exact unit_outer_of_eq G E _ _ (K p.1, p.2)
    (Completion.surfaceMap_outerEnd d p)

/-- The literal original first-frame unit at every original inner time. -/
theorem actualReducedLineUnit_innerEnd (p : Circle × EndTime) :
    letI := G.ambientCharts
    (actualReducedLineUnit G E nu ell B hB (innerSurfaceEnd d p) :
      E.AmbientFiber (surfaceMap d (innerSurfaceEnd d p))) =
    E.inner.symmL ℂ (surfaceMap d (innerSurfaceEnd d p))
      (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualReducedLineUnit_val]
  change actualRelativeUnitSection G E
    ⟨surfaceMap d (innerSurfaceEnd d p), _⟩ = _
  exact unit_inner_of_eq G E _ _ (unknotRepresentative p.1, p.2)
    (Completion.surfaceMap_innerEnd d p)

/-- The original reduction-end predicate, with both original projections and
all end times, is supplied by this actual common construction. -/
theorem actualReducedLineReductionEnds : ReductionEndCondition E R := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  constructor
  · intro p
    refine ⟨?_, ?_⟩
    · rw [surfaceMap_outerEnd]
      exact E.outer_end ⟨(K p.1, p.2), rfl⟩
    · intro v
      change (R).projection ⟨surfaceMap d (outerSurfaceEnd d p), _⟩
        (E.outer.symmL ℂ (surfaceMap d (outerSurfaceEnd d p)) v) = _
      exact projection_outer_of_eq G E nu ell B hB _ _ (K p.1, p.2)
        (Completion.surfaceMap_outerEnd d p) v
  · intro p
    refine ⟨?_, ?_⟩
    · rw [surfaceMap_innerEnd]
      exact E.inner_end ⟨(unknotRepresentative p.1, p.2), rfl⟩
    · intro v
      change (R).projection ⟨surfaceMap d (innerSurfaceEnd d p), _⟩
        (E.inner.symmL ℂ (surfaceMap d (innerSurfaceEnd d p)) v) = _
      exact projection_inner_of_eq G E nu ell B hB _ _ (unknotRepresentative p.1, p.2)
        (Completion.surfaceMap_innerEnd d p) v

variable (hnu : 0 < nu) (omega : ℝ) (hcompat : (nu : ℝ) * omega = (ell : ℝ))
variable (order : ℕ) (weight : Complement G → ℝ) (delta : Bool → ℝ)
local notation "S" => actualBoundaryRaw G E nu ell B hB hnu omega hcompat order weight delta

/-- These are coordinates of the exact final Raw's original ReducedFiber. No
new Raw, source, projection, metric or frame enters this construction. -/
def actualBoundaryRawReducedLineFrame (p : Surface d) :
    ℂ ≃ₗᵢ[ℂ] ReducedFiber (S).bundle (S).normalReduction p :=
  actualReducedLineFrame G E nu ell B hB p

theorem actualBoundaryRaw_reductionEnds :
    ReductionEndCondition (S).bundle (S).normalReduction :=
  actualReducedLineReductionEnds G E nu ell B hB

end KnotHolonomy.ContractRevision20261027.NativeActualReducedLineCoordinates
end
end

/- BEGIN EXACT BODY 8: KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceCounterexample -/
section

/-!
Concrete satisfiability audit of the ORIGINAL universally quantified ambient
reference obligation. The witness belongs to the unchanged original
FramedSU2Bundle type. It has the genuine standard Hermitian metric and
normalized complex alternating determinant, and its actual outer/inner frame
is exactly unitary with determinant one at every original EndTime.

On the actual compact outer collar its first Gram coefficient varies. The
proved original Hermitian/locality law forces that coefficient's derivative
to vanish for any original AmbientFramedReference, which is impossible by
the actual seam mean-value result. No new compatibility assumption is added,
no original definition is altered, and no candidate is substituted for a
fixed E to claim a contract proof. The result refutes universal reference
existence under the original admissible E range.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction
open KnotHolonomy.ContractRevision20261027.NativeActualCompactFrameScalar
open KnotHolonomy.ContractRevision20261027.NativeActualCompactFrameVariation
open KnotHolonomy.ContractRevision20261027.NativeActualScaledSU2Bundle
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceNecessity
open KnotHolonomy.ContractRevision20261027.NativeActualReducedLineCoordinates
open ASDCharacteristicNumbers

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceCounterexample

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

theorem actualScaledFramedSU2Bundle_noAmbientFramedReference :
    ¬ ∃ A : ASDReference.AmbientConnection (actualScaledFramedSU2Bundle G E),
      AmbientFramedReference (actualScaledFramedSU2Bundle G E) A := by
  letI := G.ambientCharts
  apply noAmbientFramedReference_of_compactOuterGramVariation G
    (actualScaledFramedSU2Bundle G E)
  intro r hr
  obtain ⟨p, hp, z, hz⟩ := actualCompactOuterGram_derivative_variation G r hr
  refine ⟨p, hp, EuclideanSpace.basisFun (Fin 2) ℂ 0,
    EuclideanSpace.basisFun (Fin 2) ℂ 0, z, ?_⟩
  have he : (fun q : Ambient d =>
      inner ℂ ((actualScaledFramedSU2Bundle G E).outer.symmL ℂ q
        (EuclideanSpace.basisFun (Fin 2) ℂ 0))
        ((actualScaledFramedSU2Bundle G E).outer.symmL ℂ q
          (EuclideanSpace.basisFun (Fin 2) ℂ 0))) = actualCompactOuterGram G := by
    funext q
    exact actualScaledFramedSU2Bundle_outer_firstGram G E q
  rw [he]
  exact hz

/-- Every genuine original reduction of this witness with the original end
condition fails the literal reference-existence predicate. -/
theorem actualScaledFramedSU2Bundle_referenceExistence_false
    (R : ASDReference.NormalReduction (actualScaledFramedSU2Bundle G E))
    (hR : ReductionEndCondition (actualScaledFramedSU2Bundle G E) R) :
    ¬ CharacteristicReferenceExistenceGoal (actualScaledFramedSU2Bundle G E) R := by
  intro h
  obtain ⟨H, F, A, b, hA, _⟩ := h hR
  exact actualScaledFramedSU2Bundle_noAmbientFramedReference G E ⟨A, hA⟩

/-- The SAME actual normal-reduction construction supplies the antecedent;
the failure is not a vacuous choice of a reduction without the original ends. -/
theorem actualScaledFramedSU2Bundle_actualReduction_referenceExistence_false
    (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
    (hB : ASDReference.BoundaryNormalForm nu ell B) :
    ¬ CharacteristicReferenceExistenceGoal (actualScaledFramedSU2Bundle G E)
      (actualBoundaryNormalReduction G (actualScaledFramedSU2Bundle G E) nu ell B hB) :=
  actualScaledFramedSU2Bundle_referenceExistence_false G E _
    (actualReducedLineReductionEnds G (actualScaledFramedSU2Bundle G E) nu ell B hB)

include E

/-- An explicit admissible original E and an actual original reduction for
which universal characteristic-reference existence fails. All ambient,
boundary, normal-form and time data remain the original ones. -/
theorem existsActualOriginalCharacteristicReferenceCounterexample
    (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
    (hB : ASDReference.BoundaryNormalForm nu ell B) :
    ∃ Ebad : FramedSU2Bundle.{0} d G,
      ReductionEndCondition Ebad (actualBoundaryNormalReduction G Ebad nu ell B hB) ∧
      ¬ CharacteristicReferenceExistenceGoal Ebad
        (actualBoundaryNormalReduction G Ebad nu ell B hB) :=
  ⟨actualScaledFramedSU2Bundle G E,
    actualReducedLineReductionEnds G (actualScaledFramedSU2Bundle G E) nu ell B hB,
    actualScaledFramedSU2Bundle_actualReduction_referenceExistence_false G E nu ell B hB⟩

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceCounterexample
end
end

/- BEGIN EXACT BODY 9: KnotHolonomy.ContractRevision20261027.NativeActualRawCharacteristicObstruction -/
section

/-!
Literal integration corollary for the concrete admissible original bundle
witness. The Raw value is the unchanged actualBoundaryRaw with the same original
geometry, boundary connections, positive nu, compatible omega, order, weight,
and delta. Its original reduction end condition is actually supplied.

Every original CharacteristicData.Conditions record would contain an original
AmbientFramedReference for this witness, via its unchanged `bulk` field. The
concrete counterexample rules that out. This audits the universal admissible
bundle range; it does not assert failure for every given original E and does
not replace a fixed E to claim a contract proof. No original field, frame, time,
source, metric, predicate, or antecedent is changed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry ASDSetup
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction
open KnotHolonomy.ContractRevision20261027.NativeActualJointRaw
open KnotHolonomy.ContractRevision20261027.NativeActualScaledSU2Bundle
open KnotHolonomy.ContractRevision20261027.NativeActualReducedLineCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceCounterexample
open ASDCharacteristicNumbers

namespace KnotHolonomy.ContractRevision20261027.NativeActualRawCharacteristicObstruction

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B) (hnu : 0 < nu)
variable (omega : ℝ) (hcompat : (nu : ℝ) * omega = (ell : ℝ))
variable (order : ℕ) (weight : Complement G → ℝ) (delta : Bool → ℝ)

local notation "Sbad" => actualBoundaryRaw G (actualScaledFramedSU2Bundle G E)
  nu ell B hB hnu omega hcompat order weight delta

/-- The actual original Raw cannot acquire a valid characteristic-data record
for this concrete admissible bundle witness. Only the literal bulk field is
used; no alternate notion of reference or characteristic data is introduced. -/
theorem actualScaledBoundaryRaw_noCharacteristicConditions
    (C : (Sbad).CharacteristicData) : ¬ C.Conditions := by
  intro hC
  exact actualScaledFramedSU2Bundle_noAmbientFramedReference G E
    ⟨C.bulkReference, hC.bulk⟩

/-- The same Raw has the actual original reduction antecedent, while literal
reference existence and every literal characteristic-data Conditions record
fail. All original analytic parameters remain arbitrary and unchanged. -/
theorem actualScaledBoundaryRaw_nonvacuousCharacteristicObstruction :
    ReductionEndCondition (Sbad).bundle (Sbad).normalReduction ∧
      (¬ CharacteristicReferenceExistenceGoal (Sbad).bundle (Sbad).normalReduction) ∧
      (¬ ∃ C : (Sbad).CharacteristicData, C.Conditions) := by
  refine ⟨actualReducedLineReductionEnds G (actualScaledFramedSU2Bundle G E)
    nu ell B hB,
    actualScaledFramedSU2Bundle_actualReduction_referenceExistence_false
      G E nu ell B hB, ?_⟩
  rintro ⟨C, hC⟩
  exact actualScaledBoundaryRaw_noCharacteristicConditions
    G E nu ell B hB hnu omega hcompat order weight delta C hC

end KnotHolonomy.ContractRevision20261027.NativeActualRawCharacteristicObstruction
end
end

/- BEGIN EXACT BODY 10: KnotHolonomy.ContractRevision20261027.NativeActualGeometricRawCharacteristicObstruction -/
section

/-!
The same concrete admissible original Ebad witness has all ELEVEN original
GeometryConditions of the unchanged actualBoundaryRaw. The existing public
supplier, whose exact body is included in strict stage05, is applied through
the current standalone SOURCE owner with the original parameters, including
order >= 4; no geometric condition is newly assumed or re-proved.

The original reduction end antecedent is actually satisfied, while literal
characteristic-reference existence and CharacteristicData.Conditions fail
for this witness. Thus this obstruction is specifically in the original
characteristic reference obligation, not in the already supplied pure
geometry. It does not assert failure for every fixed E or alter any original
object, predicate, frame, time, derivative order, weight, or delta.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry ASDSetup
open KnotHolonomy.ContractRevision20261027.NativeActualJointRaw
open KnotHolonomy.ContractRevision20261027.NativeActualJointRawGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualScaledSU2Bundle
open KnotHolonomy.ContractRevision20261027.NativeActualRawCharacteristicObstruction
open ASDCharacteristicNumbers

namespace KnotHolonomy.ContractRevision20261027.NativeActualGeometricRawCharacteristicObstruction

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B) (hnu : 0 < nu)
variable (omega : ℝ) (hcompat : (nu : ℝ) * omega = (ell : ℝ))
variable (order : ℕ) (horder : 4 ≤ order)
variable (weight : Complement G → ℝ) (delta : Bool → ℝ)

local notation "Sbad" => actualBoundaryRaw G (actualScaledFramedSU2Bundle G E)
  nu ell B hB hnu omega hcompat order weight delta

include horder

/-- Exact existing same-Raw geometry and the concrete nonvacuous obstruction
hold jointly, with every original input and all eleven geometric fields. -/
theorem actualScaledBoundaryRaw_geometryWithCharacteristicObstruction :
    (Sbad).GeometryConditions ∧
      ReductionEndCondition (Sbad).bundle (Sbad).normalReduction ∧
      (¬ CharacteristicReferenceExistenceGoal (Sbad).bundle (Sbad).normalReduction) ∧
      (¬ ∃ C : (Sbad).CharacteristicData, C.Conditions) := by
  refine ⟨actualBoundaryRaw_GeometryConditions G (actualScaledFramedSU2Bundle G E)
    nu ell B hB hnu omega hcompat order horder weight delta, ?_⟩
  exact actualScaledBoundaryRaw_nonvacuousCharacteristicObstruction
    G E nu ell B hB hnu omega hcompat order weight delta

end KnotHolonomy.ContractRevision20261027.NativeActualGeometricRawCharacteristicObstruction
end
end
