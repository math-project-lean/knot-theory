import KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Determinant

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold ComplexConjugate InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection

variable {K : Representative}

-- The two orderings are literally the B4461 orderings.
private abbrev swapAt {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)

private abbrev orderAt {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  if b then swapAt s b q else q

private abbrev localInverse (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :=
  (sheetComplexChart b).subtypeRestr ⟨globalExceptionalLocal d y (northSphere 0)⟩

private abbrev nativeChart (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :=
  (localInverse d y b).lift_openEmbedding (globalLocalSiteInclusion_isOpenEmbedding d y)

private abbrev branchTarget (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (q : ℂ × ℂ) : E4 :=
  normalizedSiteChart (disjointDoublePointSites d y)
    (complexFour (orderAt (disjointDoublePointSites d y) b q))

private abbrev physicalBlowdown (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (q : ℂ × ℂ) : E4 :=
  globalBlowdown d ((nativeChart d y b).symm (swapAt (disjointDoublePointSites d y) b q))

private abbrev readBlowdown (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  orderAt (disjointDoublePointSites d y) b
    (complexFour.symm ((normalizedSiteChart (disjointDoublePointSites d y)).symm
      (physicalBlowdown d y b q)))

private abbrev model (q : ℂ × ℂ) : ℂ × ℂ := (q.1, q.1 * q.2)

private theorem orderAt_involutive {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) :
    Involutive (orderAt s b) := by
  intro q
  cases b
  · rfl
  · change (sheetFiberCorrection s true (sheetFiberCorrection s true q.1),
        sheetFiberCorrection s true (sheetFiberCorrection s true q.2)) = q
    exact Prod.ext (sheetFiberCorrection_involutive s true q.1)
      (sheetFiberCorrection_involutive s true q.2)

private def orderEquiv {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := by
  cases b
  · exact ContinuousLinearEquiv.refl ℝ _
  · let H := (sheetFiberCorrection s true).toContinuousLinearMap
    let L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
      (H.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
        (H.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
    have hi : Involutive L := orderAt_involutive s true
    exact (LinearEquiv.ofBijective L.toLinearMap
      ⟨hi.injective, hi.surjective⟩).toContinuousLinearEquiv

private theorem orderEquiv_apply {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : ℂ × ℂ) :
    orderEquiv s b q = orderAt s b q := by
  cases b <;> rfl

-- In particular, the restricted inverse cannot accidentally read a different
-- sheet. This cancellation occurs in the same physical total space.
private theorem physical_chart_recovery (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (q : ℂ × ℂ) :
    branchTarget d y b (readBlowdown d y b q) = physicalBlowdown d y b q := by
  let s := disjointDoublePointSites d y
  let x := (localInverse d y b).symm (swapAt s b q)
  have hx : realBlowdown x.val ∈ (normalizedSiteChart s).source :=
    globalLocal_real_mem_chart d y x
  have hG : physicalBlowdown d y b q = normalizedSiteChart s (realBlowdown x.val) := rfl
  change normalizedSiteChart s (complexFour (orderAt s b (orderAt s b
      (complexFour.symm ((normalizedSiteChart s).symm (physicalBlowdown d y b q)))))) = _
  rw [orderAt_involutive, complexFour.apply_symm_apply, hG,
    (normalizedSiteChart s).left_inv hx]

private theorem branchTarget_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    ContDiff ℝ ∞ (branchTarget d y b) := by
  let s := disjointDoublePointSites d y
  let E : (ℂ × ℂ) ≃L[ℝ] E4 := (orderEquiv s b).trans complexFour
  have he : ∀ q, normalizedSiteChart s (E q) = branchTarget d y b q := by
    intro q
    change normalizedSiteChart s (complexFour (orderEquiv s b q)) = _
    rw [orderEquiv_apply]
  have hf : (normalizedSiteChart s ∘ E) = branchTarget d y b := funext he
  rw [← hf]
  exact (normalizedSiteChart_smooth s).comp E.contDiff

private theorem branchTarget_jacobian (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ)
    (hdet : 0 < LinearMap.det (fderiv ℝ (normalizedSiteChart (disjointDoublePointSites d y))
      (complexFour (orderAt (disjointDoublePointSites d y) b (u, 0)))).toLinearMap) :
    (fderiv ℝ (branchTarget d y b) (u, 0)).IsInvertible := by
  let s := disjointDoublePointSites d y
  let E : (ℂ × ℂ) ≃L[ℝ] E4 := (orderEquiv s b).trans complexFour
  let D := fderiv ℝ (normalizedSiteChart s) (E (u, 0))
  have hE : ∀ q, E q = complexFour (orderAt s b q) := by
    intro q
    change complexFour (orderEquiv s b q) = _
    rw [orderEquiv_apply]
  have hD : IsUnit (LinearMap.det D.toLinearMap) := by
    apply isUnit_iff_ne_zero.mpr
    change LinearMap.det (fderiv ℝ (normalizedSiteChart s) (E (u, 0))).toLinearMap ≠ 0
    rw [hE]
    exact hdet.ne'
  let L : E4 ≃L[ℝ] E4 := (LinearMap.equivOfIsUnitDet hD).toContinuousLinearEquiv
  have hderiv : fderiv ℝ (branchTarget d y b) (u, 0) = D.comp E.toContinuousLinearMap := by
    have hchain := (((normalizedSiteChart_smooth s).differentiable (by simp)
      (E (u, 0))).hasFDerivAt.comp (u, 0) E.toContinuousLinearMap.hasFDerivAt)
    exact (hchain.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => (congrArg (normalizedSiteChart s) (hE q)).symm)
      ).fderiv
  refine ⟨E.trans L, ?_⟩
  apply ContinuousLinearMap.ext
  intro q
  rw [hderiv]
  change (LinearMap.equivOfIsUnitDet hD) (E q) = D (E q)
  exact LinearMap.equivOfIsUnitDet_apply hD (E q)

private abbrev Rderiv : ℂ ≃L[ℝ] E2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

private theorem original_branch_tangent (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target)
    (hsheet : ∀ v ∈ (sourceSheetComplexChart d y b).target,
      (nativeChart d y b).symm (swapAt (disjointDoublePointSites d y) b (v, 0)) =
        globalProperTransform d ((sourceSheetComplexChart d y b).symm v))
    (hgerm : ∀ v ∈ (sourceSheetComplexChart d y b).target,
      readBlowdown d y b =ᶠ[𝓝 (v, 0)] model) :
    ∀ w : ℂ,
    fderiv ℝ d.map ((sourceSheetComplexChart d y b).symm u : E2) (Rderiv w) =
      fderiv ℝ (branchTarget d y b) (u, 0) (w, 0) := by
  let s := disjointDoublePointSites d y
  let c := sourceSheetComplexChart d y b
  let ψ : ℂ → E2 := siteSheetParameter s b
  have hp : ∀ v ∈ c.target, (c.symm v : E2) = ψ v := by
    intro v hv
    change v ∈ Metric.ball (0 : ℂ) s.radius at hv
    exact sourceSheetComplexInverse_val d y b
      (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
  have heq : (fun v => d.map (ψ v)) =ᶠ[𝓝 u] (fun v => branchTarget d y b (v, 0)) := by
    filter_upwards [c.open_target.mem_nhds hu] with v hv
    have hf := (hgerm v hv).eq_of_nhds
    change readBlowdown d y b (v, 0) = (v, v * 0) at hf
    rw [mul_zero] at hf
    have hphysical := physical_chart_recovery d y b (v, 0)
    rw [hf] at hphysical
    change branchTarget d y b (v, 0) =
      globalBlowdown d ((nativeChart d y b).symm (swapAt s b (v, 0))) at hphysical
    rw [hsheet v hv] at hphysical
    have hbd := congrArg (fun q : PuncturedSpace d => (q : E4))
      (globalProperTransform_blowdown d (c.symm v))
    rw [← hp v hv]
    exact hbd.symm.trans hphysical.symm
  have hψ : HasFDerivAt ψ Rderiv.toContinuousLinearMap u := by
    change HasFDerivAt (fun v : ℂ => siteSheetCenter s b + Rderiv v) _ _
    exact ((hasFDerivAt_const (siteSheetCenter s b) u).add
      Rderiv.toContinuousLinearMap.hasFDerivAt).congr_fderiv (zero_add _)
  have hleft := ((d.smooth.differentiable (by simp) (ψ u)).hasFDerivAt.comp u hψ)
  let Lin := ContinuousLinearMap.inl ℝ ℂ ℂ
  have hright := (((branchTarget_smooth d y b).differentiable (by simp)
    (u, 0)).hasFDerivAt.comp u Lin.hasFDerivAt)
  have hL : fderiv ℝ (fun v => d.map (ψ v)) u =
      (fderiv ℝ d.map (ψ u)).comp Rderiv.toContinuousLinearMap := hleft.fderiv
  have hR : fderiv ℝ (fun v => branchTarget d y b (v, 0)) u =
      (fderiv ℝ (branchTarget d y b) (u, 0)).comp Lin := hright.fderiv
  rw [← hp u hu] at hL
  intro w
  change ((fderiv ℝ d.map (c.symm u : E2)).comp Rderiv.toContinuousLinearMap) w =
    ((fderiv ℝ (branchTarget d y b) (u, 0)).comp Lin) w
  rw [← hL, ← hR, heq.fderiv_eq]

private theorem read_eq_iff_mkQ (T : Submodule ℝ E4)
    (R : E4 →L[ℝ] ℂ) (hker : R.toLinearMap.ker = T) (x y : E4) :
    T.mkQ x = T.mkQ y ↔ R x = R y := by
  calc
    T.mkQ x = T.mkQ y ↔ T.mkQ (x - y) = 0 := by rw [map_sub, sub_eq_zero]
    _ ↔ x - y ∈ T := Submodule.Quotient.mk_eq_zero _
    _ ↔ R x = R y := by
      rw [← hker, LinearMap.mem_ker]
      change R (x - y) = 0 ↔ _
      rw [map_sub, sub_eq_zero]

/-- The literal first vector of the already constructed positive original disk frame,
resolved in the ordered original normal quotient throughout the actual open branch
disk. Off the center the same physical class is reached by a unique inverse
normal-coordinate value, without an isometry assumption. -/
theorem the_actual_positive_disk_normal_has_its_unique_inverse_branch_coefficient :
    ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let s := disjointDoublePointSites d y
    let c := sourceSheetComplexChart d y b
    let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
    let B := fun q : ℂ × ℂ => if b then A q else q
    let e := ((sheetComplexChart b).subtypeRestr
      ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
      (globalLocalSiteInclusion_isOpenEmbedding d y)
    let G := fun q : ℂ × ℂ => globalBlowdown d (e.symm (A q))
    let C := fun q : ℂ × ℂ => normalizedSiteChart s (complexFour (B q))
    let J := fun u : ℂ => fderiv ℝ C (u, 0)
    let R := fun u : ℂ => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (J u).inverse
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let h := fun u : ℂ => R u (F (c.symm u : E2) (basis2 0))
    ContinuousOn h c.target ∧
    ∀ u ∈ c.target,
      let p : E2 := c.symm u
      let T := LinearMap.range (fderiv ℝ d.map p).toLinearMap
      h u ≠ 0 ∧ (J u).IsInvertible ∧ (R u).toLinearMap.ker = T ∧
      (∀ w : ℂ, R u (J u (0, w)) = w) ∧
      0 < Matrix.det (fun i j =>
        (![fderiv ℝ d.map p (basis2 0), fderiv ℝ d.map p (basis2 1),
          F p (basis2 0), F p (basis2 1)] : Fin 4 → E4) j i) ∧
      (∀ w : ℂ, R u ((fderiv ℝ G (u, 0)) (0, w)) = u * w) ∧
      (u ≠ 0 → ∀ w : ℂ,
        T.mkQ ((fderiv ℝ G (u, 0)) (0, w)) = T.mkQ (F p (basis2 0)) ↔ w = u⁻¹ * h u) := by
  intro K d y b
  classical
  let s := disjointDoublePointSites d y
  let c := sourceSheetComplexChart d y b
  let C := branchTarget d y b
  let G := physicalBlowdown d y b
  let J := fun u : ℂ => fderiv ℝ C (u, 0)
  let R := fun u : ℂ => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (J u).inverse
  let H := original_immersed_disk_has_its_actual_positive_radial_normal_frame d
  let F := Classical.choose H
  let Fread := Classical.choose (Classical.choose_spec H)
  let h := fun u : ℂ => R u (F (c.symm u : E2) (basis2 0))
  have hF := Classical.choose_spec (Classical.choose_spec H)
  have hParent := (the_original_ordered_branch_blowdown_reads_its_physical_normal_differential d y b).2.2
  have hsheet : ∀ u ∈ c.target,
      (nativeChart d y b).symm (swapAt s b (u, 0)) = globalProperTransform d (c.symm u) :=
    fun u hu => (hParent u hu).1
  have hgerm : ∀ u ∈ c.target, readBlowdown d y b =ᶠ[𝓝 (u, 0)] model :=
    fun u hu => (hParent u hu).2.1
  have hj : ∀ u ∈ c.target, (J u).IsInvertible := by
    intro u hu
    have he := (hParent u hu).2.2.1
    change 0 < LinearMap.det (fderiv ℝ (normalizedSiteChart s)
      (complexFour (if b then (0, sheetFiberCorrection s b u) else (u, 0)))).toLinearMap at he
    apply branchTarget_jacobian d y b u
    cases b
    · exact he
    · simpa only [orderAt, ite_true, swapAt, map_zero] using he
  have hJsmooth : ContDiff ℝ ∞ (fun q : ℂ × ℂ => fderiv ℝ C q) :=
    (branchTarget_smooth d y b).fderiv_right (by simp)
  have hJcont : Continuous J := hJsmooth.continuous.comp
    (continuous_id.prodMk continuous_const)
  have hright : ∀ u ∈ c.target, ∀ q : ℂ × ℂ, R u (J u q) = q.2 := by
    intro u hu q
    change ((J u).inverse (J u q)).2 = q.2
    rw [(hj u hu).inverse_apply_self]
  refine ⟨?_, ?_⟩
  · intro u hu
    have hpc : ContinuousAt (fun u : ℂ => (c.symm u : E2)) u :=
      continuous_subtype_val.continuousAt.comp
        (c.continuousOn_symm.continuousAt (c.open_target.mem_nhds hu))
    have hp : (c.symm u : E2) ∈ closedD2 := (c.symm u).property.1
    have hFF : ContinuousAt (fun v : ℂ => F (c.symm v : E2)) u :=
      ContinuousAt.comp' (f := fun v : ℂ => (c.symm v : E2)) (g := F)
        ((hF (c.symm u : E2) hp).1.continuousAt) hpc
    have hFin : ContinuousAt (fun v : ℂ => F (c.symm v : E2) (basis2 0)) u :=
      hFF.clm_apply continuousAt_const
    have hI := (((hj u hu).contDiffAt_map_inverse :
      ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (J u)).continuousAt.comp hJcont.continuousAt)
    exact (continuous_snd.continuousAt.comp (hI.clm_apply hFin)).continuousWithinAt
  intro u hu
  let p : E2 := c.symm u
  let T := LinearMap.range (fderiv ℝ d.map p).toLinearMap
  have hp : p ∈ closedD2 := (c.symm u).property.1
  have hT : ∀ w : ℂ, fderiv ℝ d.map p (Rderiv w) = J u (w, 0) :=
    original_branch_tangent d y b u hu hsheet hgerm
  have hker : (R u).toLinearMap.ker = T := by
    ext v
    constructor
    · intro hv
      have hz : ((J u).inverse v).2 = 0 := hv
      refine ⟨Rderiv ((J u).inverse v).1, ?_⟩
      change fderiv ℝ d.map p (Rderiv ((J u).inverse v).1) = v
      rw [hT, ← hz]
      exact (hj u hu).self_apply_inverse v
    · rintro ⟨x, rfl⟩
      obtain ⟨w, rfl⟩ := Rderiv.surjective x
      change R u (fderiv ℝ d.map p (Rderiv w)) = 0
      rw [hT, hright u hu]
  have hn : h u ≠ 0 := by
    intro hz
    have ht : F p (basis2 0) ∈ T := by
      rw [← hker]
      exact hz
    have hv := (hF p hp).2.2.1 (basis2 0)
    have ho := (hF p hp).2.2.2.1 (basis2 0)
    have hz' : F p (basis2 0) = 0 := by
      have hi := (T.mem_orthogonal _).mp hv _ ht
      exact inner_self_eq_zero.mp hi
    have h0 : basis2 (0 : Fin 2) ≠ 0 := by
      intro h0
      have he := congrArg (fun v : E2 => v 0) h0
      simp [basis2] at he
    change Fread p (F p (basis2 0)) = basis2 0 at ho
    rw [hz', map_zero] at ho
    exact h0 ho.symm
  have hcoef : ∀ w : ℂ, R u ((fderiv ℝ G (u, 0)) (0, w)) = u * w := by
    intro w
    let f := readBlowdown d y b
    have h0 : f (u, 0) = (u, 0) := by
      have hh := (hgerm u hu).eq_of_nhds
      simpa only [model, mul_zero] using hh
    have hdf : DifferentiableAt ℝ f (u, 0) := by
      have hs : DifferentiableAt ℝ model (u, 0) := by fun_prop
      exact hs.congr_of_eventuallyEq (hgerm u hu)
    have hgc : ∀ q, C (f q) = G q := physical_chart_recovery d y b
    have hd := (branchTarget_smooth d y b).differentiable (by simp) (f (u, 0))
    have heq : fderiv ℝ G (u, 0) =
        (fderiv ℝ C (f (u, 0))).comp (fderiv ℝ f (u, 0)) := by
      rw [← funext hgc]
      exact fderiv_comp (u, 0) hd hdf
    have hvalu : fderiv ℝ f (u, 0) (0, w) = (0, u * w) :=
      ((hParent u hu).2.2.2.2.1 w).2
    rw [heq, h0]
    change R u (J u ((fderiv ℝ f (u, 0)) (0, w))) = u * w
    rw [hvalu]
    exact hright u hu (0, u * w)
  refine ⟨hn, hj u hu, hker, fun w => hright u hu (0, w), (hF p hp).2.2.2.2.2, hcoef, ?_⟩
  intro hno w
  rw [read_eq_iff_mkQ T (R u) hker, hcoef]
  change u * w = h u ↔ w = u⁻¹ * h u
  constructor
  · intro hw
    calc
      w = u⁻¹ * (u * w) := by rw [← mul_assoc, inv_mul_cancel₀ hno, one_mul]
      _ = u⁻¹ * h u := by rw [hw]
  · rintro rfl
    rw [← mul_assoc, mul_inv_cancel₀ hno, one_mul]

end KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection
