import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01Differential
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The differential of each genuine native chart height is onto. This is
proved from the original cap atlas's inverse derivative, not assumed as a
boundary-defining-function field. Positivity compatibility of different charts
is a separate obligation before passing to their weighted sum. -/
theorem actualBoundaryChartHeight_derivative_surjective (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) (p : CapFilledCarrier x d n)
    (hs : p ∈ actualBoundaryChartSource x d n hn i) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    Function.Surjective (mfderiv (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersSelf ℝ ℝ) (actualBoundaryChartHeight x d n hn i) p) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) i.val.val
  have hsource : p ∈ e.source := hs
  have hext : p ∈ (extChartAt I i.val.val).source := by
    simpa only [extChartAt, OpenPartialHomeomorph.extend_source] using hsource
  have hinv := isInvertible_mfderiv_extChartAt (I := I) hext
  have hd := (mdifferentiableOn_extChartAt (I := I) (x := i.val.val) p hsource).mdifferentiableAt
    (e.open_source.mem_nhds hsource)
  have hc := (EuclideanSpace.proj (0 : Fin 4)).hasMFDerivAt.comp p hd.hasMFDerivAt
  have heq : mfderiv I (modelWithCornersSelf ℝ ℝ) (actualBoundaryChartHeight x d n hn i) p =
      (EuclideanSpace.proj (0 : Fin 4)).comp
        (mfderiv I (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) (extChartAt I i.val.val) p) := hc.mfderiv
  rw [heq]
  intro y
  obtain ⟨v,hv⟩ := hinv.surjective (WithLp.toLp 2 (Pi.single (0 : Fin 4) y))
  refine ⟨v, ?_⟩
  change ((mfderiv I (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
    (extChartAt I i.val.val) p) v).ofLp 0 = y
  rw [hv]
  exact Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) (0 : Fin 4) y
/-- One-sided differential positivity is derived by actual inward secants.
The function is nonnegative and zero at the base point; no sign on its
derivative is assumed. -/
theorem halfspace_differential_nonneg (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) (a : EuclideanSpace ℝ (Fin 4))
    (ha : a.ofLp 0 = 0) (hf : f a = 0) (hpos : ∀ z, 0 ≤ f z)
    (hd : HasFDerivWithinAt f L {z | 0 ≤ z.ofLp 0} a)
    (v : EuclideanSpace ℝ (Fin 4)) (hv : 0 ≤ v.ofLp 0) : 0 ≤ L v := by
  have hdlim : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) • v) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ht.smul_const v
  have htop : ∀ᶠ k : ℕ in atTop, a + (1 / ((k : ℝ) + 1)) • v ∈ {z | 0 ≤ z.ofLp 0} := by
    apply Filter.Eventually.of_forall
    intro k
    change 0 ≤ a.ofLp 0 + (1 / ((k : ℝ) + 1)) * v.ofLp 0
    rw [ha, zero_add]
    exact mul_nonneg (by positivity) hv
  have hcd : Tendsto (fun k : ℕ => ((k : ℝ) + 1) • ((1 / ((k : ℝ) + 1)) • v)) atTop (𝓝 v) := by
    have heq : (fun k : ℕ => ((k : ℝ) + 1) • ((1 / ((k : ℝ) + 1)) • v)) = fun _ => v := by
      funext k
      rw [smul_smul]
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      simp [hne]
    rw [heq]
    exact tendsto_const_nhds
  have hlim := hd.lim hdlim htop hcd
  apply ge_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro k
  change 0 ≤ ((k : ℝ) + 1) * (f (a + (1 / ((k : ℝ) + 1)) • v) - f a)
  rw [hf, sub_zero]
  exact mul_nonneg (by positivity) (hpos _)

/-- A nonzero inward-nonnegative normal covector has a strictly positive
coefficient. Tangential directions are killed by applying positivity to ±v. -/
theorem halfspace_surjective_covector_positive
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (hL : Function.Surjective L)
    (hcone : ∀ v, 0 ≤ v.ofLp 0 → 0 ≤ L v) :
    0 < L (WithLp.toLp 2 (Pi.single (0 : Fin 4) 1)) := by
  let e : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single (0 : Fin 4) 1)
  have he : e.ofLp 0 = 1 := by exact Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) (0 : Fin 4) 1
  have hk : ∀ v : EuclideanSpace ℝ (Fin 4), v.ofLp 0 = 0 → L v = 0 := by
    intro v hv
    have hp := hcone v (by rw [hv])
    have hm := hcone (-v) (by change 0 ≤ -(v.ofLp 0); rw [hv]; norm_num)
    rw [map_neg] at hm
    linarith
  have hformula : ∀ v, L v = v.ofLp 0 * L e := by
    intro v
    have hzero : (v - v.ofLp 0 • e).ofLp 0 = 0 := by
      change v.ofLp 0 - v.ofLp 0 * e.ofLp 0 = 0
      rw [he]; ring
    have hh := hk (v - v.ofLp 0 • e) hzero
    rw [map_sub, map_smul] at hh
    change L v - v.ofLp 0 * L e = 0 at hh
    linarith
  have hnon := hcone e (by rw [he]; norm_num)
  have hne : L e ≠ 0 := by
    intro hz
    obtain ⟨v,hv⟩ := hL 1
    have h := hformula v
    rw [hv, hz, mul_zero] at h
    norm_num at h
  exact lt_of_le_of_ne hnon (Ne.symm hne)

def actualBoundaryChartHeight_coordinateDerivative (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) (p : CapFilledCarrier x d n) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let f := actualBoundaryChartHeight x d n hn i
  exact (tangentSpaceCastModel (modelWithCornersSelf ℝ ℝ) (f p)).toContinuousLinearMap.comp
    ((mfderiv I (modelWithCornersSelf ℝ ℝ) f p).comp
      (tangentSpaceCastModel I p).symm.toContinuousLinearMap)

/-- Genuine positive inward normal derivative of each actual cap chart
height, derived from its one-sided secants and invertible chart derivative. -/
theorem actualBoundaryChartHeight_inward_derivative_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) (p : CapFilledCarrier x d n)
    (hp : p ∈ actualBoundary x d n hn)
    (hs : p ∈ actualBoundaryChartSource x d n hn i) :
    0 < actualBoundaryChartHeight_coordinateDerivative x d n hn i p
      (WithLp.toLp 2 (Pi.single (0 : Fin 4) 1)) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let f := actualBoundaryChartHeight x d n hn i
  let a := extChartAt I p p
  let L := actualBoundaryChartHeight_coordinateDerivative x d n hn i p
  have hsur : Function.Surjective L :=
    (tangentSpaceCastModel (modelWithCornersSelf ℝ ℝ) (f p)).surjective.comp
      ((actualBoundaryChartHeight_derivative_surjective x d n hn i p hs).comp
        (tangentSpaceCastModel I p).symm.surjective)
  have hsm := ((actualBoundaryChartHeight_smoothOn x d n hn i) p hs).contMDiffAt
    ((SourceCapFilledChartedSpace.capFilledChartAt x d n hn i.val.val).open_source.mem_nhds hs)
  have hder : HasFDerivWithinAt (writtenInExtChartAt I (modelWithCornersSelf ℝ ℝ) p f)
      L (Set.range I) a := (hsm.mdifferentiableAt (by simp)).hasMFDerivAt.2
  have ha : a.ofLp 0 = 0 := by
    have hb := (ModelWithCorners.isBoundaryPoint_iff).mp ((actualBoundary_model_readback x d n hn p).mp hp)
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hb
    exact hb.symm
  have hinv : (extChartAt I p).symm a = p := (extChartAt I p).left_inv (by
    simpa only [extChartAt, OpenPartialHomeomorph.extend_source] using mem_chart_source (EuclideanHalfSpace 4) p)
  have hf : writtenInExtChartAt I (modelWithCornersSelf ℝ ℝ) p f a = 0 := by
    change f ((extChartAt I p).symm a) = 0
    rw [hinv]
    exact actualBoundaryChartHeight_zero x d n hn i p hp hs
  have hpos : ∀ z, 0 ≤ writtenInExtChartAt I (modelWithCornersSelf ℝ ℝ) p f z := by
    intro z
    change 0 ≤ f ((extChartAt I p).symm z)
    exact actualBoundaryChartHeight_nonneg x d n hn i _
  have hr : Set.range I = {z : EuclideanSpace ℝ (Fin 4) | 0 ≤ z.ofLp 0} := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩
      exact q.property
    · intro hz
      exact ⟨⟨z,hz⟩,rfl⟩
  rw [hr] at hder
  apply halfspace_surjective_covector_positive L hsur
  intro v hv
  exact halfspace_differential_nonneg _ L a ha hf hpos hder v hv

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundaryChartHeight_derivative_surjective

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.halfspace_differential_nonneg

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.halfspace_surjective_covector_positive

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundaryChartHeight_inward_derivative_positive
