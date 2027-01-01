import HarmonicRows036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11900
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Matrix BigOperators
namespace Knot036.Harmonic
open Knot036.Chart
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261029
open ActualCoulombCoefficientLocalization
open ActualVariableCoulombWeakGain
open ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryCoulombFiniteOrderGain
open ActualOffAxisCoulombLocalGain
open ActualCoulombCoordinateSymbol
open ActualLocalWeakPartialRegularity
open ActualOrdinaryCoulombWeakJetStep
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus
open ActualOrdinaryCoulombJetCommutation


private theorem flux_mul_support (a t : Plane → ℝ) :
    tsupport (fun z => a z * t z) ⊆ tsupport t := by
  apply closure_minimal _ (isClosed_tsupport t)
  intro z hz
  by_contra hout
  exact hz (by change a z * t z = 0; rw [image_eq_zero_of_notMem_tsupport hout, mul_zero])

private theorem flux_mul_test_smooth {U : Set Plane} (hu : IsOpen U)
    {a t : Plane → ℝ} (ha : ContDiffOn ℝ ∞ a U) (ht : ContDiff ℝ ∞ t)
    (hs : tsupport t ⊆ U) :
    ContDiff ℝ ∞ (fun z => a z * t z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport t
  · exact (ha.contDiffAt (hu.mem_nhds (hs hz))).mul ht.contDiffAt
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    change a y * t y = 0
    rw [show t y = 0 from hy, mul_zero]

private theorem flux_partial_test (t : Plane → ℝ) (i : Fin 4)
    (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (ordinaryCoordinatePartial i t) :=
  (ht.fderiv_right (by simp)).clm_apply contDiff_const

private theorem flux_partial_support (t : Plane → ℝ) (i : Fin 4) :
    tsupport (ordinaryCoordinatePartial i t) ⊆ tsupport t :=
  tsupport_fderiv_apply_subset ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i)

private theorem flux_partial_comm (t : Plane → ℝ) (ht : ContDiff ℝ ∞ t)
    (i d : Fin 4) (z : Plane) :
    ordinaryCoordinatePartial i (ordinaryCoordinatePartial d t) z =
      ordinaryCoordinatePartial d (ordinaryCoordinatePartial i t) z := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hs : ContDiff ℝ ∞ (fderiv ℝ t) := ht.fderiv_right (by simp)
  have hd := hs.differentiable (by simp) z
  have hr (j k : Fin 4) :
      ordinaryCoordinatePartial j (ordinaryCoordinatePartial k t) z =
        fderiv ℝ (fderiv ℝ t) z (e j) (e k) := by
    change fderiv ℝ (fun y => fderiv ℝ t y (e k)) z (e j) = _
    rw [fderiv_clm_apply hd (differentiableAt_const (e k))]
    simp
  rw [hr, hr]
  exact ht.contDiffAt.isSymmSndFDerivAt (by simp) (e i) (e d)

private theorem flux_test_integrable {U : Set Plane} {f t : Plane → ℝ}
    (hf : CovariantWeakSobolev.LocallyL2 U f) (ht : Continuous t)
    (hk : HasCompactSupport t) (hs : tsupport t ⊆ U) :
    Integrable (fun z => f z * t z) volume := by
  letI : IsFiniteMeasure ((volume : Measure Plane).restrict (tsupport t)) :=
    isFiniteMeasure_restrict.mpr (hk.measure_lt_top (μ := (volume : Measure Plane))).ne
  have hLp := nativeCompactContinuous_mul_memLp (n := 4) (tsupport t) hk f t
    (hf _ hk hs) ht.continuousOn
  have hOn : IntegrableOn (fun z => t z * f z) (tsupport t) volume :=
    MemLp.integrable (by norm_num) hLp
  have hSupp : Function.support (fun z => t z * f z) ⊆ tsupport t := by
    intro z hz
    by_contra hout
    exact hz (by change t z * f z = 0; rw [image_eq_zero_of_notMem_tsupport hout, zero_mul])
  exact ((integrableOn_iff_integrable_of_support_subset hSupp).mp hOn).congr
    (Eventually.of_forall (fun z => mul_comm (t z) (f z)))

private theorem flux_coeff_integrable {U : Set Plane} (hu : IsOpen U)
    {a f t : Plane → ℝ} (ha : ContDiffOn ℝ ∞ a U)
    (hf : CovariantWeakSobolev.LocallyL2 U f)
    (ht : ContDiff ℝ ∞ t) (hk : HasCompactSupport t) (hs : tsupport t ⊆ U) :
    Integrable (fun z => (a z * f z) * t z) volume := by
  have hmul := flux_mul_support a t
  have hi := flux_test_integrable hf (flux_mul_test_smooth hu ha ht hs).continuous
    (hk.of_isClosed_subset (isClosed_tsupport _) hmul) (hmul.trans hs)
  exact hi.congr (Eventually.of_forall (fun z => by
    change f z * (a z * t z) = (a z * f z) * t z
    ring))

private theorem flux_product {U : Set Plane} (hu : IsOpen U) (i : Fin 4)
    {a f df t : Plane → ℝ} (ha : ContDiffOn ℝ ∞ a U)
    (hf : CovariantWeakSobolev.LocallyL2 U f) (hd : partialOf U i f df)
    (ht : ContDiff ℝ ∞ t) (hk : HasCompactSupport t) (hs : tsupport t ⊆ U) :
    (∫ z, (a z * f z) * ordinaryCoordinatePartial i t z) =
      -(∫ z, (a z * df z) * t z) -
        ∫ z, (ordinaryCoordinatePartial i a z * f z) * t z := by
  let v : Plane → ℝ := fun z => a z * t z
  have hv : tsupport v ⊆ tsupport t := flux_mul_support a t
  have hvC : ContDiff ℝ ∞ v := flux_mul_test_smooth hu ha ht hs
  have hvK : HasCompactSupport v := hk.of_isClosed_subset (isClosed_tsupport _) hv
  have hweak := hd v hvC hvK (hv.trans hs)
  have hvRead (z : Plane) : ordinaryCoordinatePartial i v z =
      a z * ordinaryCoordinatePartial i t z + ordinaryCoordinatePartial i a z * t z := by
    by_cases hz : z ∈ U
    · have da := (ha.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)
      have dt : DifferentiableAt ℝ t z := ht.contDiffAt.differentiableAt (by simp)
      simp only [v, ordinaryCoordinatePartial, fderiv_fun_mul da dt, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul] <;> ring
    · have htS : z ∉ tsupport t := fun hz' => hz (hs hz')
      have hvS : z ∉ tsupport v := fun hz' => htS (hv hz')
      have ht0 := image_eq_zero_of_notMem_tsupport htS
      have hv0 : ordinaryCoordinatePartial i v z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hvS (flux_partial_support v i h))
      have hdt0 : ordinaryCoordinatePartial i t z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => htS (flux_partial_support t i h))
      simp only [ht0, hv0, hdt0, mul_zero, add_zero]
  have hi := flux_coeff_integrable hu ha hf (flux_partial_test t i ht)
    (hk.of_isClosed_subset (isClosed_tsupport _) (flux_partial_support t i))
    ((flux_partial_support t i).trans hs)
  have hc := flux_coeff_integrable hu (ordinaryCoordinatePartial_contDiffOn U hu a ha i)
    hf ht hk hs
  have hleft : (∫ z, df z * v z) = ∫ z, (a z * df z) * t z :=
    integral_congr_ae (Eventually.of_forall (fun z => by dsimp only [v]; ring))
  have hright : (∫ z, f z * ordinaryCoordinatePartial i v z) =
      (∫ z, (a z * f z) * ordinaryCoordinatePartial i t z) +
        ∫ z, (ordinaryCoordinatePartial i a z * f z) * t z := by
    calc
      _ = ∫ z, (a z * f z) * ordinaryCoordinatePartial i t z +
          (ordinaryCoordinatePartial i a z * f z) * t z :=
        integral_congr_ae (Eventually.of_forall (fun z => by rw [hvRead]; ring))
      _ = _ := integral_add hi hc
  rw [hleft, hright] at hweak
  linarith

theorem flux_step {U : Set Plane} (hu : IsOpen U) {a : Block}
    (ha : ∀ r j d, ContDiffOn ℝ ∞ (a r j d) U)
    (f g : ScalarRows) (df : Fin 4 → ScalarRows) (dg : ScalarRows) (i : Fin 4)
    (hf : ∀ j, CovariantWeakSobolev.LocallyL2 U (f j))
    (hd : ∀ j d, CovariantWeakSobolev.LocallyL2 U (df j d))
    (he : ∀ r, CovariantWeakSobolev.LocallyL2 U (dg r))
    (hf' : ∀ j d, partialOf U d (f j) (df j d))
    (hg' : ∀ r, partialOf U i (g r) (dg r)) (h : divergence U a f g) :
    divergence U a (fun j => df j i) (fun r z => dg r z - shifted a f df i r z) := by
  intro r t ht hk hs
  let A (p : Fin 4 × Fin 4) := a r p.1 p.2
  let J (p : Fin 4 × Fin 4) := ∫ z, (A p z * df p.1 i z) * ordinaryCoordinatePartial p.2 t z
  let C (p : Fin 4 × Fin 4) (z : Plane) :=
    (ordinaryCoordinatePartial i (A p) z * df p.1 p.2 z +
      ordinaryCoordinatePartial p.2 (ordinaryCoordinatePartial i (A p)) z * f p.1 z) * t z
  have hA (p : Fin 4 × Fin 4) : ContDiffOn ℝ ∞ (A p) U := ha r p.1 p.2
  have hAi (p : Fin 4 × Fin 4) : ContDiffOn ℝ ∞ (ordinaryCoordinatePartial i (A p)) U :=
    ordinaryCoordinatePartial_contDiffOn U hu (A p) (hA p) i
  have hCi (p : Fin 4 × Fin 4) :
      Integrable (fun z => (ordinaryCoordinatePartial i (A p) z * df p.1 p.2 z) * t z) volume :=
    flux_coeff_integrable hu (hAi p) (hd p.1 p.2) ht hk hs
  have hCd (p : Fin 4 × Fin 4) :
      Integrable (fun z =>
        (ordinaryCoordinatePartial p.2 (ordinaryCoordinatePartial i (A p)) z * f p.1 z) * t z) volume :=
    flux_coeff_integrable hu
      (ordinaryCoordinatePartial_contDiffOn U hu _ (hAi p) p.2) (hf p.1) ht hk hs
  have hC (p : Fin 4 × Fin 4) : Integrable (C p) volume := by
    simp only [C, add_mul]
    exact (hCi p).add (hCd p)
  have hCRead (p : Fin 4 × Fin 4) : (∫ z, C p z) =
      (∫ z, (ordinaryCoordinatePartial i (A p) z * df p.1 p.2 z) * t z) +
        ∫ z, (ordinaryCoordinatePartial p.2 (ordinaryCoordinatePartial i (A p)) z * f p.1 z) * t z := by
    simpa only [C, add_mul] using integral_add (hCi p) (hCd p)
  have hp (p : Fin 4 × Fin 4) :
      (∫ z, (A p z * f p.1 z) *
        ordinaryCoordinatePartial p.2 (ordinaryCoordinatePartial i t) z) =
        -J p + ∫ z, C p z := by
    have htD := flux_partial_test t p.2 ht
    have hsD := flux_partial_support t p.2
    have hkD := hk.of_isClosed_subset (isClosed_tsupport _) hsD
    have h1 := flux_product hu i (hA p) (hf p.1) (hf' p.1 i) htD hkD (hsD.trans hs)
    have h2 := flux_product hu p.2 (hAi p) (hf p.1) (hf' p.1 p.2) ht hk hs
    calc
      _ = ∫ z, (A p z * f p.1 z) *
          ordinaryCoordinatePartial i (ordinaryCoordinatePartial p.2 t) z :=
        integral_congr_ae (Eventually.of_forall (fun z => by rw [flux_partial_comm t ht p.2 i z]))
      _ = _ := by
        rw [h1, h2, hCRead]
        dsimp only [J]
        ring
  have hsI := flux_partial_support t i
  have hD := h r (ordinaryCoordinatePartial i t) (flux_partial_test t i ht)
    (hk.of_isClosed_subset (isClosed_tsupport _) hsI) (hsI.trans hs)
  change (∫ z, g r z * ordinaryCoordinatePartial i t z) =
    -∑ p : Fin 4 × Fin 4, ∫ z, (A p z * f p.1 z) *
      ordinaryCoordinatePartial p.2 (ordinaryCoordinatePartial i t) z at hD
  have hgI := hg' r t ht hk hs
  have hTotal : (∫ z, dg r z * t z) = ∑ p : Fin 4 × Fin 4, (-J p + ∫ z, C p z) := by
    rw [hgI, hD, neg_neg]
    exact Finset.sum_congr rfl (fun p _ => hp p)
  have hShift : (fun z => shifted a f df i r z * t z) = fun z => ∑ p, C p z := by
    funext z
    simp only [shifted, Finset.sum_mul, C, A]
  change (∫ z, (dg r z - shifted a f df i r z) * t z) = -∑ p, J p
  simp only [sub_mul]
  rw [integral_sub (flux_test_integrable (he r) ht.continuous hk hs)
    (hShift.symm ▸ integrable_finsetSum Finset.univ (fun p _ => hC p)), hShift,
    integral_finsetSum Finset.univ (fun p _ => hC p), hTotal,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

#print axioms flux_step

end Knot036.Harmonic

end
