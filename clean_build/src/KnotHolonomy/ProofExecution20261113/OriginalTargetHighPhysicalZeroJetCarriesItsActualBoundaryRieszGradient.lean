import KnotHolonomy.ProofExecution20261113.OriginalBoundarySmoothGradientAgreesWithItsActualHilbertGradient
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian
import KnotHolonomy.ProofExecution20261113.OriginalDenseBoundaryCatalogueRealizesItsNativeAffinePerturbedFunctional
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
import KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2
import KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 550000

open Set
open Function
open Filter
open Bundle
open Manifold
open MeasureTheory
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport
open FixedConeBridge
open HolonomyPerturbation
open SingularAnalysis
open SingularAnalysis.FixedCone
open SphereIntegration
open SU2HilbertTrace
open SU2OneForm
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open BoundaryOrbifoldSobolev
open CobordismPerturbations
open FloerCriticalContracts
open FloerGeometricContracts
open FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian
open KnotHolonomy.ProofExecution20261113.OriginalDenseBoundaryCatalogueRealizesItsNativeAffinePerturbedFunctional
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetHighPhysicalZeroJetCarriesItsActualBoundaryRieszGradient

open private coreField_memL2 physicalZeroJet_core nativeMatrixConnection native_tracePairing from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySmoothGradientAgreesWithItsActualHilbertGradient
open private compactCoreZero actual_compact_core_reads_matrix from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian

/-- Genuine high-core direction against the original compact physical test:
neither a compactness assumption on the high variation nor a new (L²) carrier. -/
theorem the_actual_high_core_zero_jet_pairs_with_its_original_compact_physical_read :
  ∀ (s : TargetSetup)
    (F : NativeCompactDirection s.x.representative s.degree) (b : NativeCore s),
    let μ := patchedConeMeasure s.x.representative (s.degree : ℝ)
    Integrable (tracePairingDensity s.degree F.1 (nativeLinearVariation b.val)) μ ∧
      ⟪actualCompactNativeL2Readout s.degree s.exponent s.degree_ne_zero
          (targetReference s.x) F,
        physicalZeroJet s.x.representative s.degree s.exponent s.degree_ne_zero
          (targetReference s.x) s.order (nativeJ s b)⟫_ℝ =
        ∫ x, tracePairingDensity s.degree F.1 (nativeLinearVariation b.val) x ∂μ := by
  intro s F b μ
  let K := s.x.representative
  let n := s.degree
  let ell := s.exponent
  let hn := s.degree_ne_zero
  let R := targetReference s.x
  let a : Core K n ell hn R 0 := compactCoreZero n ell hn R F
  have hF : nativeMatrixConnection a.val = F.1 := by
    apply Subtype.ext
    funext x
    apply ContinuousLinearMap.ext
    intro u
    exact actual_compact_core_reads_matrix n ell hn R F x u
  have hb (x : Complement K) (u : TangentSpace (𝓡 3) x) :
      matrixOneForm b.val x u = (nativeLinearVariation b.val).val x u := rfl
  have hPoint (x : Complement K) :
      extendedInner K (n : ℝ) 1 x (nativePerturbationField K a.val x)
        (nativePerturbationField K b.val x) =
      tracePairingDensity n F.1 (nativeLinearVariation b.val) x := by
    exact (native_tracePairing hn a.val b.val (nativeLinearVariation b.val) hb x).trans
      (congrArg (fun W : SmoothConnection K =>
        tracePairingDensity n W (nativeLinearVariation b.val) x) hF)
  have hI := native_pairing_integrable K hn 1 _ _
    (coreField_memL2 a) (coreField_memL2 b)
  refine ⟨hI.congr (Filter.Eventually.of_forall hPoint), ?_⟩
  change ⟪physicalZeroJet K n ell hn R 0 (coreToBanach K n ell hn R 0 a),
      physicalZeroJet K n ell hn R s.order (coreToBanach K n ell hn R s.order b)⟫_ℝ = _
  rw [physicalZeroJet_core, physicalZeroJet_core, toH_inner K hn]
  exact integral_congr_ae (Filter.Eventually.of_forall hPoint)

end KnotHolonomy.ProofExecution20261113.OriginalTargetHighPhysicalZeroJetCarriesItsActualBoundaryRieszGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetHighPhysicalZeroJetCarriesItsActualBoundaryRieszGradient
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth

private abbrev OriginalHighActualSignedAtom (s : TargetSetup)
    (g : IntrinsicGenerator s.x.representative) :=
  ActualNativeBanachSmoothSignedAtom s.x.representative s.degree s.exponent
    (by exact_mod_cast s.degree_pos) (targetReference s.x) s.order g

/-- The completed signed atom uses exactly the native affine line on the
original high smooth core. It does not use differentiability of an alternate series. -/
private theorem actualHighSignedAtomReadsNativeSmoothLine (s : TargetSetup)
    (g : IntrinsicGenerator s.x.representative) (H : OriginalHighActualSignedAtom s g)
    (a b : NativeCore s) :
    HasDerivAt (fun t : ℝ => intrinsicValue g (nativeOriginalLine s a b t))
      (H.derivative (nativeJ s a) (nativeJ s b)) 0 := by
  let K := s.x.representative
  let n := s.degree
  let ell := s.exponent
  let hn := s.degree_ne_zero
  let R := targetReference s.x
  let k := s.order
  have hm := OriginalBoundarySobolevHasItsActualBanachModel.the_original_boundary_sobolev_completion_is_its_actual_banach_model
    K n ell hn R k
  have he (t : ℝ) :
      H.value (nativeJ s a + t • nativeJ s b) =
        intrinsicValue g (nativeOriginalLine s a b t) := by
    obtain ⟨w,_,hj,hW⟩ := its_original_high_core_realizes_the_same_affine_holonomy_input
      K n ell hn R k hm a 1 (fun _ : Fin 1 => b) (fun _ => t)
    have hw : nativeJ s w = nativeJ s a + t • nativeJ s b := by
      simpa only [nativeJ,Fin.sum_univ_one] using hj
    rw [← hw]
    exact (H.core_read w).trans (congrArg (intrinsicValue g) hW)
  have hLine : HasDerivAt (fun t : ℝ => nativeJ s a + t • nativeJ s b)
      (nativeJ s b) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (x := (0 : ℝ))).smul_const (nativeJ s b)).const_add (nativeJ s a)
  have hComp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (H.derivative_realizes (nativeJ s a)) hLine (by simp)
  exact hComp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (he t).symm)

def actualSinglePhysicalParameter {K : Representative}
    (P : WeightedFamily K) (i : ℕ) : Perturbation :=
  lp.single 1 i (P.weight i)

theorem actualSinglePhysicalParameter_off {K : Representative}
    (P : WeightedFamily K) (i j : ℕ) (h : j ≠ i) :
    actualSinglePhysicalParameter P i j = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 i (P.weight i) h

theorem actualSinglePhysicalParameter_apply {K : Representative}
    (P : WeightedFamily K) (i : ℕ) :
    actualSinglePhysicalParameter P i i = P.weight i :=
  lp.single_apply_self (E := fun _ : ℕ => ℝ) 1 i (P.weight i)

theorem actualSinglePhysicalParameter_norm {K : Representative}
    (P : WeightedFamily K) (i : ℕ) :
    ‖actualSinglePhysicalParameter P i‖ = P.weight i := by
  let p := actualSinglePhysicalParameter P i
  have hNorm : HasSum (fun j : ℕ => ‖p j‖) ‖p‖ := by
    simpa only [ENNReal.toReal_one,Real.rpow_one] using
      lp.hasSum_norm (p := (1 : ENNReal)) (by simp) p
  have hSingle : HasSum (fun j : ℕ => ‖p j‖) ‖p i‖ :=
    hasSum_single i (fun j h => by
      rw [show p j = 0 from actualSinglePhysicalParameter_off P i j h,norm_zero])
  change ‖p‖ = P.weight i
  rw [hNorm.unique hSingle, show p i = P.weight i from actualSinglePhysicalParameter_apply P i,
    Real.norm_eq_abs, abs_of_pos (P.weight_pos i)]


/-- A true original scaled coordinate, not a unit coefficient in the raw
ell-one coordinates. Its image under the exact coefficient transfer is the
same coefficient on P, with P's physical weight. -/
theorem actual_high_single_positive_coordinate_transfers_to_its_physical_weight
    {K : Representative} (P Q : WeightedFamily K) (T : Perturbation →L[ℝ] Perturbation)
    (hT : ∀ q i, coefficient P (T q) i = coefficient Q q i) (i : ℕ) :
    coefficient Q (actualSinglePhysicalParameter Q i) i = 1 ∧
      T (actualSinglePhysicalParameter Q i) = actualSinglePhysicalParameter P i := by
  have hQ : coefficient Q (actualSinglePhysicalParameter Q i) i = 1 := by
    rw [FloerPerturbations.coefficient,actualSinglePhysicalParameter_apply,div_self (Q.weight_pos i).ne']
  refine ⟨hQ,?_⟩
  apply Subtype.ext
  funext j
  have hj := hT (actualSinglePhysicalParameter Q i) j
  by_cases hji : j = i
  · subst j
    have he : (T (actualSinglePhysicalParameter Q i)) i / P.weight i = 1 := hj.trans hQ
    have hp := (div_eq_iff (P.weight_pos i).ne').mp he
    simpa only [one_mul,actualSinglePhysicalParameter_apply] using hp
  · have he : (T (actualSinglePhysicalParameter Q i)) j / P.weight j = 0 := by
      simpa only [FloerPerturbations.coefficient,actualSinglePhysicalParameter_off Q i j hji,zero_div] using hj
    have hz := (div_eq_iff (P.weight_pos j).ne').mp he
    simpa only [zero_mul,actualSinglePhysicalParameter_off P i j hji] using hz

end KnotHolonomy.ProofExecution20261113.OriginalTargetHighPhysicalZeroJetCarriesItsActualBoundaryRieszGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetHighPhysicalZeroJetCarriesItsActualBoundaryRieszGradient
open KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2
open KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open private original_compact_smooth_rate_identifies_its_native_Riesz_reads from
  KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2

set_option maxHeartbeats 950000 in
theorem actualHighSignedAtomIsBoundedOnItsTwoOriginalCoreDirections :
  ∀ (s : TargetSetup) (P : WeightedFamily s.x.representative)
    (hP : ActualOriginalCompactFirstBudget s.degree P) (ρ : ℕ → ℝ)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1 ∧
      ∀ z : ℂ, ρ i ≤ ‖z‖ → (P.generator i).disk_density.density z = 0)
    (i : ℕ) (H : OriginalHighActualSignedAtom s (P.generator i))
    (a b : NativeCore s),
    ‖H.derivative (nativeJ s a) (nativeJ s b)‖ ≤ P.weight i *
      ‖physicalZeroJet s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order (nativeJ s b)‖ := by
  intro s P hP ρ hρ i H a b
  classical
  let K := s.x.representative
  let ν := s.degree
  let ell := s.exponent
  let hν : 0 < (ν : ℝ) := by exact_mod_cast s.degree_pos
  let R := targetReference s.x
  let A := coreConnection R a.val
  let p := actualSinglePhysicalParameter P i
  let gauge : SmoothGauge K := ⟨fun _ => 1,contMDiff_const⟩
  let C := ⋃ j : ↥({i} : Finset ℕ), ⋃ k : Fin (P.generator j.val).arity,
    (P.generator j.val).tori.q k '' (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) (ρ j.val))
  have ho (j : ℕ) (hj : j ∉ ({i} : Finset ℕ)) : p j = 0 :=
    actualSinglePhysicalParameter_off P i j (by simpa only [Finset.mem_singleton] using hj)
  have hCollar (j : ℕ) (_ : j ∈ ({i} : Finset ℕ)) :
      0 < ρ j ∧ ρ j < 1 ∧
        ∀ z : ℂ, ‖z‖ ≤ 1 → ρ j ≤ ‖z‖ → (P.generator j).disk_density.density z = 0 :=
    ⟨(hρ j).1,(hρ j).2.1,fun z _ hz => (hρ j).2.2 z hz⟩
  obtain ⟨hc,hValue,F,Fg,hOff,hD,_,_⟩ :=
    the_original_finite_native_catalogue_has_its_actual_gauge_covariant_physical_gradient
      ν hν.ne' P p {i} ρ ho hCollar A gauge
  let E : NativeCompactDirection K ν := ⟨F,
    original_pointwise_compact_gradient_has_its_actual_test_support ν F C hc
      (fun x hx u => (hOff x hx u).1)⟩
  let e : L2Tangent K ν ell hν.ne' R 0 := originalCompactTangentImage ν ell hν R E
  have hRead : ActualOriginalCompactFirstRead ν ell hν R P p A e :=
    original_compact_smooth_rate_identifies_its_native_Riesz_reads ν ell hν R A P hP p E hD
  have hz : ActualOriginalCompactFirstRead ν ell hν R P 0 A 0 := by
    intro W
    simp [originalSignedCompactFirstRate,FloerPerturbations.coefficient]
  have hNormE : ‖actualCompactNativeL2Readout ν ell hν.ne' R E‖ ≤ P.weight i := by
    have hd := original_native_Riesz_pair_difference_is_bounded_by_its_true_parameter_difference
      ν ell hν R A P hP p 0 e 0 hRead hz
    have hp : ‖p‖ = P.weight i := actualSinglePhysicalParameter_norm P i
    have hNorm : ‖e‖ = ‖actualCompactNativeL2Readout ν ell hν.ne' R E‖ := rfl
    rw [sub_zero,sub_zero,hNorm,hp] at hd
    exact hd
  have hOne : coefficient P p i = 1 := by
    rw [FloerPerturbations.coefficient,show p i = P.weight i from actualSinglePhysicalParameter_apply P i,
      div_self (P.weight_pos i).ne']
  have hs (D : SmoothConnection K) : seriesValue P p D = intrinsicValue (P.generator i) D := by
    rw [hValue D,Finset.sum_singleton,hOne,one_mul]
  have hDer := actualHighSignedAtomReadsNativeSmoothLine s (P.generator i) H a b
  have hDerSeries : HasDerivAt (fun t : ℝ => seriesValue P p (nativeOriginalLine s a b t))
        (H.derivative (nativeJ s a) (nativeJ s b)) 0 :=
    hDer.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hs _)
  have hIdent := hDerSeries.unique (hD (nativeLinearVariation b.val)).2
  have ht := (the_actual_high_core_zero_jet_pairs_with_its_original_compact_physical_read s E b).2
  rw [hIdent,← ht]
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul_of_nonneg_right hNormE (norm_nonneg _))

end KnotHolonomy.ProofExecution20261113.OriginalTargetHighPhysicalZeroJetCarriesItsActualBoundaryRieszGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetHighPhysicalZeroJetCarriesItsActualBoundaryRieszGradient

set_option maxHeartbeats 1300000 in
/-- Factor the actual high Banach derivative through its literal physical zero slot.
The lifted functional is controlled on the image even when the zero slot has a kernel. -/
private theorem originalHighZeroJetNaturallySuppliesItsRiesz (s : TargetSetup)
    (D : s.BanachSpace →L[ℝ] ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hD : ∀ x : s.BanachSpace, ‖D x‖ ≤ B *
      ‖physicalZeroJet s.x.representative s.degree s.exponent s.degree_ne_zero
          (targetReference s.x) s.order x‖) :
    ∃ G : L2Tangent s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order,
      ‖G‖ ≤ B ∧
      gradientDifferential s.x.representative s.degree s.exponent s.degree_ne_zero
          (targetReference s.x) s.order G = D ∧
      ∀ G' : L2Tangent s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order,
        gradientDifferential s.x.representative s.degree s.exponent s.degree_ne_zero
          (targetReference s.x) s.order G' = D → G' = G := by
  classical
  let K := s.x.representative
  let ν := s.degree
  let ell := s.exponent
  let hn := s.degree_ne_zero
  let R := targetReference s.x
  let k := s.order
  let Y := H K (ν : ℝ)
  let X := s.BanachSpace
  let Z : X →L[ℝ] Y := physicalZeroJet K ν ell hn R k
  let J : NativeCore s → X := nativeJ s
  let U := l2TangentSubmodule K ν ell hn R k
  let S := LinearMap.range Z.toLinearMap
  have hj : DenseRange J :=
    OriginalTargetChernSimonsHasItsActualBanachCubic.original_target_same_core_has_dense_native_j s
  have hu : IsClosed (U : Set Y) := isClosed_closure
  letI : CompleteSpace U := hu.completeSpace_coe
  have hZ (x : X) : Z x ∈ U := by
    have hs : Set.range J ⊆ {y : X | Z y ∈ U} := by
      rintro _ ⟨a,rfl⟩
      exact (Submodule.le_topologicalClosure _)
        (Submodule.subset_span (Set.mem_range_self a))
    exact closure_minimal hs (hu.preimage Z.continuous) (hj x)
  have hSU : S ≤ U := by
    rintro _ ⟨a,rfl⟩
    exact hZ a
  have hUS : U ≤ S.topologicalClosure := by
    have hspan : Submodule.span ℝ (Set.range fun a : NativeCore s => Z (J a)) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact ⟨J a,rfl⟩
    intro x hx
    change x ∈ closure (S : Set Y)
    exact closure_mono hspan hx
  have hCl : S.topologicalClosure = U := by
    apply le_antisymm _ hUS
    intro y hy
    exact closure_minimal hSU hu hy
  let embed : S →ₗ[ℝ] U := Submodule.inclusion hSU
  have hDense : DenseRange embed := by
    intro y
    apply closure_subtype.mpr
    have hImage : (fun x : U => (x : Y)) '' Set.range embed = (S : Set Y) := by
      ext z
      constructor
      · rintro ⟨_,⟨v,rfl⟩,rfl⟩
        exact v.property
      · intro hV
        exact ⟨embed ⟨z,hV⟩, ⟨⟨z,hV⟩,rfl⟩, rfl⟩
    rw [hImage]
    change y.val ∈ (S.topologicalClosure : Submodule ℝ Y)
    rw [hCl]
    exact y.property
  let lift (z : S) : X := Classical.choose z.property
  have hLift (z : S) : Z (lift z) = z.val := Classical.choose_spec z.property
  have hEq (a b : X) (hab : Z a = Z b) : D a = D b := by
    have hZero : Z (a-b) = 0 := by rw [map_sub,hab,sub_self]
    have hb := hD (a-b)
    change ‖D (a-b)‖ ≤ B * ‖Z (a-b)‖ at hb
    have hsmall : ‖D (a-b)‖ ≤ 0 := by simpa only [hZero,norm_zero,mul_zero] using hb
    have hd : D (a-b) = 0 := norm_le_zero_iff.mp hsmall
    rwa [map_sub,sub_eq_zero] at hd
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun z => D (lift z)
      map_add' := by
        intro a b
        rw [← map_add]
        apply hEq
        simp only [hLift,map_add,Submodule.coe_add]
      map_smul' := by
        intro c a
        change D (lift (c • a)) = c • D (lift a)
        rw [← map_smul]
        apply hEq
        simp only [hLift,map_smul,Submodule.coe_smul] }
  have hL (z : S) : ‖L z‖ ≤ B * ‖embed z‖ := by
    change ‖D (lift z)‖ ≤ B * ‖z.val‖
    rw [← hLift z]
    exact hD (lift z)
  let M : U →L[ℝ] ℝ := L.extendOfNorm embed
  let G : U := (InnerProductSpace.toDual ℝ U).symm M
  have hG : ‖G‖ ≤ B := by
    rw [show ‖G‖ = ‖M‖ from (InnerProductSpace.toDual ℝ U).symm.norm_map M]
    exact LinearMap.opNorm_extendOfNorm_le hDense hB hL
  have hDer : gradientDifferential K ν ell hn R k G = D := by
    apply ContinuousLinearMap.ext
    intro x
    let v : S := ⟨Z x,⟨x,rfl⟩⟩
    change ⟪G,embed v⟫_ℝ = D x
    rw [show ⟪G,embed v⟫_ℝ = M (embed v) from InnerProductSpace.toDual_symm_apply,
      show M (embed v) = L v from LinearMap.extendOfNorm_eq hDense ⟨B,hL⟩ v]
    exact hEq (lift v) x (hLift v)
  refine ⟨G,hG,hDer,?_⟩
  intro G' hg'
  let Δ : U := G'-G
  let f : U →L[ℝ] ℝ := innerSL ℝ Δ
  have hEqEmbed : Set.range embed ⊆ {v : U | f v = 0} := by
    rintro _ ⟨v,rfl⟩
    have eg' := DFunLike.congr_fun hg' (lift v)
    have eg := DFunLike.congr_fun hDer (lift v)
    have he : (embed v : Y) = Z (lift v) := (hLift v).symm
    have hh' : ⟪G',embed v⟫_ℝ = D (lift v) := by
      change ⟪(G' : Y),(embed v : Y)⟫_ℝ = D (lift v)
      rw [he]
      exact eg'
    have hh : ⟪G,embed v⟫_ℝ = D (lift v) := by
      change ⟪(G : Y),(embed v : Y)⟫_ℝ = D (lift v)
      rw [he]
      exact eg
    change ⟪Δ,embed v⟫_ℝ = 0
    simp only [Δ,inner_sub_left,hh',hh,sub_self]
  have hz : f Δ = 0 :=
    closure_minimal hEqEmbed (isClosed_eq f.continuous continuous_const) (hDense Δ)
  change ⟪Δ,Δ⟫_ℝ = 0 at hz
  rw [real_inner_self_eq_norm_sq] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg Δ] : ‖Δ‖ = 0))

end KnotHolonomy.ProofExecution20261113.OriginalTargetHighPhysicalZeroJetCarriesItsActualBoundaryRieszGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetHighPhysicalZeroJetCarriesItsActualBoundaryRieszGradient
open KnotHolonomy.ProofExecution20261113.OriginalTargetPerturbedFunctionalHasItsActualBanachSmoothness
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open KnotHolonomy.ProofExecution20261113.OriginalWeightedBoundaryGradientConvergesInItsActualNativeL2
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open private nativeU_smooth_from_actualCS_and_joint from
  KnotHolonomy.ProofExecution20261113.OriginalDenseBoundaryCatalogueRealizesItsNativeAffinePerturbedFunctional

private theorem actualHighSignedAtomIsBoundedOnItsWholeNativeBanach
    (s : TargetSetup) (P : WeightedFamily s.x.representative)
    (hP : ActualOriginalCompactFirstBudget s.degree P) (ρ : ℕ → ℝ)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1 ∧
      ∀ z : ℂ, ρ i ≤ ‖z‖ → (P.generator i).disk_density.density z = 0)
    (i : ℕ) (H : OriginalHighActualSignedAtom s (P.generator i)) :
    ∀ x v : s.BanachSpace, ‖H.derivative x v‖ ≤ P.weight i *
      ‖physicalZeroJet s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order v‖ := by
  let X := s.BanachSpace
  let Z := physicalZeroJet s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order
  let j : NativeCore s → X := nativeJ s
  have hj : DenseRange j :=
    OriginalTargetChernSimonsHasItsActualBanachCubic.original_target_same_core_has_dense_native_j s
  have hd : Continuous H.derivative := by
    have he : H.derivative = fderiv ℝ H.value :=
      funext fun x => (H.derivative_realizes x).fderiv.symm
    rw [he]
    exact H.smooth.continuous_fderiv (by simp)
  have hOnA (a : NativeCore s) (v : X) :
      ‖H.derivative (j a) v‖ ≤ P.weight i * ‖Z v‖ := by
    have hCore : Set.range j ⊆ {v : X | ‖H.derivative (j a) v‖ ≤ P.weight i * ‖Z v‖} := by
      rintro _ ⟨b,rfl⟩
      exact actualHighSignedAtomIsBoundedOnItsTwoOriginalCoreDirections s P hP ρ hρ i H a b
    exact closure_minimal hCore
      (isClosed_le (H.derivative (j a)).continuous.norm (Z.continuous.norm.const_mul _)) (hj v)
  intro x v
  have hs : Set.range j ⊆ {x : X | ‖H.derivative x v‖ ≤ P.weight i * ‖Z v‖} := by
    rintro _ ⟨a,rfl⟩
    exact hOnA a v
  have hv : Continuous (fun x : X => ‖H.derivative x v‖) :=
    (hd.clm_apply continuous_const).norm
  exact closure_minimal hs (isClosed_le hv continuous_const) (hj x)

/-- The original signed operator series affords a bound in the physical
zero-slot norm. No norm control is assumed on that derivative. -/
private theorem actualOriginalHighSignedSeriesHasPhysicalZeroJetDomination
    (s : TargetSetup) (P Q : WeightedFamily s.x.representative)
    (T : Perturbation →L[ℝ] Perturbation)
    (hT : ∀ q i, coefficient P (T q) i = coefficient Q q i)
    (hP : ActualOriginalCompactFirstBudget s.degree P) (ρ : ℕ → ℝ)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1 ∧
      ∀ z : ℂ, ρ i ≤ ‖z‖ → (P.generator i).disk_density.density z = 0)
    (H : ∀ i, OriginalHighActualSignedAtom s (P.generator i))
    (q : Perturbation) (U : s.BanachSpace → ℝ)
    (hSum : ∀ x, HasSum (fun i => coefficient Q q i • (H i).derivative x)
      (fderiv ℝ U x)) :
    ∀ x v : s.BanachSpace, ‖fderiv ℝ U x v‖ ≤ ‖T q‖ *
      ‖physicalZeroJet s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order v‖ := by
  intro x v
  let Z := physicalZeroJet s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order
  let f (i : ℕ) := coefficient Q q i * (H i).derivative x v
  have hf : HasSum f (fderiv ℝ U x v) := by
    simpa only [f,ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      using (ContinuousLinearMap.apply ℝ ℝ v).hasSum (hSum x)
  have hMul (i : ℕ) : ‖coefficient Q q i‖ * P.weight i = ‖(T q) i‖ := by
    rw [← hT q i]
    simp only [FloerPerturbations.coefficient,Real.norm_eq_abs,abs_div,abs_of_pos (P.weight_pos i)]
    exact div_mul_cancel₀ _ (P.weight_pos i).ne'
  have hLe (i : ℕ) : ‖f i‖ ≤ ‖(T q) i‖ * ‖Z v‖ := by
    calc
      ‖f i‖ = ‖coefficient Q q i‖ * ‖(H i).derivative x v‖ := norm_mul _ _
      _ ≤ ‖coefficient Q q i‖ * (P.weight i * ‖Z v‖) :=
        mul_le_mul_of_nonneg_left
          (actualHighSignedAtomIsBoundedOnItsWholeNativeBanach s P hP ρ hρ i (H i) x v)
          (norm_nonneg _)
      _ = ‖(T q) i‖ * ‖Z v‖ := by rw [← mul_assoc,hMul]
  have hNorm : HasSum (fun j : ℕ => ‖(T q) j‖) ‖T q‖ := by
    simpa only [ENNReal.toReal_one,Real.rpow_one] using
      lp.hasSum_norm (p := (1 : ENNReal)) (by simp) (T q)
  have hBound := hNorm.mul_right ‖Z v‖
  have hs : Summable (fun i => ‖f i‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hLe hBound.summable
  calc
    ‖fderiv ℝ U x v‖ = ‖∑' i, f i‖ := congrArg norm hf.tsum_eq.symm
    _ ≤ ∑' i, ‖f i‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' i, ‖(T q) i‖ * ‖Z v‖ := hs.tsum_le_tsum hLe hBound.summable
    _ = ‖T q‖ * ‖Z v‖ := hBound.tsum_eq

/-- The exact old derivative predicate, on the original high completed Sobolev carrier. -/
def OriginalHighPhysicalBoundaryGradientRead (s : TargetSetup)
    (Q : WeightedFamily s.x.representative) (hB : NativeExtension s Q) (q : Perturbation)
    (G : s.BanachSpace → L2Tangent s.x.representative s.degree s.exponent
      s.degree_ne_zero (targetReference s.x) s.order) : Prop :=
  ∀ x, HasFDerivAt (nativeU s Q hB q)
    (gradientDifferential s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order (G x)) x

private theorem actualHighBanachPerturbationHasItsUniqueNativePhysicalGradient
    (s : TargetSetup) (Q : WeightedFamily s.x.representative) (hB : NativeExtension s Q)
    (q : Perturbation) (B : ℝ) (hB0 : 0 ≤ B)
    (hSmooth : ContDiff ℝ ∞ (nativeU s Q hB q))
    (hD : ∀ x v : s.BanachSpace, ‖fderiv ℝ (nativeU s Q hB q) x v‖ ≤ B *
      ‖physicalZeroJet s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order v‖) :
    (∃! V, OriginalHighPhysicalBoundaryGradientRead s Q hB q V) ∧
      ∀ V, OriginalHighPhysicalBoundaryGradientRead s Q hB q V → ∀ x, ‖V x‖ ≤ B := by
  have hd (x : s.BanachSpace) : HasFDerivAt (nativeU s Q hB q)
      (fderiv ℝ (nativeU s Q hB q) x) x :=
    ((hSmooth.differentiable (by simp)) x).hasFDerivAt
  choose G hNorm hEq hUnique using fun x =>
    originalHighZeroJetNaturallySuppliesItsRiesz s (fderiv ℝ (nativeU s Q hB q) x) B hB0 (hD x)
  have hG : OriginalHighPhysicalBoundaryGradientRead s Q hB q G := by
    intro x
    exact (hEq x).symm ▸ hd x
  have hId (V) (hV : OriginalHighPhysicalBoundaryGradientRead s Q hB q V) : V = G :=
    funext fun x => hUnique x (V x) ((hV x).unique (hd x))
  refine ⟨⟨G,hG,hId⟩,?_⟩
  intro V hV x
  rw [hId V hV]
  exact hNorm x

/-- Exact endpoint conversion when the given original realization uses this
same family. This conversion does not posit an original boundary realization. -/
theorem original_high_physical_read_is_the_unchanged_floer_existence_goal
    (s : TargetSetup) (B : BoundaryRealizationData s.x.representative s.degree
      s.exponent s.degree_ne_zero (targetReference s.x) s.order)
    (Q : WeightedFamily s.x.representative) (hB : NativeExtension s Q)
    (hQ : B.family = Q)
    (h : ∀ q, ∃! V, OriginalHighPhysicalBoundaryGradientRead s Q hB q V) :
    L2GradientExistenceGoal s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order B := by
  subst Q
  exact h

theorem the_same_original_target_high_catalogue_has_its_unique_native_physical_gradient :
  ∀ (s : TargetSetup),
    let K := s.x.representative
    let R := targetReference s.x
    ∃ (P Q : WeightedFamily K) (ρ : ℕ → ℝ) (T : Perturbation →L[ℝ] Perturbation)
      (hS : NativeCompletionExtension s Q) (hB : NativeExtension s Q),
      (∀ i, 0 < ρ i ∧ ρ i < 1 ∧
        (∀ z : ℂ, ρ i ≤ ‖z‖ → (P.generator i).disk_density.density z = 0) ∧
        (∫ z in Metric.closedBall (0 : ℂ) 1, (P.generator i).disk_density.density z) = 1) ∧
      CylinderDensityGoal P ∧ ActualOriginalCompactFirstBudget s.degree P ∧
      Q.generator = P.generator ∧ (∀ i, P.weight i ≤ Q.weight i) ∧
      (∀ q : Perturbation, ‖T q‖ ≤ ‖q‖ ∧ ∀ i, coefficient P (T q) i = coefficient Q q i) ∧
      (∀ q : Perturbation,
        (∃! V, OriginalHighPhysicalBoundaryGradientRead s Q hB q V) ∧
          ∀ V, OriginalHighPhysicalBoundaryGradientRead s Q hB q V →
            ∀ x : s.BanachSpace, ‖V x‖ ≤ ‖T q‖) ∧
      ∀ B : BoundaryRealizationData K s.degree s.exponent s.degree_ne_zero R s.order,
        B.family = Q → L2GradientExistenceGoal K s.degree s.exponent s.degree_ne_zero R s.order B := by
  intro s K R
  let hn : 0 < (s.degree : ℝ) := by exact_mod_cast s.degree_pos
  obtain ⟨Gs,ρ,hCollared,hDense,hChoose⟩ :=
    the_same_original_interior_catalogue_has_its_strong_physical_L2_gradient_and_completed_gauge K
  obtain ⟨P,_,hGenP,_,hP,_,_,_,_,_⟩ := hChoose s.degree hn
  have hρ (i : ℕ) : 0 < ρ i ∧ ρ i < 1 ∧
      ∀ z : ℂ, ρ i ≤ ‖z‖ → (P.generator i).disk_density.density z = 0 := by
    have h := hCollared i
    refine ⟨h.1,h.2.1,?_⟩
    intro z hz
    rw [hGenP]
    exact h.2.2.2.2.2.1 z hz
  have hGeometric (i : ℕ) : 0 < ρ i ∧ ρ i < 1 ∧
      (∀ z : ℂ, ρ i ≤ ‖z‖ → (P.generator i).disk_density.density z = 0) ∧
      (∫ z in Metric.closedBall (0 : ℂ) 1, (P.generator i).disk_density.density z) = 1 := by
    refine ⟨(hρ i).1,(hρ i).2.1,(hρ i).2.2,?_⟩
    rw [hGenP]
    exact (hCollared i).2.2.2.2.2.2
  obtain ⟨Q,H,T,hS,hB,M,C,hCS,hGen,hWeight,hTransfer,_,hSmooth,hBoth⟩ :=
    the_same_original_target_perturbed_functional_has_its_actual_banach_smoothness s P
  have hAll (q : Perturbation) :
      (∃! V, OriginalHighPhysicalBoundaryGradientRead s Q hB q V) ∧
      ∀ V, OriginalHighPhysicalBoundaryGradientRead s Q hB q V →
        ∀ x : s.BanachSpace, ‖V x‖ ≤ ‖T q‖ := by
    let U := nativeU s Q hB q
    have hU : ContDiff ℝ ∞ U :=
      nativeU_smooth_from_actualCS_and_joint s Q hB hCS q (hSmooth q)
    have hSeries : ∀ x : s.BanachSpace, HasSum
        (fun i => coefficient Q q i • (H i).derivative x) (fderiv ℝ U x) :=
      (hBoth q).2.2.2.2.1
    have hDom := actualOriginalHighSignedSeriesHasPhysicalZeroJetDomination
      s P Q T (fun q i => (hTransfer q).2 i) hP ρ hρ H q U hSeries
    exact actualHighBanachPerturbationHasItsUniqueNativePhysicalGradient
      s Q hB q ‖T q‖ (norm_nonneg _) hU hDom
  refine ⟨P,Q,ρ,T,hS,hB,hGeometric,hDense P hGenP,hP,hGen,hWeight,hTransfer,hAll,?_⟩
  intro B hBQ
  exact original_high_physical_read_is_the_unchanged_floer_existence_goal
    s B Q hB hBQ (fun q => (hAll q).1)

end KnotHolonomy.ProofExecution20261113.OriginalTargetHighPhysicalZeroJetCarriesItsActualBoundaryRieszGradient
