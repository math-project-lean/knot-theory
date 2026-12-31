import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryLocalTorusDetectsItsActualSecondVariation
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Sequences
import Mathlib.LinearAlgebra.Multilinear.Basis

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue

open private actual_matrix_profile_chart_is_compact from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
open private actualClosedDiskVolume finiteActualClosedDiskVolume
  original_native_affine_scalar_is_the_same_closed_disk_integral from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets
open private singleton_series_value singleton_coefficient from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor

private theorem actualDisk_compact : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
  have h : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  rw [h]
  exact isCompact_closedBall _ _

local instance : CompactSpace ActualDisk :=
  isCompact_iff_compactSpace.mp actualDisk_compact

local instance (r : ℕ) : CompactSpace (ActualProfileChart r) :=
  isCompact_iff_compactSpace.mp (actual_matrix_profile_chart_is_compact r)

/-- Lift countably many original base-chart centres by their actual zero
section. Their chart sources cover the actual tangent bundle, not a fixed
trivialization or an assumed global Euclidean model for the complement. -/
theorem the_actual_original_complement_tangent_is_second_countable (K : Representative) :
    SecondCountableTopology (ActualComplementTangent K) := by
  letI hBaseLC : LocallyCompactSpace (Complement K) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) (Complement K)
  letI hBaseSigma : SigmaCompactSpace (Complement K) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  letI hModel : SecondCountableTopology
      (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
    inferInstanceAs (SecondCountableTopology
      ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
  let f : Complement K → Set (Complement K) :=
    fun x => (chartAt (EuclideanSpace ℝ (Fin 3)) x).source
  have hf (x : Complement K) : f x ∈ 𝓝 x :=
    chart_source_mem_nhds (EuclideanSpace ℝ (Fin 3)) x
  have hBase : ∃ s : Set (Complement K), s.Countable ∧ ⋃ x ∈ s, f x = univ :=
    countable_cover_nhds_of_sigmaCompact hf
  obtain ⟨s, hs, hcover⟩ := hBase
  let z : Complement K → ActualComplementTangent K := fun x => ⟨x,0⟩
  apply ChartedSpace.secondCountable_of_countable_cover
    (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (s := z '' s) ?_ (hs.image _)
  apply Set.eq_univ_of_forall
  intro p
  have hp : p.1 ∈ ⋃ x ∈ s, f x := by rw [hcover]; exact Set.mem_univ _
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hp
  obtain ⟨hxs,hpx⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨z x,Set.mem_iUnion.mpr
    ⟨⟨x,hxs,rfl⟩,(TangentBundle.mem_chart_source_iff p (z x)).2 hpx⟩⟩

/-- The actual operator-norm jet rows live in finite-dimensional spaces.
Forget continuity injectively into the algebraic space with its genuine
finite multilinear basis; no topology on abstract possibly infinite
operators is used. -/
theorem fixed_finite_real_taylor_row_finite_dimensional (j : ℕ)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (DerivRow j E ℝ) := by
  let b := Module.finBasis ℝ E
  let b' := Module.finBasis ℝ ℝ
  let B := Basis.multilinearMap (fun _ : Fin j => b) b'
  letI : FiniteDimensional ℝ (MultilinearMap ℝ (fun _ : Fin j => E) ℝ) :=
    Module.Finite.of_basis B
  let L : DerivRow j E ℝ →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin j => E) ℝ :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  exact FiniteDimensional.of_injective L ContinuousMultilinearMap.toMultilinearMap_injective

/-- A true finite product of compact-open observations on the original
closed parameter domains. The selected ambient profile is read at its
value and every explicitly specified jet through k. -/
abbrev ActualFiniteCylinderObservableSpace (K : Representative) (r k : ℕ) :=
  (Fin r → C(ActualTimeDisk, ActualComplementTangent K)) ×
  C(ActualDisk, ℝ) × C(ActualProfileChart r, ℝ) ×
  ((j : Fin (k+1)) → C(ActualProfileChart r, DerivRow j.val (ActualProfiles r) ℝ))

def observeActualFiniteCylinder {K : Representative} {r : ℕ} (k : ℕ)
    (G : ActualFixedArityCylinder K r) : ActualFiniteCylinderObservableSpace K r k :=
  (actualTimeTangentObservation G.tori,
    actualSignedDiskObservation G, actualProfileValueObservation G,
    fun j => actualProfileJetObservation j.val G)

theorem the_actual_finite_cylinder_observable_space_is_second_countable
    (K : Representative) (r k : ℕ) :
    SecondCountableTopology (ActualFiniteCylinderObservableSpace K r k) := by
  letI : SecondCountableTopology (ActualComplementTangent K) :=
    the_actual_original_complement_tangent_is_second_countable K
  letI hDLC : LocallyCompactSpace ActualDisk := inferInstance
  letI hTDLC : LocallyCompactSpace ActualTimeDisk := inferInstance
  letI hMLC : LocallyCompactSpace (ActualProfileChart r) := inferInstance
  letI hD : SecondCountableTopology ActualDisk := inferInstance
  letI hTD : SecondCountableTopology ActualTimeDisk := inferInstance
  letI hM : SecondCountableTopology (ActualProfileChart r) := inferInstance
  letI hCurves : SecondCountableTopology (C(ActualTimeDisk, ActualComplementTangent K)) :=
    ContinuousMap.instSecondCountableTopology
  letI hDisk : SecondCountableTopology (C(ActualDisk, ℝ)) :=
    ContinuousMap.instSecondCountableTopology
  letI hBaseProfile : SecondCountableTopology (C(ActualProfileChart r, ℝ)) :=
    ContinuousMap.instSecondCountableTopology
  letI hRowDim (j : Fin (k+1)) : FiniteDimensional ℝ (DerivRow j.val (ActualProfiles r) ℝ) :=
    fixed_finite_real_taylor_row_finite_dimensional j.val (ActualProfiles r)
  letI hRowProper (j : Fin (k+1)) : ProperSpace (DerivRow j.val (ActualProfiles r) ℝ) :=
    FiniteDimensional.proper_real _
  letI hRowCountable (j : Fin (k+1)) : SecondCountableTopology
      (DerivRow j.val (ActualProfiles r) ℝ) :=
    secondCountable_of_proper
  letI hProfiles (j : Fin (k+1)) : SecondCountableTopology
      (C(ActualProfileChart r, DerivRow j.val (ActualProfiles r) ℝ)) :=
    ContinuousMap.instSecondCountableTopology
  change SecondCountableTopology ((Fin r → C(ActualTimeDisk, ActualComplementTangent K)) ×
    C(ActualDisk, ℝ) × C(ActualProfileChart r, ℝ) ×
    ((j : Fin (k+1)) → C(ActualProfileChart r, DerivRow j.val (ActualProfiles r) ℝ)))
  infer_instance

/-- Genuine signed normalizing measure on the original closed disk. The
constant is the reciprocal of its actual positive finite real Haar mass;
no arbitrary normalized density or positivity hypothesis is inserted. -/
def actualConstantNormalizedDiskForm : IntrinsicDiskForm := by
  let s := Metric.closedBall (0 : ℂ) 1
  have hmass : 0 < (volume : Measure ℂ) s :=
    Metric.measure_closedBall_pos (volume : Measure ℂ) (0 : ℂ) zero_lt_one
  have hfin : (volume : Measure ℂ) s ≠ ⊤ :=
    (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne
  have hR : 0 < (volume : Measure ℂ).real s :=
    ENNReal.toReal_pos (ne_of_gt hmass) hfin
  refine ⟨fun _ => ((volume : Measure ℂ).real s)⁻¹,fun _ _ => contDiffAt_const,?_⟩
  change (∫ _z in s, ((volume : Measure ℂ).real s)⁻¹) = 1
  rw [setIntegral_const,smul_eq_mul,mul_inv_cancel₀ (ne_of_gt hR)]

/-- An actual original meridian generator provides a default for the final
enumeration, even though the individual rank-zero layer is empty. -/
theorem the_original_cylinder_generator_space_is_nonempty
    (K : Representative) : Nonempty (IntrinsicGenerator K) := by
  obtain ⟨G,_⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalBoundaryLocalTorusDetectsItsActualSecondVariation.the_original_open_complement_has_an_escaping_torus_with_native_nonzero_second_variation
      K ∅ isCompact_empty actualConstantNormalizedDiskForm
  exact ⟨G⟩

/-- Honest C-infinity of each original finite-affine scalar, from the same
B2887 signed disk integral and its true all-order compact Bochner Taylor
rows. It supplies the smoothness needed to differentiate a difference. -/
theorem the_actual_original_atom_affine_scalar_is_smooth
    {K : Representative} {m : ℕ} (Q : IntrinsicGenerator K)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K) :
    ContDiff ℝ ∞ (fun c : Fin m → ℝ => intrinsicValue Q (affineConnection A V c)) := by
  let G := captureActualFixedArityCylinder Q
  have hG : G.toOriginal = Q := capture_fixed_arity_has_the_same_original_cylinder K Q
  letI : IsFiniteMeasure actualClosedDiskVolume := finiteActualClosedDiskVolume
  have hT := actual_compact_Bochner_integral_has_all_its_true_Taylor_rows actualClosedDiskVolume
    (fun c z => actualNativeSignedClassRow G A V z c)
    (actualNativeSignedClassRow_smooth G A V)
    (the_actual_signed_class_parameter_and_disk_jet_is_joint_continuous K Q.arity m G A V)
  have hEq (c : Fin m → ℝ) := original_native_affine_scalar_is_the_same_closed_disk_integral G A V c
  rw [← hG, funext hEq]
  exact hT.contDiff

/-- For one arity and one order, choose only actual entries of the image
subtype. This does not assert the existence of an atom in an empty layer. -/
theorem one_actual_observed_layer_has_countable_approximants
    (K : Representative) (r k : ℕ) :
    ∃ T : Set (IntrinsicGenerator K), T.Countable ∧
      ∀ G : ActualFixedArityCylinder K r,
        ∃ Gn : ℕ → ActualFixedArityCylinder K r,
          (∀ n, (Gn n).toOriginal ∈ T) ∧ ActualHigherCompactCylinderObservations k Gn G := by
  classical
  letI : SecondCountableTopology (ActualFiniteCylinderObservableSpace K r k) :=
    the_actual_finite_cylinder_observable_space_is_second_countable K r k
  let obs : ActualFixedArityCylinder K r → ActualFiniteCylinderObservableSpace K r k :=
    observeActualFiniteCylinder k
  let Img := Set.range obs
  let realizer (x : Img) : ∃ G : ActualFixedArityCylinder K r, obs G = x.val :=
    Set.mem_range.mp x.property
  let lift : Img → ActualFixedArityCylinder K r := fun x => Classical.choose (realizer x)
  have hlift (x : Img) : obs (lift x) = x.val :=
    Classical.choose_spec (realizer x)
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense Img
  let restore : Img → IntrinsicGenerator K := fun x => (lift x).toOriginal
  refine ⟨restore '' D,hDc.image restore,?_⟩
  intro G
  let g : Img := ⟨obs G,⟨G,rfl⟩⟩
  letI hObsFirst : FirstCountableTopology (ActualFiniteCylinderObservableSpace K r k) :=
    TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  letI hImgFirst : FirstCountableTopology Img :=
    TopologicalSpace.Subtype.firstCountableTopology Img
  letI hImgSeq : FrechetUrysohnSpace Img :=
    FirstCountableTopology.frechetUrysohnSpace
  have hClose : g ∈ closure D := hDd g
  obtain ⟨u,hu,huv⟩ := (mem_closure_iff_seq_limit (X := Img)).mp hClose
  let Gn : ℕ → ActualFixedArityCylinder K r := fun n => lift (u n)
  refine ⟨Gn,(fun n => ⟨u n,hu n,rfl⟩),?_⟩
  have hc : Tendsto (fun n => obs (Gn n)) atTop (𝓝 (obs G)) := by
    have he : (fun n => obs (Gn n)) = fun n => (u n).val :=
      funext fun n => hlift (u n)
    rw [he]
    exact continuous_subtype_val.continuousAt.tendsto.comp huv
  constructor
  · intro i
    have hpi : Continuous (fun v : ActualFiniteCylinderObservableSpace K r k => v.1 i) :=
      (continuous_apply i).comp continuous_fst
    exact hpi.continuousAt.tendsto.comp hc
  · have hD : Continuous (fun v : ActualFiniteCylinderObservableSpace K r k => v.2.1) :=
      continuous_fst.comp continuous_snd
    exact hD.continuousAt.tendsto.comp hc
  · intro j hj
    let i : Fin (k+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    have hi : Continuous (fun v : ActualFiniteCylinderObservableSpace K r k => v.2.2.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    exact hi.continuousAt.tendsto.comp hc

/-- Union the exact observed layers by the countable pairs (r,k), then put
their actual representatives in one original sequence. -/
theorem one_original_catalogue_contains_the_actual_fixed_order_approximation_sequences
    (K : Representative) :
    ∃ Gs : ℕ → IntrinsicGenerator K,
      ∀ (r k : ℕ) (G : ActualFixedArityCylinder K r),
        ∃ Gn : ℕ → ActualFixedArityCylinder K r,
          (∀ n, (Gn n).toOriginal ∈ Set.range Gs) ∧ ActualHigherCompactCylinderObservations k Gn G := by
  classical
  choose T hTc hT using (one_actual_observed_layer_has_countable_approximants K)
  let U : Set (IntrinsicGenerator K) := ⋃ r : ℕ, ⋃ k : ℕ, T r k
  have hc : U.Countable := countable_iUnion fun r => countable_iUnion (hTc r)
  letI : Nonempty (IntrinsicGenerator K) := the_original_cylinder_generator_space_is_nonempty K
  obtain ⟨Gs,hGs⟩ := countable_iff_exists_subset_range.mp hc
  refine ⟨Gs,?_⟩
  intro r k G
  obtain ⟨Gn,hGn,hobs⟩ := hT r k G
  refine ⟨Gn,?_,hobs⟩
  intro n
  exact hGs (mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨k,hGn n⟩⟩)

/-- A single actual weighted coordinate achieves every requested derivative
on the very same compact parameter set. The proof operates on the genuine
singleton series, not on a formally differentiated unrestricted infinite
series. -/
theorem one_original_weighted_singleton_approximates_the_actual_difference_jets
    {K : Representative} (Gs : ℕ → IntrinsicGenerator K)
    (H : ∀ (r k : ℕ) (G : ActualFixedArityCylinder K r),
      ∃ Gn : ℕ → ActualFixedArityCylinder K r,
        (∀ n, (Gn n).toOriginal ∈ Set.range Gs) ∧ ActualHigherCompactCylinderObservations k Gn G)
    (P : WeightedFamily K) (hP : P.generator = Gs)
    (Q : IntrinsicGenerator K) (m : ℕ) (A : SmoothConnection K)
    (V : Fin m → SmoothConnection K) (S : Set (Fin m → ℝ)) (hS : IsCompact S)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ i : ℕ, coefficient P (lp.single 1 i (P.weight i)) i = 1 ∧
      ∀ c ∈ S, ∀ j : ℕ, j ≤ k →
        ‖iteratedFDeriv ℝ j (fun y : Fin m → ℝ =>
          seriesValue P (lp.single 1 i (P.weight i)) (affineConnection A V y) -
            intrinsicValue Q (affineConnection A V y)) c‖ < ε := by
  classical
  let G := captureActualFixedArityCylinder Q
  have hG : G.toOriginal = Q := capture_fixed_arity_has_the_same_original_cylinder K Q
  obtain ⟨Gn,hCat,hobs⟩ := H Q.arity k G
  let fn : ℕ → (Fin m → ℝ) → ℝ :=
    fun n y => intrinsicValue (Gn n).toOriginal (affineConnection A V y)
  let f : (Fin m → ℝ) → ℝ := fun y => intrinsicValue Q (affineConnection A V y)
  have hjets (j : Fin (k+1)) : ∀ᶠ n in atTop, ∀ c ∈ S,
      ‖iteratedFDeriv ℝ j.val (fn n) c - iteratedFDeriv ℝ j.val f c‖ < ε := by
    have h :=
      the_same_original_cylinder_scalars_have_their_true_higher_compact_affine_jets
        K Q.arity k Gn G hobs m A V S hS j.val (Nat.le_of_lt_succ j.isLt)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn
    intro c hc
    simpa only [dist_eq_norm,norm_sub_rev,hG,fn,f] using hn c hc
  have hall : ∀ᶠ n in atTop, ∀ j : Fin (k+1), ∀ c ∈ S,
      ‖iteratedFDeriv ℝ j.val (fn n) c - iteratedFDeriv ℝ j.val f c‖ < ε :=
    Filter.eventually_all.mpr hjets
  obtain ⟨n,hn⟩ := hall.exists
  obtain ⟨i,hi⟩ := hCat n
  let pi : Perturbation := lp.single 1 i (P.weight i)
  have hs : (fun y : Fin m → ℝ => seriesValue P pi (affineConnection A V y)) = fn n := by
    funext y
    rw [show seriesValue P pi (affineConnection A V y) =
      intrinsicValue (P.generator i) (affineConnection A V y) from
        singleton_series_value P i (affineConnection A V y)]
    exact congrArg (fun R => intrinsicValue R (affineConnection A V y)) ((congrFun hP i).trans hi)
  refine ⟨i,?_,?_⟩
  · rw [singleton_coefficient P i i, ite_eq_left rfl]
  · intro c hc j hj
    change ‖iteratedFDeriv ℝ j
      ((fun y : Fin m → ℝ => seriesValue P pi (affineConnection A V y)) - f) c‖ < ε
    rw [hs]
    have hfn : ContDiff ℝ ∞ (fn n) :=
      the_actual_original_atom_affine_scalar_is_smooth (Gn n).toOriginal A V
    have hf : ContDiff ℝ ∞ f := the_actual_original_atom_affine_scalar_is_smooth Q A V
    have hOrder : (j : ℕ∞ω) ≤ ∞ := by simp
    rw [iteratedFDeriv_sub_apply (hfn.of_le hOrder).contDiffAt (hf.of_le hOrder).contDiffAt]
    exact hn ⟨j,Nat.lt_succ_of_le hj⟩ c hc

/-- The original density output, independently of SeriesAnalyticGoal.
One actual countable native catalogue works for every positive weight on
that same original sequence; the witness at each request is a singleton. -/
theorem the_original_cylinder_density_is_supplied_by_one_countable_catalogue :
    ∀ K : Representative, ∃ Gs : ℕ → IntrinsicGenerator K,
      ∀ P : WeightedFamily K, P.generator = Gs → CylinderDensityGoal P := by
  intro K
  obtain ⟨Gs,hGs⟩ := one_original_catalogue_contains_the_actual_fixed_order_approximation_sequences K
  refine ⟨Gs,?_⟩
  intro P hP Q m A V S hS k ε hε
  obtain ⟨i,_hi,h⟩ :=
    one_original_weighted_singleton_approximates_the_actual_difference_jets
      Gs hGs P hP Q m A V S hS k ε hε
  exact ⟨lp.single 1 i (P.weight i),h⟩

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
