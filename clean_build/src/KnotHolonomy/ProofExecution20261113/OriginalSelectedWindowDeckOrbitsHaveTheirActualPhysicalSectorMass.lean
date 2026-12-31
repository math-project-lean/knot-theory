import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasQuotientsItsSameCyclicSphereGeometry
import KnotHolonomy.ProofExecution20261113.OriginalInvertedBubbleHasItsActualQuantizedSignedCharge
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverMeasure

noncomputable section
open Set MeasureTheory Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.SharedGeometry (E2)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone (coverMap)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover (coverMap_deck coverMap_continuous normalRotation normalRotation_complex)
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V coordinateTwoSquare)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open OriginalInvertedBubbleHasItsActualQuantizedSignedCharge
open OriginalInvertedBubbleHasItsActualVanishingOuterChernPeriod
open OriginalSelectedAnnularSpheresHaveTheirActualSmallDegreeError
open scoped BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8500000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass

open private deck_intCast_surjective finiteDeckCircle finiteDeckCircle_intCast finiteDeckCircle_injective
  finiteDeckCircle_range finiteDeckCircle_one finiteDeckCircle_mul spatialRotation spatialRotation_proj spatialRotation_apply
  spatialRotation_one spatialRotation_mul normalProjection_apply normalInclusion_apply tangential_apply from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
open private compact_L1_converges_integral from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionCountsItsSameDeckOrbitEnergy

abbrev NativeAction (ν : ℕ) := DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4

def originalDeckRows (ν : ℕ) (O : NativeAction ν) : Prop :=
  ∀ (k : ℤ) (x : E4), O (Multiplicative.ofAdd (k : ZMod ν)) x = ASDAdjoint.deckCoordinates ν k x

private theorem exact_native_spatial_action (ν : ℕ) [NeZero ν] (O : NativeAction ν)
    (hO : originalDeckRows ν O) (g : DeckGroup ν) (x : E4) :
    O g x = spatialRotation (finiteDeckCircle ν g) x := by
  obtain ⟨k,rfl⟩ := deck_intCast_surjective ν g
  rw [hO k x,finiteDeckCircle_intCast]
  rfl

private theorem original_action_one (ν : ℕ) [NeZero ν] (O : NativeAction ν)
    (hO : originalDeckRows ν O) (x : E4) : O 1 x = x := by
  rw [exact_native_spatial_action ν O hO,finiteDeckCircle_one,spatialRotation_one]

private theorem original_action_mul (ν : ℕ) [NeZero ν] (O : NativeAction ν)
    (hO : originalDeckRows ν O) (g h : DeckGroup ν) (x : E4) :
    O (g*h) x = O g (O h x) := by
  repeat rw [exact_native_spatial_action ν O hO]
  rw [finiteDeckCircle_mul,spatialRotation_mul]

/-- The strict maximum of the same actual first normal coordinate. The discarded
ties are null, not removed by imposing an extra regularity hypothesis. -/
def originalStrictSector (ν : ℕ) (O : NativeAction ν) : Set E4 :=
  {x | ∀ g : DeckGroup ν, g ≠ 1 → (O g x) 2 < (O 1 x) 2}

private def origNormalEval : E4 →ₗ[ℝ] ℝ where
  toFun := fun x => x 2
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private theorem actual_score_separates_rotations (ν : ℕ) [NeZero ν] (O : NativeAction ν)
    (hO : originalDeckRows ν O) (g h : DeckGroup ν)
    (hEq : ∀ x : E4, (O g x) 2 = (O h x) 2) : g = h := by
  let c := finiteDeckCircle ν g
  let d := finiteDeckCircle ν h
  have hProj (x : E4) :
      normalRotation c (ASDGeometry.normalProjection x) 0 =
        normalRotation d (ASDGeometry.normalProjection x) 0 := by
    simpa only [exact_native_spatial_action ν O hO,spatialRotation_apply] using hEq x
  have hCoord (z : E2) :
      (normalComplexCLM z).re = z 0 ∧ (normalComplexCLM z).im = z 1 := by
    have h := Complex.orthonormalBasisOneI.repr.apply_symm_apply z
    change Complex.orthonormalBasisOneI.repr (normalComplexCLM z) = z at h
    have he : Complex.orthonormalBasisOneI.repr (normalComplexCLM z) =
        WithLp.toLp 2 ![(normalComplexCLM z).re,(normalComplexCLM z).im] :=
      congrArg (WithLp.toLp 2) (Complex.orthonormalBasisOneI_repr_apply _)
    rw [he] at h
    exact ⟨congrArg (fun w : E2 => w 0) h,congrArg (fun w : E2 => w 1) h⟩
  have hRead (z : E2) : (normalComplexCLM z).re = z 0 := (hCoord z).1
  have hOne :
      normalComplexCLM (ASDGeometry.normalProjection (EuclideanSpace.single 2 (1 : ℝ) : E4)) = 1 := by
    apply Complex.ext
    · rw [(hCoord _).1,(normalProjection_apply _).1]
      simp
    · rw [(hCoord _).2,(normalProjection_apply _).2]
      simp
  have hI :
      normalComplexCLM (ASDGeometry.normalProjection (EuclideanSpace.single 3 (1 : ℝ) : E4)) = Complex.I := by
    apply Complex.ext
    · rw [(hCoord _).1,(normalProjection_apply _).1]
      simp
    · rw [(hCoord _).2,(normalProjection_apply _).2]
      simp
  have hC (x : E4) :
      ((c : ℂ) * normalComplexCLM (ASDGeometry.normalProjection x)).re =
        ((d : ℂ) * normalComplexCLM (ASDGeometry.normalProjection x)).re := by
    rw [← normalRotation_complex,← normalRotation_complex,hRead,hRead]
    exact hProj x
  have hRe := hC (EuclideanSpace.single 2 (1 : ℝ))
  have hIm := hC (EuclideanSpace.single 3 (1 : ℝ))
  rw [hOne,mul_one,mul_one] at hRe
  simp only [hI,Complex.mul_I_re,neg_inj] at hIm
  exact finiteDeckCircle_injective ν (Circle.ext (Complex.ext hRe hIm))

private theorem tie_hyperplane_null (ν : ℕ) [NeZero ν] (O : NativeAction ν)
    (hO : originalDeckRows ν O) (g h : DeckGroup ν) (hNe : g ≠ h) :
    (volume : Measure E4) {x | (O g x) 2 = (O h x) 2} = 0 := by
  let P := origNormalEval.comp (O g).toLinearEquiv.toLinearMap -
    origNormalEval.comp (O h).toLinearEquiv.toLinearMap
  have hP : P ≠ 0 := by
    intro hz
    apply hNe
    apply actual_score_separates_rotations ν O hO g h
    intro x
    have hp := DFunLike.congr_fun hz x
    change (O g x) 2 - (O h x) 2 = 0 at hp
    exact sub_eq_zero.mp hp
  have hk : LinearMap.ker P ≠ ⊤ := by
    intro ht
    apply hP
    ext x
    have hx : x ∈ LinearMap.ker P := by rw [ht]; trivial
    exact hx
  have he : {x : E4 | (O g x) 2 = (O h x) 2} = (LinearMap.ker P : Set E4) := by
    ext x
    change ((O g x) 2 = (O h x) 2) ↔ ((O g x) 2 - (O h x) 2 = 0)
    exact sub_eq_zero.symm
  rw [he]
  exact Measure.addHaar_submodule volume _ hk

private theorem native_strict_sector_measurable (ν : ℕ) [NeZero ν] (O : NativeAction ν) :
    MeasurableSet (originalStrictSector ν O) := by
  classical
  have hs : originalStrictSector ν O =
      ⋂ g : DeckGroup ν, if g = 1 then (Set.univ : Set E4) else
        {x | (O g x) 2 < (O 1 x) 2} := by
    ext x
    simp only [originalStrictSector,Set.mem_ofPred_eq,Set.mem_iInter]
    constructor
    · intro hx g
      by_cases h : g = 1
      · simp [h]
      · simpa only [h,ite_false,Set.mem_ofPred_eq] using hx g h
    · intro hx g h
      simpa only [h,ite_false,Set.mem_ofPred_eq] using hx g
  rw [hs]
  apply MeasurableSet.iInter
  intro g
  by_cases h : g = 1
  · simp [h]
  · simp only [h,ite_false]
    exact measurableSet_lt
      ((origNormalEval.continuous_of_finiteDimensional.comp (O g).continuous).measurable)
      ((origNormalEval.continuous_of_finiteDimensional.comp (O 1).continuous).measurable)

private theorem strict_sector_image (ν : ℕ) [NeZero ν] (O : NativeAction ν)
    (hO : originalDeckRows ν O) (g : DeckGroup ν) (x : E4) :
    x ∈ O g '' originalStrictSector ν O ↔
      ∀ h : DeckGroup ν, h ≠ g⁻¹ → (O h x) 2 < (O g⁻¹ x) 2 := by
  have hMul := original_action_mul ν O hO
  have hOne := original_action_one ν O hO
  constructor
  · rintro ⟨y,hy,rfl⟩ h hn
    change ∀ k : DeckGroup ν, k ≠ 1 → (O k y) 2 < (O 1 y) 2 at hy
    have HH : h*g ≠ 1 := by
      intro e
      apply hn
      exact (mul_inv_cancel_right h g).symm.trans (by rw [e,one_mul])
    rw [← hMul,← hMul,inv_mul_cancel]
    exact hy (h*g) HH
  · intro hx
    refine ⟨O g⁻¹ x,?_,?_⟩
    · intro h hn
      have hh : h*g⁻¹ ≠ g⁻¹ := by
        intro eq
        apply hn
        exact mul_right_cancel (by simpa only [one_mul] using eq)
      rw [← hMul,← hMul,one_mul]
      exact hx (h*g⁻¹) hh
    · rw [← hMul,mul_inv_cancel,hOne]

private theorem strict_native_partition (ν : ℕ) [NeZero ν] (O : NativeAction ν)
    (hO : originalDeckRows ν O) :
    Pairwise (fun g h => Disjoint (O g '' originalStrictSector ν O)
      (O h '' originalStrictSector ν O)) ∧
    ∀ᵐ x ∂(volume : Measure E4), x ∈ ⋃ g : DeckGroup ν, O g '' originalStrictSector ν O := by
  classical
  constructor
  · intro g h hn
    apply Set.disjoint_left.2
    intro x gx hx
    have G := (strict_sector_image ν O hO g x).mp gx
    have H := (strict_sector_image ν O hO h x).mp hx
    have ne : g⁻¹ ≠ h⁻¹ := fun e => hn (inv_injective e)
    exact (lt_asymm (G h⁻¹ ne.symm)) (H g⁻¹ ne)
  · have hAE : ∀ᵐ x ∂(volume : Measure E4),
          ∀ g h : DeckGroup ν, g ≠ h → (O g x) 2 ≠ (O h x) 2 := by
      rw [ae_all_iff]
      intro g
      rw [ae_all_iff]
      intro h
      by_cases hn : g = h
      · exact Filter.Eventually.of_forall (fun _ hne => (hne hn).elim)
      · rw [ae_iff]
        have hs : {x : E4 | ¬ (g ≠ h → (O g x) 2 ≠ (O h x) 2)} =
            {x | (O g x) 2 = (O h x) 2} := by
          ext x
          simp [hn]
        rw [hs]
        exact tie_hyperplane_null ν O hO g h hn
    filter_upwards [hAE] with x hx
    obtain ⟨g,hg,hMax⟩ := Finset.exists_max_image Finset.univ (fun g : DeckGroup ν => (O g x) 2)
      Finset.univ_nonempty
    apply Set.mem_iUnion.2
    refine ⟨g⁻¹,(strict_sector_image ν O hO g⁻¹ x).2 ?_⟩
    intro h hh
    simp only [inv_inv] at hh ⊢
    exact lt_of_le_of_ne (hMax h (Finset.mem_univ _)) (hx h g hh)

private theorem sector_mass_on_same_saturated_set
    (ν : ℕ) [NeZero ν] (O : NativeAction ν) (hO : originalDeckRows ν O)
    (F : E4 → ℝ) (hF : Integrable F (volume : Measure E4))
    (Q : Set E4) (hQ : MeasurableSet Q) (hStable : ∀ g x, O g x ∈ Q ↔ x ∈ Q)
    (hInvariant : ∀ g : DeckGroup ν,
      (fun x => F (O g x)) =ᵐ[(volume : Measure E4).restrict Q] F) :
    (∫ x in Q, F x) = (ν : ℝ) * ∫ x in originalStrictSector ν O ∩ Q, F x := by
  classical
  let S := originalStrictSector ν O ∩ Q
  let W : DeckGroup ν → Set E4 := fun g => O g '' S
  have hS : MeasurableSet S := (native_strict_sector_measurable ν O).inter hQ
  obtain ⟨hDisj,hCover⟩ := strict_native_partition ν O hO
  have hPart : Pairwise fun g h => Disjoint (W g) (W h) := by
    intro g h hNe
    exact (hDisj hNe).mono
      (Set.image_mono Set.inter_subset_left) (Set.image_mono Set.inter_subset_left)
  have hImage (g : DeckGroup ν) : MeasurableSet (W g) :=
    ((O g).toMeasurableEquiv.measurableEmbedding.measurableSet_image).2 hS
  have hEqSet : (⋃ g : DeckGroup ν, W g) =ᵐ[(volume : Measure E4)] Q := by
    filter_upwards [hCover] with x hx
    apply propext
    constructor
    · intro hi
      obtain ⟨g,⟨y,hy,rfl⟩⟩ := Set.mem_iUnion.mp hi
      exact (hStable g y).mpr hy.2
    · intro hq
      obtain ⟨g,⟨y,hy,rfl⟩⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨g,y,⟨hy,(hStable g y).mp hq⟩,rfl⟩
  have hEach (g : DeckGroup ν) : (∫ x in W g, F x) = ∫ x in S, F x := by
    rw [show W g = O g '' S from rfl]
    rw [(O g).measurePreserving.setIntegral_image_emb (O g).toMeasurableEquiv.measurableEmbedding F S]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono_set volume Set.inter_subset_right) (hInvariant g))
  have hCard : Fintype.card (DeckGroup ν) = ν :=
    (Fintype.card_multiplicative (ZMod ν)).trans (ZMod.card ν)
  calc
    _ = ∫ x in ⋃ g : DeckGroup ν, W g, F x := by
      rw [Measure.restrict_congr_set hEqSet]
    _ = ∑ g : DeckGroup ν, ∫ x in W g, F x :=
      integral_iUnion_fintype hImage hPart (fun _ => hF.integrableOn)
    _ = ∑ _g : DeckGroup ν, ∫ x in S, F x :=
      Finset.sum_congr rfl (fun g _ => hEach g)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul]

/-- The actual original radius-preserving angular cover, with unchanged tangential
coordinates, from the same normal map used in the cyclic quotient. -/
def originalEuclideanCoarseChart (ν : ℕ) (x : E4) : E4 :=
  ASDGeometry.tangentialProjection x +
    ASDGeometry.normalInclusion (coverMap ν (ASDGeometry.normalProjection x))

private theorem original_coarse_chart_constant_on_native_fiber
    (ν : ℕ) [NeZero ν] (O : NativeAction ν) (hO : originalDeckRows ν O)
    (g : DeckGroup ν) (x : E4) :
    originalEuclideanCoarseChart ν (O g x) = originalEuclideanCoarseChart ν x := by
  have hRoot : finiteDeckCircle ν g ^ ν = 1 :=
    (finiteDeckCircle_range ν _).1 ⟨g,rfl⟩
  have hTan : ASDGeometry.tangentialProjection (O g x) =
      ASDGeometry.tangentialProjection x := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · change ASDGeometry.tangentialProjection (O g x) 0 = ASDGeometry.tangentialProjection x 0
      calc
        _ = (O g x) 0 := (tangential_apply _).1
        _ = spatialRotation (finiteDeckCircle ν g) x 0 := congrArg (fun w : E4 => w 0) (exact_native_spatial_action ν O hO g x)
        _ = x 0 := (spatialRotation_apply _ _).1
        _ = _ := (tangential_apply x).1.symm
    · change ASDGeometry.tangentialProjection (O g x) 1 = ASDGeometry.tangentialProjection x 1
      calc
        _ = (O g x) 1 := (tangential_apply _).2.1
        _ = spatialRotation (finiteDeckCircle ν g) x 1 := congrArg (fun w : E4 => w 1) (exact_native_spatial_action ν O hO g x)
        _ = x 1 := (spatialRotation_apply _ _).2.1
        _ = _ := (tangential_apply x).2.1.symm
    · exact (tangential_apply (O g x)).2.2.1.trans (tangential_apply x).2.2.1.symm
    · exact (tangential_apply (O g x)).2.2.2.trans (tangential_apply x).2.2.2.symm
  rw [originalEuclideanCoarseChart,originalEuclideanCoarseChart,hTan,exact_native_spatial_action ν O hO,
    spatialRotation_proj,coverMap_deck ν _ hRoot]


private theorem original_coarse_chart_measurable (ν : ℕ) :
    Measurable (originalEuclideanCoarseChart ν) := by
  unfold originalEuclideanCoarseChart
  exact (ASDGeometry.tangentialProjection.continuous.add
    (ASDGeometry.normalInclusion.continuous.comp
      ((coverMap_continuous ν).comp ASDGeometry.normalProjection.continuous))).measurable

open private affine_pull_integral from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

private theorem actual_axis_sector_raw_affine_read
    (a : E4) (r : ℝ) (h : 0 < r) (S : Set E4) (e : E4 → ℝ) :
    (∫ x in S, r^4 * e (a + r • x)) =
    ∫ x in (fun y => a + r • y) '' S, e x := by
  have hfield := affine_pull_integral a r h S e
  simp only [integral_const_mul, hfield,smul_eq_mul]
  have hn : r^4 ≠ 0 := pow_ne_zero _ h.ne'
  rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]

/-- Literal recentered B2154 axis payload, with its same source index, geometry,
density and selected subsequence. No substitute density is selected. -/
def ActualAxisSectorPacket : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (O : NativeAction ν)
    (q : ℕ → E4 → ℝ) (fEnergy : E4 → ℝ) (b : E4)
    (off zAxis : ℕ → E4) (rseq : ℕ → ℝ) (sub index : ℕ → ℕ)
    (e : ℕ → E4 → ℝ),
    let axisMap := fun n (x : E4) => zAxis (sub n) + rseq (sub n) • x
    let qAxis := fun n (x : E4) => q (sub n) (x - off (sub n))
    let fAxis := fun x : E4 => fEnergy (x - b)
    let S := originalStrictSector ν O
    let B := fun R : ℝ => Metric.closedBall (0 : E4) R
    let coarse := originalEuclideanCoarseChart ν
    originalDeckRows ν O → (∀ n, 0 < rseq (sub n)) →
    (∀ n x, qAxis n x = (rseq (sub n))^4 * e (index n) (axisMap n x)) →
    (∀ n, Integrable (qAxis n) (volume : Measure E4)) →
    (∀ (K : Set E4), IsCompact K →
      Tendsto (fun n => ∫ x in K, ‖qAxis n x - fAxis x‖) atTop (𝓝 0)) →
    (∀ h (K : Set E4), IsCompact K → ∀ᶠ n in atTop,
      (fun x => qAxis n (O h x)) =ᵐ[(volume : Measure E4).restrict K] qAxis n) →
    Integrable fAxis (volume : Measure E4) → (∀ h x, fAxis (O h x) = fAxis x) →
    (∫ x, fAxis x ∂(volume : Measure E4)) = (∫ x, fEnergy x ∂(volume : Measure E4)) →
    MeasurableSet S ∧
    Pairwise (fun g h => Disjoint (O g '' S) (O h '' S)) ∧
    (∀ᵐ x ∂(volume : Measure E4), x ∈ ⋃ g : DeckGroup ν, O g '' S) ∧
    (∀ g x, coarse (O g x) = coarse x) ∧
    (∀ Q : Set E4, MeasurableSet Q →
      (∫ x in coarse ⁻¹' Q, fAxis x) / (ν : ℝ) = ∫ x in S ∩ coarse ⁻¹' Q, fAxis x) ∧
    ((∫ x, fEnergy x) / (ν : ℝ) = ∫ x in S, fAxis x) ∧
    ∀ R : ℝ,
      (∫ x in B R, fAxis x) / (ν : ℝ) = (∫ x in S ∩ B R, fAxis x) ∧
      (∀ᶠ n in atTop,
        (∫ x in B R, qAxis n x) / (ν : ℝ) =
          ∫ x in axisMap n '' (S ∩ B R), e (index n) x) ∧
      Tendsto (fun n => ∫ x in axisMap n '' (S ∩ B R), e (index n) x) atTop
        (𝓝 (∫ x in S ∩ B R, fAxis x))

theorem the_same_recentered_axis_packet_has_its_actual_sector_mass : ActualAxisSectorPacket := by
  intro ν hν O q fEnergy b off zAxis rseq sub index e axisMap qAxis fAxis S B coarse
    hO hr hRead hq hL1 hqInv hf hfInv hTranslate
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ν
  have hChart g x : coarse (O g x) = coarse x :=
    original_coarse_chart_constant_on_native_fiber ν O hO g x
  have hfAE (Q : Set E4) (g : DeckGroup ν) :
      (fun x => fAxis (O g x)) =ᵐ[(volume : Measure E4).restrict Q] fAxis :=
    Filter.Eventually.of_forall (hfInv g)
  have hNorm (F : E4 → ℝ) (hF : Integrable F (volume : Measure E4))
      (Q : Set E4) (hQ : MeasurableSet Q) (hStable : ∀ g x, O g x ∈ Q ↔ x ∈ Q)
      (hInv : ∀ g : DeckGroup ν,
        (fun x => F (O g x)) =ᵐ[(volume : Measure E4).restrict Q] F) :
      (∫ x in Q, F x) / (ν : ℝ) = ∫ x in S ∩ Q, F x := by
    apply (div_eq_iff hνR).2
    rw [mul_comm]
    exact sector_mass_on_same_saturated_set ν O hO F hF Q hQ hStable hInv
  obtain ⟨hDisj,hCover⟩ := strict_native_partition ν O hO
  refine ⟨native_strict_sector_measurable ν O,hDisj,hCover,hChart,?_,?_,?_⟩
  · intro Q hQ
    exact hNorm fAxis hf _ ((original_coarse_chart_measurable ν) hQ)
      (fun g x => by simp only [Set.mem_preimage,hChart]) (hfAE _)
  · rw [← hTranslate]
    simpa only [Measure.restrict_univ,Set.inter_univ] using hNorm fAxis hf Set.univ
      MeasurableSet.univ (fun _ _ => Iff.rfl) (hfAE Set.univ)
  · intro R
    have hBall : MeasurableSet (B R) := Metric.isClosed_closedBall.measurableSet
    have hStable : ∀ g x, O g x ∈ B R ↔ x ∈ B R := by
      intro g x
      simp only [B,Metric.mem_closedBall,dist_zero_right,(O g).norm_map]
    have hRaw (n : ℕ) : (∫ x in S ∩ B R, qAxis n x) =
        ∫ x in axisMap n '' (S ∩ B R), e (index n) x := by
      simp only [hRead]
      exact actual_axis_sector_raw_affine_read (zAxis (sub n)) (rseq (sub n)) (hr n)
        (S ∩ B R) (e (index n))
    have hStage : ∀ᶠ n in atTop, (∫ x in B R, qAxis n x) / (ν : ℝ) =
        ∫ x in axisMap n '' (S ∩ B R), e (index n) x := by
      have hAll := Filter.eventually_all.2
        (fun g : DeckGroup ν => hqInv g (B R) (isCompact_closedBall _ _))
      filter_upwards [hAll] with n hn
      exact (hNorm (qAxis n) (hq n) (B R) hBall hStable hn).trans (hRaw n)
    have hLim := (compact_L1_converges_integral hq hf
      (hL1 (B R) (isCompact_closedBall _ _))).div_const (ν : ℝ)
    have hTot := hNorm fAxis hf (B R) hBall hStable (hfAE (B R))
    exact ⟨hTot,hStage,hTot ▸ hLim.congr' hStage⟩

/-- The B2103 escaping packet has one physical representative per orbit. The
same selected profile gives its signed free integer by the B2776 first object. -/
def ActualFreeSectorPacket : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (q : ℕ → E4 → ℝ) (Tdeck : ℕ → DeckGroup ν → E4 → E4)
    (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V) (fEnergy : E4 → ℝ)
    (R : ℝ) (N₀ NGlue : ℕ) (idx : ℕ → ℕ) (rcut : ℕ → ℝ)
    (aAnn : ℕ → Fin 4 → E4 → V) (gauge : ℕ → E4 → SU2),
    let orbit := fun (r : ℝ) n (g : DeckGroup ν) => Tdeck n g '' Metric.closedBall (0 : E4) r
    let B := actualInvertedPotential Av
    let scale := fun l : ℕ => R / (2 : ℝ) ^ (N₀ + idx l + 2)
    let energy := ∫ x, fEnergy x ∂(volume : Measure E4)
    (∀ r : ℝ, 0 ≤ r →
      Tendsto (fun n => ∫ x in ⋃ g : DeckGroup ν, orbit r n g, q n x)
        atTop (𝓝 ((ν : ℝ) * ∫ x in Metric.closedBall (0 : E4) r, fEnergy x))) →
    OriginalGlobalRows Av Fglobal →
    (∀ y, coordinateTwoSquare (Fglobal y) = fEnergy y) →
    Integrable fEnergy (volume : Measure E4) → 0 < energy →
    0 < R → StrictMono idx →
    (∀ l, NGlue ≤ l → (5/8 : ℝ) < rcut l ∧ rcut l < (7/8 : ℝ)) →
    B2764SelectedSequenceClause NGlue rcut scale B aAnn gauge →
    (∀ r : ℝ, 0 ≤ r →
      Tendsto (fun n => (∫ x in ⋃ g : DeckGroup ν, orbit r n g, q n x) / (ν : ℝ))
        atTop (𝓝 (∫ x in Metric.closedBall (0 : E4) r, fEnergy x))) ∧
    ∃ k : ℤ, 4 * Real.pi^2 ≤ energy ∧ energy / (4 * Real.pi^2) = -(k : ℝ) ∧ k < 0

theorem the_same_free_packet_keeps_its_actual_one_lift_quantized_mass : ActualFreeSectorPacket := by
  intro ν hν q Tdeck Av Fglobal fEnergy R N₀ NGlue idx rcut aAnn gauge orbit B scale energy
    hOrbit h hE hF hPos hR hIdx hCuts hSelected
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ν
  refine ⟨?_,?_⟩
  · intro r hr
    simpa only [mul_div_cancel_left₀ _ hνR] using (hOrbit r hr).div_const (ν : ℝ)
  · obtain ⟨_,k,_,_,_,hq,hfloor⟩ :=
      the_same_original_profile_has_its_stable_selected_degree_and_quantized_signed_charge
        Av Fglobal fEnergy R N₀ NGlue idx rcut aAnn gauge h hE hF hR hIdx hCuts hSelected
    exact ⟨k,(hfloor hPos).1,hq,(hfloor hPos).2⟩

def ExpectedWholeB2780 : Prop := ActualAxisSectorPacket ∧ ActualFreeSectorPacket

theorem the_same_selected_axis_and_free_windows_have_their_actual_physical_covering_mass :
    ExpectedWholeB2780 :=
  ⟨the_same_recentered_axis_packet_has_its_actual_sector_mass,
   the_same_free_packet_keeps_its_actual_one_lift_quantized_mass⟩


open Lean in
run_cmd do
  let env ← getEnv
  let std := #[``Classical.choice, ``Quot.sound, ``propext]
  let whole := ``the_same_selected_axis_and_free_windows_have_their_actual_physical_covering_mass
  let some info := env.find? whole | throwError "missing exact B2780 native packet covering theorem"
  let some proof := info.value? (allowOpaque := true) | throwError "missing B2780 proof"
  let ax ← collectAxioms whole
  unless info.isTheorem && info.levelParams.isEmpty &&
      info.type == .const ``ExpectedWholeB2780 [] && !info.type.hasSorry && !proof.hasSorry &&
      !proof.hasMVar && std.all ax.contains && ax.all std.contains &&
      !(← getOptions).getBool `debug.skipKernelTC false do
    throwError "wrong whole B2780 native physical packet scope or recursive axioms"
  let rows : Array (String × Name × Name × Name) := #[
    ("EXACT_NATIVE_ROTATION_SEPARATES_AXIS_SECTOR", ``actual_score_separates_rotations,
      ``finiteDeckCircle_injective,
      `KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions),
    ("EXACT_ORIGINAL_NORMAL_ANGLE_COVER", ``original_coarse_chart_constant_on_native_fiber,
      ``coverMap_deck, `KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverRotations),
    ("SAME_PHYSICAL_STAGE_AFFINE_JACOBIAN_R4", ``actual_axis_sector_raw_affine_read,
      ``affine_pull_integral, `KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap),
    ("ORIGINAL_SELECTED_AXIS_L1_INTEGRAL", ``the_same_recentered_axis_packet_has_its_actual_sector_mass,
      ``compact_L1_converges_integral,
      `KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionCountsItsSameDeckOrbitEnergy),
    ("SAME_FREE_SELECTED_PROFILE_SIGNED_QUANTIZATION", ``the_same_free_packet_keeps_its_actual_one_lift_quantized_mass,
      ``the_same_original_profile_has_its_stable_selected_degree_and_quantized_signed_charge,
      `KnotHolonomy.ProofExecution20261113.OriginalInvertedBubbleHasItsActualQuantizedSignedCharge)]
  for (role,decl,parent,origin) in rows do
    let some val := (env.find? decl).bind (fun d => d.value? (allowOpaque := true))
      | throwError "missing actual B2780 proof for {role}"
    unless (env.getModuleIdxFor? parent).map (fun k => env.header.moduleNames[k]!) == some origin do
      throwError "B2780 original cached parent did not resolve to its exact module {role}"
    let count ← IO.mkRef ((0 : Nat),(0 : Nat))
    let check : BaseIO Unit := val.forEach fun e => do
      if e.isApp && e.getAppFn.isConstOf parent then
        let n := e.getAppNumArgs
        count.modify (fun old => if n > old.1 then (n,1) else if n == old.1 then (n,old.2+1) else old)
    liftM check
    let (arity,occurrences) ← count.get
    unless decide (0 < arity ∧ 0 < occurrences) do throwError "missing exact B2780 role {role}"
    logInfo m!"B2780_ACTUAL_CALL {parent} origin={origin} role={role} max_argc={arity} count_at_max={occurrences}"
  logInfo "B2780_ACTUAL_NATIVE_SECTOR_AND_FREE_PACKET_STD3"

end KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass
